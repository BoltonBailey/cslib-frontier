/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.Permanent.Split
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CslibFrontier.Tactic.FinsetCard

/-!
# Block-permanent expansion up to order `t ^ 2` for the two-parameter permanent deformation

For this library's two-parameter permanent deformation in characteristic `≠ 2`, the
diagonal-plus-`t` block matrix `diag(cclDiagWeight) + t * (J - I)` on `S = {1, ..., n - 1}`
has permanent `cclBlock K R C` in `Polynomial (RatFunc K)` after deleting row set `R ⊆ S` and
column set `C ⊆ S` (`|R| = |C|`). Its coefficients of `t ^ 0`, `t ^ 1`, and `t ^ 2` depend only on
`|(R \ C)|` and the elementary symmetric sums `cclElem K j (S \ (R ∪ C))` (`j ≤ 3`), as do its
single and double row/column sums.

## Main definitions

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclZ0`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclZ1Idx`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclS`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclT`: index constants and blocks.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclDiagWeight`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclElem`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclBlock`:
  diagonal weights, elementary sums, and block permanent.

## Main results

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclBlock_coeff_zero`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclBlock_coeff_one`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclBlock_coeff_two`:
  coefficients up to order `t ^ 2`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_cclBlock_coeff_zero`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_cclBlock_coeff_one`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_cclBlock_coeff_two`:
  single-row sums up to order `t ^ 2`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_sum_cclBlock_coeff_zero`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_sum_cclBlock_coeff_one`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.sum_sum_cclBlock_coeff_two`:
  double sums up to order `t ^ 2`.
-/

public section

namespace Cslib.Circuits.Arithmetic.CaiChenLi.Internal

/-! ### Elementary block-permanent expansion up to order `t ^ 2` -/

/-- Distinguished index `0 : Fin n` for `n ≥ 4`. -/
@[expose] def cclZ0 {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨0, by omega⟩
/-- Distinguished index `1 : Fin n` for `n ≥ 4`. -/
@[expose] def cclZ1Idx {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨1, by omega⟩
/-- The index block `{i : Fin n | i.val ≠ 0}` of size `n - 1`. -/
@[expose] def cclS (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val ≠ 0
/-- The index block `{i : Fin n | 2 ≤ i.val}` of size `n - 2`. -/
@[expose] def cclT (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => 2 ≤ i.val

/-- Diagonal weight at index `i`: `RatFunc.X` if `i.val = 1`, and `1` otherwise. -/
@[expose] noncomputable def cclDiagWeight (K : Type*) [Field K] {n : ℕ} (i : Fin n) : RatFunc K :=
  if i.val = 1 then RatFunc.X else 1

/-- Sum of products of `cclDiagWeight K` over subsets of `U` missing `j` elements. -/
noncomputable def cclElem (K : Type*) [Field K] {n : ℕ} (j : ℕ)
    (U : Finset (Fin n)) : RatFunc K :=
  ∑ p ∈ U.powersetCard j, ∏ u ∈ U \ p, cclDiagWeight K u

private theorem cclProd_eq {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (U : Finset (Fin n)) :
    ∏ u ∈ U, cclDiagWeight K u = if cclZ1Idx hn ∈ U then RatFunc.X else 1 := by
  by_cases h1 : cclZ1Idx hn ∈ U
  · rw [ite_eq_left h1, Finset.prod_eq_single (cclZ1Idx hn)
      (fun u _ hu => by simp only [cclDiagWeight,
        show u.val ≠ 1 from fun h => hu (Fin.ext h), ↓reduceIte])
      (fun h => (h h1).elim)]
    simp only [cclDiagWeight, cclZ1Idx, ↓reduceIte]
  · rw [ite_eq_right h1]
    exact Finset.prod_eq_one fun u hu => by
      simp only [cclDiagWeight, show u.val ≠ 1 from fun h => h1 (by rwa [show cclZ1Idx hn = u from
        Fin.ext h.symm]), ↓reduceIte]

/-- Explicit formula for the zeroth elementary symmetric sum `cclElem K 0 U`. -/
theorem cclElem_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (U : Finset (Fin n)) :
    cclElem K 0 U = if cclZ1Idx hn ∈ U then RatFunc.X else 1 := by
  simp only [cclElem, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
    cclProd_eq hn]

private theorem sum_cclElem_erase {K : Type*} [Field K] {n : ℕ} (j : ℕ) (U : Finset (Fin n)) :
    ∑ c ∈ U, cclElem K j (U.erase c) = ((j + 1 : ℕ) : RatFunc K) * cclElem K (j + 1) U := by
  simp only [cclElem, Finset.mul_sum]
  have hL : (∑ c ∈ U, ∑ p ∈ (U.erase c).powersetCard j, ∏ u ∈ U.erase c \ p, cclDiagWeight K u) =
      ∑ x ∈ U.powersetCard (j + 1), ∑ c ∈ x, ∏ u ∈ U \ x, cclDiagWeight K u := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun a => ⟨insert a.1 a.2, a.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨c, p⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at h
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.insert_subset h.1 h.2.1.1, by rw [Finset.card_insert_of_notMem h.2.1.2, h.2.2]⟩,
        Finset.mem_insert_self c p⟩)
    · rintro ⟨c₁, p₁⟩ h₁ ⟨c₂, p₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.subset_erase] at h₁ h₂
      have hc : c₁ = c₂ := congrArg Sigma.snd heq
      subst hc
      have hp : insert c₁ p₁ = insert c₁ p₂ := congrArg Sigma.fst heq
      exact Sigma.ext rfl (heq_of_eq (by
        have := congrArg (fun s => s.erase c₁) hp
        simpa only [Finset.erase_insert h₁.2.1.2, Finset.erase_insert h₂.2.1.2] using this))
    · rintro ⟨x, c⟩ h
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at h
      refine ⟨⟨c, x.erase c⟩, ?_, by simp only [Finset.insert_erase h.2]⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase]
      exact ⟨h.1.1 h.2, ⟨(Finset.erase_subset c x).trans h.1.1, Finset.notMem_erase c x⟩,
        by rw [Finset.card_erase_of_mem h.2, h.1.2]; omega⟩
    · rintro ⟨c, p⟩ h
      have hsub : U.erase c \ p = U \ insert c p := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]; tauto
      rw [hsub]
  rw [hL]
  exact Finset.sum_congr rfl fun x hx => by
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hx).2, nsmul_eq_mul]

/-- Closed form for `cclElem K (j + 1) U` depending on whether `cclZ1Idx hn ∈ U`. -/
theorem cclElem_eq_ite {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    (U : Finset (Fin n)) :
    cclElem K (j + 1) U =
      if cclZ1Idx hn ∈ U then
        ((U.card - 1).choose j : RatFunc K) + ((U.card - 1).choose (j + 1) : RatFunc K) * RatFunc.X
      else (U.card.choose (j + 1) : RatFunc K) := by
  rw [cclElem]
  by_cases h1 : cclZ1Idx hn ∈ U
  · rw [ite_eq_left h1]
    have hnot : cclZ1Idx hn ∉ U.erase (cclZ1Idx hn) := Finset.notMem_erase _ U
    have hpc : U.powersetCard (j + 1) = (U.erase (cclZ1Idx hn)).powersetCard (j + 1) ∪
        ((U.erase (cclZ1Idx hn)).powersetCard j).image (insert (cclZ1Idx hn)) := by
      rw [← Finset.powersetCard_succ_insert hnot j, Finset.insert_erase h1]
    have hdisj : Disjoint ((U.erase (cclZ1Idx hn)).powersetCard (j + 1))
        (((U.erase (cclZ1Idx hn)).powersetCard j).image (insert (cclZ1Idx hn))) :=
      Finset.disjoint_left.2 fun p hp1 hp2 => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp2
        exact hnot ((Finset.mem_powersetCard.1 hp1).1 (Finset.mem_insert_self _ _))
    have hinj : Set.InjOn (insert (cclZ1Idx hn))
        ((U.erase (cclZ1Idx hn)).powersetCard j : Set (Finset (Fin n))) :=
      fun p₁ hp₁ p₂ hp₂ heq => by
        have h1' : cclZ1Idx hn ∉ p₁ := fun h => hnot ((Finset.mem_powersetCard.1 hp₁).1 h)
        have h2' : cclZ1Idx hn ∉ p₂ := fun h => hnot ((Finset.mem_powersetCard.1 hp₂).1 h)
        have h := congrArg (fun s => s.erase (cclZ1Idx hn)) heq
        rwa [Finset.erase_insert h1', Finset.erase_insert h2'] at h
    rw [hpc, Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
    have hA : ∑ p ∈ (U.erase (cclZ1Idx hn)).powersetCard j,
        ∏ u ∈ U \ insert (cclZ1Idx hn) p, cclDiagWeight K u =
        ((U.card - 1).choose j : RatFunc K) := by
      rw [Finset.sum_congr rfl fun p _ => by
          rw [cclProd_eq hn, ite_eq_right fun h =>
            (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self _ _)],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem h1,
        nsmul_eq_mul, mul_one]
    have hB : ∑ p ∈ (U.erase (cclZ1Idx hn)).powersetCard (j + 1),
        ∏ u ∈ U \ p, cclDiagWeight K u =
        ((U.card - 1).choose (j + 1) : RatFunc K) * RatFunc.X := by
      rw [Finset.sum_congr rfl fun p hp => by
          rw [cclProd_eq hn, ite_eq_left (Finset.mem_sdiff.2 ⟨h1,
            fun h => hnot ((Finset.mem_powersetCard.1 hp).1 h)⟩)],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem h1, nsmul_eq_mul]
    rw [hA, hB]
  · rw [ite_eq_right h1]
    have h1' : ∀ p ∈ U.powersetCard (j + 1), ∏ u ∈ U \ p, cclDiagWeight K u = 1 := fun p _ => by
      rw [cclProd_eq hn, ite_eq_right (fun h => h1 (Finset.mem_sdiff.1 h).1)]
    rw [Finset.sum_congr rfl h1', Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

/-- The block permanent of `diag(cclDiagWeight) + X * (J - I)` on `(S \ R) → (S \ C)`. -/
@[expose] noncomputable def cclBlock (K : Type*) [Field K] {n : ℕ}
    (R C : Finset (Fin n)) : Polynomial (RatFunc K) :=
  Cslib.ForMathlib.Matrix.permOn
    (Matrix.diagonal (fun i => Polynomial.C (cclDiagWeight K i)) +
      (Polynomial.X : Polynomial (RatFunc K)) •
        Matrix.of fun i j => if i = j then (0 : Polynomial (RatFunc K)) else 1)
    (cclS n \ R) (cclS n \ C)

private noncomputable def cclOffDiag (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (RatFunc K) :=
  Matrix.of fun i j => if i = j then 0 else 1

private lemma permOn_cclOffDiag_pair {K : Type*} [Field K] {n : ℕ}
    {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n) {a₁, a₂} {b₁, b₂} =
      (if a₁ = b₁ then 0 else 1) * (if a₂ = b₂ then 0 else 1) +
      (if a₁ = b₂ then 0 else 1) * (if a₂ = b₁ then 0 else 1) := by
  have he1 : ({b₁, b₂} : Finset (Fin n)).erase b₁ = {b₂} :=
    Finset.erase_insert (Finset.notMem_singleton.2 hb)
  have he2 : ({b₁, b₂} : Finset (Fin n)).erase b₂ = {b₁} := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.2 hb.symm)]
  rw [Cslib.ForMathlib.Matrix.permOn_laplace _ (Finset.mem_insert_self a₁ {a₂}),
    Finset.sum_pair hb, Finset.erase_insert (Finset.notMem_singleton.2 ha), he1, he2,
    Cslib.ForMathlib.Matrix.permOn_singleton, Cslib.ForMathlib.Matrix.permOn_singleton]
  rfl

private lemma cclBlock_coeff_eq {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    (cclBlock K R C).coeff d =
      if (R \ C).card ≤ d then
        ∑ Q ∈ (cclS n \ (R ∪ C)).powersetCard (d - (R \ C).card),
          (∏ u ∈ (cclS n \ (R ∪ C)) \ Q, cclDiagWeight K u) *
            Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n) ((R \ C) ∪ Q) ((C \ R) ∪ Q)
      else 0 := by
  set U := cclS n \ (R ∪ C)
  have hT : Matrix.transpose (cclOffDiag K n) = cclOffDiag K n := by
    ext i j; simp only [Matrix.transpose_apply, cclOffDiag, Matrix.of_apply, eq_comm]
  have hmap (A B : Finset (Fin n)) :
      Cslib.ForMathlib.Matrix.permOn
        (Matrix.of fun i j => if i = j then (0 : Polynomial (RatFunc K)) else 1) A B =
        Polynomial.C (Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n) A B) := by
    rw [Cslib.ForMathlib.Matrix.map_permOn]
    exact Cslib.ForMathlib.Matrix.permOn_congr fun i _ j _ => by
      simp only [Matrix.map_apply, cclOffDiag, Matrix.of_apply]
      split_ifs <;> simp only [map_zero, map_one]
  have hexp : cclBlock K R C =
      ∑ S' ∈ U.powerset,
        Polynomial.C ((∏ u ∈ S', cclDiagWeight K u) *
            Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n)
              ((cclS n \ R) \ S') ((cclS n \ C) \ S')) *
          Polynomial.X ^ ((cclS n \ R) \ S').card := by
    rw [cclBlock, Cslib.ForMathlib.Matrix.permOn_add]
    simp_rw [Cslib.ForMathlib.Matrix.permOn_diagonal, Cslib.ForMathlib.Matrix.permOn_smul, hmap,
      ite_mul, zero_mul, Finset.sum_ite_eq, ← Finset.sum_filter]
    refine Finset.sum_nbij id (fun S' hS' => ?_) (fun _ _ _ _ h => h) (fun S' hS' => ?_)
      fun S' _ => by dsimp only [id]; rw [← map_prod, map_mul]; ring
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS'
      simp only [Finset.mem_powerset] at h1 h2 ⊢
      exact fun x hx => Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (h1 hx)).1,
        fun hu => (Finset.mem_union.1 hu).elim (Finset.mem_sdiff.1 (h1 hx)).2
          (Finset.mem_sdiff.1 (h2 hx)).2⟩
    · have hS'sub := Finset.mem_powerset.1 (Finset.mem_coe.1 hS')
      exact ⟨S', Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 fun x hx => Finset.mem_sdiff.2
          ⟨(Finset.mem_sdiff.1 (hS'sub hx)).1,
            fun h => (Finset.mem_sdiff.1 (hS'sub hx)).2 (Finset.mem_union_left _ h)⟩,
         Finset.mem_powerset.2 fun x hx => Finset.mem_sdiff.2
          ⟨(Finset.mem_sdiff.1 (hS'sub hx)).1,
            fun h => (Finset.mem_sdiff.1 (hS'sub hx)).2 (Finset.mem_union_right _ h)⟩⟩), rfl⟩
  rw [hexp]
  change (Polynomial.lcoeff (RatFunc K) d) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  have hCR : (C \ R).card = (R \ C).card := Finset.card_sdiff_comm hcard.symm
  have hbij :
      (∑ S' ∈ U.powerset,
        if d = ((cclS n \ R) \ S').card then
          (∏ u ∈ S', cclDiagWeight K u) *
            Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n) ((cclS n \ R) \ S') ((cclS n \ C) \ S')
        else 0) =
      ∑ Q ∈ U.powerset,
        if d = (R \ C).card + Q.card then
          (∏ u ∈ U \ Q, cclDiagWeight K u) *
            Cslib.ForMathlib.Matrix.permOn (cclOffDiag K n) ((R \ C) ∪ Q) ((C \ R) ∪ Q)
        else 0 :=
    Finset.sum_nbij' (fun S' => U \ S') (fun Q => U \ Q)
      (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
      (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
      (fun _ hS' => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS'))
      (fun _ hQ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hQ))
      fun S' hS' => by
        set Q := U \ S'
        have hQ : Q ⊆ U := Finset.sdiff_subset
        have hSQ : S' = U \ Q := (Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS')).symm
        have h1 : (cclS n \ R) \ (U \ Q) = (C \ R) ∪ Q := by
          ext x; have hQx := @hQ x
          simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hQx ⊢
          exact ⟨fun ⟨⟨hS, hR'⟩, h⟩ => if hC' : x ∈ C then Or.inl ⟨hC', hR'⟩
              else Or.inr (h ⟨hS, hR', hC'⟩),
            fun h => h.elim (fun ⟨hC', hR'⟩ => ⟨⟨hC hC', hR'⟩, fun ⟨_, _, h'⟩ => (h' hC').elim⟩)
              (fun hx => ⟨⟨(hQx hx).1, (hQx hx).2.1⟩, fun _ => hx⟩)⟩
        have h2 : (cclS n \ C) \ (U \ Q) = (R \ C) ∪ Q := by
          ext x; have hQx := @hQ x
          simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hQx ⊢
          exact ⟨fun ⟨⟨hS, hC'⟩, h⟩ => if hR' : x ∈ R then Or.inl ⟨hR', hC'⟩
              else Or.inr (h ⟨hS, hR', hC'⟩),
            fun h => h.elim (fun ⟨hR', hC'⟩ => ⟨⟨hR hR', hC'⟩, fun ⟨_, h', _⟩ => (h' hR').elim⟩)
              (fun hx => ⟨⟨(hQx hx).1, (hQx hx).2.2⟩, fun _ => hx⟩)⟩
        have hd1 : Disjoint (C \ R) Q := Finset.disjoint_left.2 fun _ ha hb =>
          (Finset.mem_sdiff.1 (hQ hb)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.1 ha).1)
        rw [hSQ, h1, h2, Finset.card_union_of_disjoint hd1, hCR,
          ← Cslib.ForMathlib.Matrix.permOn_transpose, hT]
  rw [hbij, ← Finset.sum_filter]
  split_ifs with hle
  · refine Finset.sum_congr (by
      ext Q; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩) fun _ _ => rfl
  · exact Finset.sum_eq_zero fun Q hQ => by have := (Finset.mem_filter.1 hQ).2; omega

private lemma cclElem_one_eq_sum {K : Type*} [Field K] {n : ℕ} (U : Finset (Fin n)) :
    cclElem K 1 U = ∑ u ∈ U, ∏ v ∈ U.erase u, cclDiagWeight K v := by
  have h := sum_cclElem_erase (K := K) 0 U
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, cclElem, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.sdiff_empty] at h
  exact h.symm

/-- Constant term (`t ^ 0` coefficient) of `cclBlock K R C`. -/
theorem cclBlock_coeff_zero {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    (cclBlock K R C).coeff 0 =
      if (R \ C).card = 0 then cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [cclBlock_coeff_eq 0 hR hC hcard]
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finset.powersetCard_zero,
      Finset.sum_singleton, Finset.sdiff_empty]
    rw [Finset.card_eq_zero.1 h0,
      Finset.card_eq_zero.1 ((Finset.card_sdiff_comm hcard.symm).trans h0),
      Finset.empty_union, Cslib.ForMathlib.Matrix.permOn_empty_left,
      ite_eq_left rfl, mul_one, cclElem, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.sdiff_empty]
  · simp only [h0, show ¬(R \ C).card ≤ 0 by omega, ↓reduceIte]

/-- Linear term (`t ^ 1` coefficient) of `cclBlock K R C`. -/
theorem cclBlock_coeff_one {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    (cclBlock K R C).coeff 1 =
      if (R \ C).card = 1 then cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  have hCR_card : (C \ R).card = (R \ C).card := Finset.card_sdiff_comm hcard.symm
  rw [cclBlock_coeff_eq 1 hR hC hcard]
  by_cases h1 : (R \ C).card = 1
  · simp only [h1, show 1 ≤ 1 by omega, ↓reduceIte, Nat.sub_self, Finset.powersetCard_zero,
      Finset.sum_singleton, Finset.sdiff_empty]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hCR_card.trans h1)
    have hab : a ≠ b := fun h =>
      (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).2
        (h ▸ (Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b)).1)
    rw [ha, hb, Finset.union_empty, Finset.union_empty, Cslib.ForMathlib.Matrix.permOn_singleton]
    simp only [cclOffDiag, Matrix.of_apply, hab, ↓reduceIte, mul_one,
      cclElem, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty]
  · simp only [h1, ↓reduceIte]
    split_ifs with hle
    · have h0 : (R \ C).card = 0 := by omega
      rw [h0, Nat.sub_zero, Finset.card_eq_zero.1 h0,
        Finset.card_eq_zero.1 (hCR_card.trans h0)]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hQ).2
      simp only [Finset.empty_union, Cslib.ForMathlib.Matrix.permOn_singleton,
        cclOffDiag, Matrix.of_apply, ↓reduceIte, mul_zero]
    · rfl

/-- Quadratic term (`t ^ 2` coefficient) of `cclBlock K R C`. -/
theorem cclBlock_coeff_two {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    (cclBlock K R C).coeff 2 =
      if (R \ C).card = 0 then cclElem K 2 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 2 then 2 * cclElem K 0 (cclS n \ (R ∪ C))
      else 0 := by
  have hCR_card : (C \ R).card = (R \ C).card := Finset.card_sdiff_comm hcard.symm
  rw [cclBlock_coeff_eq 2 hR hC hcard]
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [Finset.card_eq_zero.1 h0, Finset.card_eq_zero.1 (hCR_card.trans h0), cclElem]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hQ).2
    simp only [Finset.empty_union]
    rw [permOn_cclOffDiag_pair huv huv]
    simp only [huv, huv.symm, ↓reduceIte, mul_zero, mul_one, zero_add]
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, show 1 ≤ 2 by omega, ↓reduceIte, show 2 - 1 = 1 from rfl,
        cclElem_one_eq_sum]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hCR_card.trans h1)
      have ha_mem := ha ▸ Finset.mem_singleton_self a
      have hb_mem := hb ▸ Finset.mem_singleton_self b
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.1 ha_mem).2 (h ▸ (Finset.mem_sdiff.1 hb_mem).1)
      rw [Finset.powersetCard_one, Finset.sum_map]
      refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [Function.Embedding.coeFn_mk]
      have hua : a ≠ u := fun h => (Finset.mem_sdiff.1 hu).2
        (Finset.mem_union_left _ (h ▸ (Finset.mem_sdiff.1 ha_mem).1))
      have hub : b ≠ u := fun h => (Finset.mem_sdiff.1 hu).2
        (Finset.mem_union_right _ (h ▸ (Finset.mem_sdiff.1 hb_mem).1))
      rw [ha, hb, Finset.singleton_union, Finset.singleton_union, Finset.sdiff_singleton_eq_erase,
        permOn_cclOffDiag_pair hua hub]
      simp only [hab, hua, hub.symm, ↓reduceIte, mul_zero, mul_one, zero_add]
    · by_cases h2 : (R \ C).card = 2
      · simp only [h2, Nat.le_refl, ↓reduceIte, Nat.sub_self, Finset.powersetCard_zero,
          Finset.sum_singleton, Finset.sdiff_empty, Nat.reduceEqDiff]
        obtain ⟨a₁, a₂, ha12, ha⟩ := Finset.card_eq_two.1 h2
        obtain ⟨b₁, b₂, hb12, hb⟩ := Finset.card_eq_two.1 (hCR_card.trans h2)
        have hdisj : ∀ x ∈ ({a₁, a₂} : Finset (Fin n)), x ∉ ({b₁, b₂} : Finset (Fin n)) :=
          fun x hx hy => (Finset.mem_sdiff.1 (ha.symm ▸ hx)).2 (Finset.mem_sdiff.1 (hb.symm ▸ hy)).1
        have hne11 : a₁ ≠ b₁ := fun h => hdisj a₁ (by simp) (by simp [h])
        have hne12 : a₁ ≠ b₂ := fun h => hdisj a₁ (by simp) (by simp [h])
        have hne21 : a₂ ≠ b₁ := fun h => hdisj a₂ (by simp) (by simp [h])
        have hne22 : a₂ ≠ b₂ := fun h => hdisj a₂ (by simp) (by simp [h])
        rw [ha, hb, Finset.union_empty, Finset.union_empty, permOn_cclOffDiag_pair ha12 hb12]
        simp only [hne11, hne12, hne21, hne22, ↓reduceIte, mul_one,
          cclElem, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
          one_add_one_eq_two, mul_comm]
      · simp only [h0, h1, h2, show ¬(R \ C).card ≤ 2 by omega, ↓reduceIte]

private lemma sum_cclBlock_split {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    {R C : Finset (Fin n)} (hC : C ⊆ cclS n) :
    ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) C).coeff d =
      (∑ r ∈ C \ R, (cclBlock K (insert r R) C).coeff d) +
      (∑ r ∈ cclS n \ (R ∪ C), (cclBlock K (insert r R) C).coeff d) := by
  have hdisj : Disjoint (C \ R) (cclS n \ (R ∪ C)) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_sdiff.1 h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.1 h1).1)
  have hunion : cclS n \ R = (C \ R) ∪ (cclS n \ (R ∪ C)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hS, hR'⟩ => if h : x ∈ C then Or.inl ⟨h, hR'⟩ else Or.inr ⟨hS, by tauto⟩,
      fun h => h.elim (fun ⟨hC', hR'⟩ => ⟨hC hC', hR'⟩)
        (fun ⟨hS, h'⟩ => ⟨hS, fun h => h' (Or.inl h)⟩)⟩
  rw [hunion, Finset.sum_union hdisj]

private lemma insert_sdiff_of_mem {α : Type*} [DecidableEq α] {R C : Finset α} {r : α}
    (hr : r ∈ C) : insert r R \ C = R \ C ∧ insert r R ∪ C = R ∪ C :=
  ⟨Finset.insert_sdiff_of_mem R hr,
    by rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right R hr)]⟩

private lemma insert_sdiff_of_notMem {α : Type*} [DecidableEq α] {S R C : Finset α} {r : α}
    (hrR : r ∉ R) (hrC : r ∉ C) :
    insert r R \ C = insert r (R \ C) ∧ (insert r R \ C).card = (R \ C).card + 1 ∧
      S \ (insert r R ∪ C) = (S \ (R ∪ C)).erase r :=
  have h1 : insert r R \ C = insert r (R \ C) := Finset.insert_sdiff_of_notMem R hrC
  ⟨h1, by rw [h1, Finset.card_insert_of_notMem fun h => hrR (Finset.mem_sdiff.1 h).1],
    by rw [Finset.insert_union, Finset.sdiff_insert]⟩

private lemma card_sdiff_add_one {n : ℕ} {R C : Finset (Fin n)} (hcard : C.card = R.card + 1) :
    (C \ R).card = (R \ C).card + 1 := by
  finset_card

private lemma sum_cclBlock_coeff_of_formula {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    (F : ℕ → Finset (Fin n) → RatFunc K)
    (hF : ∀ {R' C' : Finset (Fin n)}, R' ⊆ cclS n → C' ⊆ cclS n → R'.card = C'.card →
      (cclBlock K R' C').coeff d = F (R' \ C').card (cclS n \ (R' ∪ C')))
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : C.card = R.card + 1) :
    ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) C).coeff d =
      (((R \ C).card + 1 : ℕ) : RatFunc K) * F (R \ C).card (cclS n \ (R ∪ C)) +
        ∑ r ∈ cclS n \ (R ∪ C), F ((R \ C).card + 1) ((cclS n \ (R ∪ C)).erase r) := by
  rw [sum_cclBlock_split d hC]
  have hci {r : Fin n} (hr : r ∈ cclS n \ R) : (insert r R).card = C.card := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hr).2, hcard]
  have h1 : ∀ r ∈ C \ R, (cclBlock K (insert r R) C).coeff d =
      F (R \ C).card (cclS n \ (R ∪ C)) := fun r hr => by
    have ⟨hRC, hU⟩ := insert_sdiff_of_mem (R := R) (Finset.mem_sdiff.1 hr).1
    rw [hF (Finset.insert_subset (hC (Finset.mem_sdiff.1 hr).1) hR) hC
      (hci (Finset.mem_sdiff.2 ⟨hC (Finset.mem_sdiff.1 hr).1, (Finset.mem_sdiff.1 hr).2⟩)),
      hRC, hU]
  have h2 : ∀ r ∈ cclS n \ (R ∪ C), (cclBlock K (insert r R) C).coeff d =
      F ((R \ C).card + 1) ((cclS n \ (R ∪ C)).erase r) := fun r hr => by
    have ⟨hrS, hrRC⟩ := Finset.mem_sdiff.1 hr
    have hrR : r ∉ R := fun h => hrRC (Finset.mem_union_left _ h)
    have hrC : r ∉ C := fun h => hrRC (Finset.mem_union_right _ h)
    have ⟨_, hkc, hU⟩ := insert_sdiff_of_notMem (S := cclS n) hrR hrC
    rw [hF (Finset.insert_subset hrS hR) hC (hci (Finset.mem_sdiff.2 ⟨hrS, hrR⟩)), hkc, hU]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_sdiff_add_one hcard,
    Finset.sum_congr rfl h2]

/-- Single-row sum of constant terms (`t ^ 0`) of `cclBlock K (insert r R) C`. -/
theorem sum_cclBlock_coeff_zero {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : C.card = R.card + 1) :
    ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) C).coeff 0 =
      if (R \ C).card = 0 then cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_cclBlock_coeff_of_formula 0 (fun k U => if k = 0 then cclElem K 0 U else 0)
    (fun hR' hC' hc' => cclBlock_coeff_zero hR' hC' hc') hR hC hcard]
  by_cases h0 : (R \ C).card = 0
  · simp [h0]
  · simp [h0]

/-- Single-row sum of linear terms (`t ^ 1`) of `cclBlock K (insert r R) C`. -/
theorem sum_cclBlock_coeff_one {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : C.card = R.card + 1) :
    ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) C).coeff 1 =
      if (R \ C).card = 0 then cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then 2 * cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_cclBlock_coeff_of_formula 1 (fun k U => if k = 1 then cclElem K 0 U else 0)
    (fun hR' hC' hc' => cclBlock_coeff_one hR' hC' hc') hR hC hcard]
  have he0 := sum_cclElem_erase (K := K) 0 (cclS n \ (R ∪ C)); norm_num at he0
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, zero_add, Nat.zero_ne_one, ↓reduceIte, mul_zero, zero_add, he0]
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, Nat.one_ne_zero, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        Finset.sum_const_zero, add_zero, Nat.cast_ofNat]
    · have hne1 : (R \ C).card + 1 ≠ 1 := by omega
      simp only [h0, h1, hne1, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]

/-- Single-row sum of quadratic terms (`t ^ 2`) of `cclBlock K (insert r R) C`. -/
theorem sum_cclBlock_coeff_two {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : C.card = R.card + 1) :
    ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) C).coeff 2 =
      if (R \ C).card = 0 then 3 * cclElem K 2 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then 4 * cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 2 then 6 * cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_cclBlock_coeff_of_formula 2
    (fun k U => if k = 0 then cclElem K 2 U else if k = 1 then cclElem K 1 U
      else if k = 2 then 2 * cclElem K 0 U else 0)
    (fun hR' hC' hc' => cclBlock_coeff_two hR' hC' hc') hR hC hcard]
  have he1 := sum_cclElem_erase (K := K) 1 (cclS n \ (R ∪ C))
  have he0 := sum_cclElem_erase (K := K) 0 (cclS n \ (R ∪ C))
  norm_num at he1 he0
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, he1]; ring
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, Nat.one_ne_zero, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        Nat.cast_ofNat, ← Finset.mul_sum, he0]; ring
    · by_cases h2 : (R \ C).card = 2
      · simp only [h2, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Finset.sum_const_zero,
          add_zero, Nat.cast_ofNat]; ring
      · have hne0 : (R \ C).card + 1 ≠ 0 := by omega
        have hne1 : (R \ C).card + 1 ≠ 1 := by omega
        have hne2 : (R \ C).card + 1 ≠ 2 := by omega
        simp only [h0, h1, h2, hne0, hne1, hne2, ↓reduceIte, Finset.sum_const_zero,
          mul_zero, add_zero]

private lemma sum_dbl_cclBlock_split {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) :
    ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, (cclBlock K (insert r R) (insert c C)).coeff d =
      (∑ c ∈ R \ C, ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) (insert c C)).coeff d) +
      (∑ c ∈ cclS n \ (R ∪ C), ∑ r ∈ cclS n \ R,
        (cclBlock K (insert r R) (insert c C)).coeff d) := by
  rw [Finset.sum_comm]
  have hdisj : Disjoint (R \ C) (cclS n \ (R ∪ C)) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_sdiff.1 h2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.1 h1).1)
  have hunion : cclS n \ C = (R \ C) ∪ (cclS n \ (R ∪ C)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hS, hC'⟩ => if h : x ∈ R then Or.inl ⟨h, hC'⟩
        else Or.inr ⟨hS, fun h' => h'.elim h hC'⟩,
      fun h => h.elim (fun ⟨hR', hC'⟩ => ⟨hR hR', hC'⟩)
        (fun ⟨hS, h'⟩ => ⟨hS, fun h => h' (Or.inr h)⟩)⟩
  rw [hunion, Finset.sum_union hdisj]

private lemma sdiff_insert_cases {α : Type*} [DecidableEq α] {S R C : Finset α} {c : α} :
    (c ∈ R → c ∉ C → R \ insert c C = (R \ C).erase c ∧ (R \ insert c C).card = (R \ C).card - 1 ∧
      S \ (R ∪ insert c C) = S \ (R ∪ C)) ∧
    (c ∉ R → R \ insert c C = R \ C ∧ S \ (R ∪ insert c C) = (S \ (R ∪ C)).erase c) :=
  ⟨fun hc hcC =>
      ⟨Finset.sdiff_insert R C c,
        by rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hc, hcC⟩)],
        by rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left C hc)]⟩,
    fun hcR =>
      ⟨by rw [Finset.sdiff_insert,
          Finset.erase_eq_of_notMem fun h => hcR (Finset.mem_sdiff.1 h).1],
        by rw [Finset.union_insert, Finset.sdiff_insert]⟩⟩

private lemma sum_sum_cclBlock_coeff_of_formula {K : Type*} [Field K] {n : ℕ} (d : ℕ)
    (G : ℕ → Finset (Fin n) → RatFunc K)
    (hG : ∀ {R' C' : Finset (Fin n)}, R' ⊆ cclS n → C' ⊆ cclS n → C'.card = R'.card + 1 →
      ∑ r ∈ cclS n \ R', (cclBlock K (insert r R') C').coeff d =
        G (R' \ C').card (cclS n \ (R' ∪ C')))
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, (cclBlock K (insert r R) (insert c C)).coeff d =
      ((R \ C).card : RatFunc K) * G ((R \ C).card - 1) (cclS n \ (R ∪ C)) +
        ∑ c ∈ cclS n \ (R ∪ C), G (R \ C).card ((cclS n \ (R ∪ C)).erase c) := by
  rw [sum_dbl_cclBlock_split d hR]
  have h1 : ∀ c ∈ R \ C, ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) (insert c C)).coeff d =
      G ((R \ C).card - 1) (cclS n \ (R ∪ C)) := fun c hc => by
    have ⟨hcR, hcC⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨_, hkc, hU⟩ := (sdiff_insert_cases (S := cclS n) (R := R) (C := C)).1 hcR hcC
    rw [hG hR (Finset.insert_subset (hR hcR) hC)
      (by rw [Finset.card_insert_of_notMem hcC, hcard]), hkc, hU]
  have h2 : ∀ c ∈ cclS n \ (R ∪ C),
      ∑ r ∈ cclS n \ R, (cclBlock K (insert r R) (insert c C)).coeff d =
      G (R \ C).card ((cclS n \ (R ∪ C)).erase c) := fun c hc => by
    have ⟨hcS, hcRC⟩ := Finset.mem_sdiff.1 hc
    have hcR : c ∉ R := fun h => hcRC (Finset.mem_union_left _ h)
    have hcC : c ∉ C := fun h => hcRC (Finset.mem_union_right _ h)
    obtain ⟨hRC, hU⟩ := (sdiff_insert_cases (S := cclS n) (R := R) (C := C)).2 hcR
    rw [hG hR (Finset.insert_subset hcS hC)
      (by rw [Finset.card_insert_of_notMem hcC, hcard]), hRC, hU]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Finset.sum_congr rfl h2]

/-- Double row/column sum of constant terms (`t ^ 0`) of `cclBlock K (insert r R) (insert c C)`. -/
theorem sum_sum_cclBlock_coeff_zero {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, (cclBlock K (insert r R) (insert c C)).coeff 0 =
      if (R \ C).card = 0 then cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_sum_cclBlock_coeff_of_formula 0 (fun k U => if k = 0 then cclElem K 0 U else 0)
    (fun hR' hC' hc' => sum_cclBlock_coeff_zero hR' hC' hc') hR hC hcard]
  have he0 := sum_cclElem_erase (K := K) 0 (cclS n \ (R ∪ C)); norm_num at he0
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, he0]
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, Nat.one_ne_zero, Nat.sub_self, ↓reduceIte, Nat.cast_one, one_mul,
        Finset.sum_const_zero, add_zero]
    · have hs0 : (R \ C).card - 1 ≠ 0 := by omega
      simp only [h0, h1, hs0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]

/-- Double row/column sum of linear terms (`t ^ 1`) of `cclBlock K (insert r R) (insert c C)`. -/
theorem sum_sum_cclBlock_coeff_one {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, (cclBlock K (insert r R) (insert c C)).coeff 1 =
      if (R \ C).card = 0 then 2 * cclElem K 2 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then 3 * cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 2 then 4 * cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_sum_cclBlock_coeff_of_formula 1
    (fun k U => if k = 0 then cclElem K 1 U else if k = 1 then 2 * cclElem K 0 U else 0)
    (fun hR' hC' hc' => sum_cclBlock_coeff_one hR' hC' hc') hR hC hcard]
  have he1 := sum_cclElem_erase (K := K) 1 (cclS n \ (R ∪ C))
  have he0 := sum_cclElem_erase (K := K) 0 (cclS n \ (R ∪ C)); norm_num at he1 he0
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, he1]
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, Nat.one_ne_zero, Nat.sub_self, ↓reduceIte, Nat.cast_one, one_mul,
        ← Finset.mul_sum, he0]; ring
    · by_cases h2 : (R \ C).card = 2
      · simp only [h2, Nat.reduceSub, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          Finset.sum_const_zero, add_zero, Nat.cast_ofNat]; ring
      · have hs0 : (R \ C).card - 1 ≠ 0 := by omega
        have hs1 : (R \ C).card - 1 ≠ 1 := by omega
        simp only [h0, h1, h2, hs0, hs1, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]

/-- Double row/column sum of quadratic terms (`t ^ 2`) of `cclBlock K (insert r R) (insert c C)`. -/
theorem sum_sum_cclBlock_coeff_two {K : Type*} [Field K] {n : ℕ}
    {R C : Finset (Fin n)} (hR : R ⊆ cclS n) (hC : C ⊆ cclS n) (hcard : R.card = C.card) :
    ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, (cclBlock K (insert r R) (insert c C)).coeff 2 =
      if (R \ C).card = 0 then 9 * cclElem K 3 (cclS n \ (R ∪ C))
      else if (R \ C).card = 1 then 11 * cclElem K 2 (cclS n \ (R ∪ C))
      else if (R \ C).card = 2 then 14 * cclElem K 1 (cclS n \ (R ∪ C))
      else if (R \ C).card = 3 then 18 * cclElem K 0 (cclS n \ (R ∪ C)) else 0 := by
  rw [sum_sum_cclBlock_coeff_of_formula 2
    (fun k U => if k = 0 then 3 * cclElem K 2 U else if k = 1 then 4 * cclElem K 1 U
      else if k = 2 then 6 * cclElem K 0 U else 0)
    (fun hR' hC' hc' => sum_cclBlock_coeff_two hR' hC' hc') hR hC hcard]
  have he2 := sum_cclElem_erase (K := K) 2 (cclS n \ (R ∪ C))
  have he1 := sum_cclElem_erase (K := K) 1 (cclS n \ (R ∪ C))
  have he0 := sum_cclElem_erase (K := K) 0 (cclS n \ (R ∪ C))
  norm_num at he2 he1 he0
  by_cases h0 : (R \ C).card = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, ← Finset.mul_sum, he2]; ring
  · by_cases h1 : (R \ C).card = 1
    · simp only [h1, Nat.one_ne_zero, Nat.sub_self, ↓reduceIte, Nat.cast_one, one_mul,
        ← Finset.mul_sum, he1]; ring
    · by_cases h2 : (R \ C).card = 2
      · simp only [h2, Nat.reduceSub, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          Nat.cast_ofNat, ← Finset.mul_sum, he0]; ring
      · by_cases h3 : (R \ C).card = 3
        · simp only [h3, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, Finset.sum_const_zero,
            add_zero, Nat.cast_ofNat]; ring
        · have hs0 : (R \ C).card - 1 ≠ 0 := by omega
          have hs1 : (R \ C).card - 1 ≠ 1 := by omega
          have hs2 : (R \ C).card - 1 ≠ 2 := by omega
          simp only [h0, h1, h2, h3, hs0, hs1, hs2, ↓reduceIte, Finset.sum_const_zero,
            mul_zero, add_zero]

/-- Symmetry of the block permanent under swapping deleted row and column sets. -/
theorem cclBlock_swap {K : Type*} [Field K] {n : ℕ} (R C : Finset (Fin n)) :
    cclBlock K C R = cclBlock K R C := by
  let M : Matrix (Fin n) (Fin n) (Polynomial (RatFunc K)) :=
    Matrix.diagonal (fun i => Polynomial.C (cclDiagWeight K i)) +
      (Polynomial.X : Polynomial (RatFunc K)) •
        Matrix.of fun i j => if i = j then (0 : Polynomial (RatFunc K)) else 1
  have hT : Matrix.transpose M = M := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [M, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij),
        Matrix.smul_apply, Matrix.of_apply, hij, Ne.symm hij, ↓reduceIte, smul_eq_mul]
  rw [cclBlock, cclBlock, ← Cslib.ForMathlib.Matrix.permOn_transpose, hT]

end Cslib.Circuits.Arithmetic.CaiChenLi.Internal
