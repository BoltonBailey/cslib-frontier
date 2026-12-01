/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smolensky Direct-Product Bound for Multiplicative Phase Characters

This module proves an unconditional direct-product agreement upper bound for a `t`-tuple of
low-degree Boolean polynomials `P : Fin t → ((Fin t × Fin n) → Bool) → F` simultaneously agreeing
with the `t` individual block multiplicative phase characters
`x ↦ ω ^ weight (fun j => x (i, j))` (`i : Fin t`) over an arbitrary field `F` and any `ω : F`
with `ω ≠ 0` and `ω ≠ 1`.

**Provenance.** This is an original direct-product extension of Smolensky's polynomial-degree
method [Smolensky1987] (compare the single-block agreement bound
`Cslib.BitString.card_agree_phaseChar_le` in
`CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase`), extending it from one polynomial
agreeing with one phase character to simultaneous agreement of `t` degree-`D` polynomials with `t`
block characters via a blockwise subspace-dimension bound (`card_agree_phaseChar_direct_product_le`)
and Hoeffding concentration across the `t` independent blocks (`card_blockExcess_le_exp`).

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.blockExcess`: total coordinate excess
  `∑ i, (#(U ∩ block_i) - n / 2)` across `t` blocks of width `n`.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.card_agree_phaseChar_direct_product_le`:
  subspace dimension bound on the number of inputs where a `t`-tuple of degree-`D` polynomials
  simultaneously agrees with the `t` individual block phase characters.
* `Cslib.Circuits.Boolean.Smolensky.card_blockExcess_le_exp`: Hoeffding
  concentration upper bound on the number of coordinate subsets of small block excess.
* `Cslib.Circuits.Boolean.Smolensky.smolensky_phaseChar_direct_product`:
  combined exponential direct-product agreement bound `#G / 2 ^ (t * n) ≤ exp (-(9 / 50) * t)`.

## References

* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped Real

/-! ### Direct-product bound for block multiplicative phase characters -/

/-- Excess count of a coordinate subset `U ⊆ Fin t × Fin n` above half-size `n / 2` in each block,
summed across all `t` blocks: `∑ i : Fin t, (#(U ∩ block_i) - n / 2)`. -/
def blockExcess {t n : ℕ} (U : Finset (Fin t × Fin n)) : ℕ :=
  ∑ i : Fin t, ((U.filter fun p => p.1 = i).card - n / 2)

/-- Unfolding equation for `blockExcess`. -/
theorem blockExcess_eq {t n : ℕ} (U : Finset (Fin t × Fin n)) :
    blockExcess U = ∑ i : Fin t, ((U.filter fun p => p.1 = i).card - n / 2) := by
  rfl

/-- Bilinear closure for products of elements in spans of functions: if every generator product
lies in `W`, then `f * g ∈ W` for all `f ∈ span F S₁` and `g ∈ span F S₂`. -/
private theorem mul_mem_of_span_mul {F α : Type*} [Field F]
    {S₁ S₂ : Set (α → F)} {W : Submodule F (α → F)}
    (h : ∀ u ∈ S₁, ∀ v ∈ S₂, u * v ∈ W)
    {f g : α → F} (hf : f ∈ Submodule.span F S₁) (hg : g ∈ Submodule.span F S₂) :
    f * g ∈ W := by
  have hle : Submodule.span F S₁ * Submodule.span F S₂ ≤ W := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv
  exact hle (Submodule.mul_mem_mul hf hg)

/-- Block-excess subadditivity: `blockExcess (A ∪ B) ≤ #A` whenever `#(B ∩ block_i) ≤ n / 2` for
every block `i : Fin t`. -/
private theorem blockExcess_union_le {t n : ℕ} (A B : Finset (Fin t × Fin n))
    (hB : ∀ i : Fin t, (B.filter fun p => p.1 = i).card ≤ n / 2) :
    blockExcess (A ∪ B) ≤ A.card := by
  rw [blockExcess_eq]
  have hblock : ∀ i : Fin t,
      ((A ∪ B).filter fun p => p.1 = i).card - n / 2 ≤ (A.filter fun p => p.1 = i).card := by
    intro i
    have hsub : (A ∪ B).filter (fun p => p.1 = i) ⊆
        (A.filter fun p => p.1 = i) ∪ (B.filter fun p => p.1 = i) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
      rcases hp.1 with h1 | h2
      · exact Or.inl ⟨h1, hp.2⟩
      · exact Or.inr ⟨h2, hp.2⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBi := hB i
    omega
  have hsum : ∑ i : Fin t, (A.filter fun p => p.1 = i).card = A.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t))
        (fun i => A.filter fun p => p.1 = i) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hcard := Finset.card_biUnion hdisj
    rw [← hcard]
    congr 1; ext p; simp
  exact (Finset.sum_le_sum fun i _ => hblock i).trans_eq hsum

/-- **Direct-product subspace cardinality bound** (original extension of Smolensky's method
[Smolensky1987]): let `F` be a field and `ω ∈ F` with `ω ≠ 0` and `ω ≠ 1`. Suppose
`P : Fin t → ((Fin t × Fin n) → Bool) → F` are `t` polynomials of degree at most `D` that agree
simultaneously on `G : Finset ((Fin t × Fin n) → Bool)` with the `t` block multiplicative phase
characters `x ↦ ω ^ weight (fun j => x (i, j))`. Then
`#G ≤ #{U : Finset (Fin t × Fin n) | blockExcess U ≤ t * D}`. -/
theorem card_agree_phaseChar_direct_product_le {F : Type*} [Field F] {t n D : ℕ}
    {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    {P : Fin t → ((Fin t × Fin n) → Bool) → F}
    (hP : ∀ i : Fin t, P i ∈ lowDegree F (Fin t × Fin n) D)
    (G : Finset ((Fin t × Fin n) → Bool))
    (hG : ∀ x ∈ G, ∀ i : Fin t, P i x = ω ^ BitString.weight (fun j : Fin n => x (i, j))) :
    #G ≤ #(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) := by
  classical
  let goodSets : Finset (Finset (Fin t × Fin n)) :=
    Finset.univ.filter fun U => blockExcess U ≤ t * D
  let V : Submodule F (((Fin t × Fin n) → Bool) → F) :=
    Submodule.span F (monomial F '' (goodSets : Set (Finset (Fin t × Fin n))))
  have hfinrank_V : Module.finrank F V ≤ goodSets.card := by
    have h1 := finrank_span_le_card (R := F)
      (monomial F '' (goodSets : Set (Finset (Fin t × Fin n))))
    have h2 : (monomial F '' (goodSets : Set (Finset (Fin t × Fin n)))).toFinset.card ≤
        goodSets.card := by
      have hsub : (monomial F '' (goodSets : Set (Finset (Fin t × Fin n)))).toFinset ⊆
          goodSets.image (monomial F) := by
        intro f hf
        simp only [Set.mem_toFinset, Set.mem_image, Finset.mem_coe] at hf
        obtain ⟨U, hU, rfl⟩ := hf
        exact Finset.mem_image.mpr ⟨U, hU, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact h1.trans (by simpa [Set.toFinset_card] using h2)
  -- Blockwise degree-1 inverse factor `invFactor p x = ω⁻¹ * (1 + ω - ω ^ (x p).toNat)`.
  let invFactor (p : Fin t × Fin n) (x : (Fin t × Fin n) → Bool) : F :=
    ω⁻¹ * (1 + ω - ω ^ (x p).toNat)
  have hinv_lin (p : Fin t × Fin n) :
      invFactor p = 1 - (ω⁻¹ * (ω - 1)) • monomial F {p} := by
    funext x
    simp only [invFactor, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, monomial,
      Finset.prod_singleton]
    cases x p
    · simp [bitVal, inv_mul_cancel₀ hω0]
    · simp only [Bool.toNat_true, pow_one, add_sub_cancel_right, bitVal_true, mul_one]
      rw [mul_sub, mul_one, inv_mul_cancel₀ hω0]; ring
  have hinv_mul (T : Finset (Fin t × Fin n)) (x : (Fin t × Fin n) → Bool) :
      phaseChar ω T x * ∏ p ∈ T, invFactor p x = 1 := by
    rw [phaseChar, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p _ => by
      dsimp only [invFactor]
      cases x p
      · simp [inv_mul_cancel₀ hω0]
      · simp [mul_inv_cancel₀ hω0]
  -- Every function `f * g` with `f ∈ lowDegree F _ (t * D)` and `g` in the span of monomials
  -- supported on `B` with `∀ i, #(B ∩ block_i) ≤ n / 2` lies in `V`.
  let halfBlockSpan : Submodule F (((Fin t × Fin n) → Bool) → F) :=
    Submodule.span F {m | ∃ B : Finset (Fin t × Fin n),
      (∀ i : Fin t, (B.filter fun p => p.1 = i).card ≤ n / 2) ∧ m = monomial F B}
  have hmul_mem_V : ∀ {f g : ((Fin t × Fin n) → Bool) → F},
      f ∈ lowDegree F (Fin t × Fin n) (t * D) → g ∈ halfBlockSpan → f * g ∈ V :=
    fun hf hg => mul_mem_of_span_mul (fun _ hf₀ _ hg₀ => by
      obtain ⟨A, hA_card, rfl⟩ := hf₀
      obtain ⟨B, hB_card, rfl⟩ := hg₀
      rw [monomial_mul]
      exact Submodule.subset_span ⟨A ∪ B, Finset.mem_filter.mpr
        ⟨mem_univ _, (blockExcess_union_le A B hB_card).trans hA_card⟩, rfl⟩) hf hg
  -- Any product of affine functions on a subset `W ⊆ block_i` lies in the span of
  -- `{monomial F B | B ⊆ W}`.
  have hblock_factor : ∀ (W : Finset (Fin t × Fin n))
      (a b : (Fin t × Fin n) → F),
        (∏ p ∈ W, (a p • monomial F ∅ + b p • monomial F {p})) ∈
          Submodule.span F {m | ∃ B : Finset (Fin t × Fin n), B ⊆ W ∧ m = monomial F B} := by
    intro W a b
    induction W using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, ← monomial_empty (R := F)]
      exact Submodule.subset_span ⟨∅, Finset.Subset.refl _, rfl⟩
    | insert q W hq ih =>
      rw [Finset.prod_insert hq]
      have hu : a q • monomial F ∅ + b q • monomial F {q} ∈
          Submodule.span F ({monomial F ∅, monomial F {q}} : Set _) :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      refine mul_mem_of_span_mul (fun u hu' v hv' => ?_) hu ih
      obtain ⟨B, hBW, rfl⟩ := hv'
      rcases hu' with rfl | rfl
      · rw [monomial_mul]
        exact Submodule.subset_span ⟨∅ ∪ B, by
          simpa using hBW.trans (Finset.subset_insert q W), rfl⟩
      · rw [monomial_mul]
        exact Submodule.subset_span ⟨{q} ∪ B, by
          intro p hp; simp only [Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with hpq | hp
          · rw [hpq]; exact Finset.mem_insert_self q W
          · exact Finset.mem_insert_of_mem (hBW hp), rfl⟩
  -- Product across blocks `i ∈ s` of block-`i` factors of size `≤ n / 2` lies in the bounded span.
  have hprod_blocks_mem : ∀ (s : Finset (Fin t)) (W : Fin t → Finset (Fin t × Fin n)),
      (∀ i ∈ s, (∀ p ∈ W i, p.1 = i) ∧ (W i).card ≤ n / 2) →
      ∀ (f : Fin t → ((Fin t × Fin n) → Bool) → F),
        (∀ i ∈ s, f i ∈ Submodule.span F {m | ∃ B, B ⊆ W i ∧ m = monomial F B}) →
        (∏ i ∈ s, f i) ∈
          Submodule.span F {m | ∃ B : Finset (Fin t × Fin n),
            (∀ i : Fin t, (B.filter fun p => p.1 = i).card ≤ if i ∈ s then n / 2 else 0) ∧
            m = monomial F B} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _ _
      rw [Finset.prod_empty, ← monomial_empty (R := F)]
      exact Submodule.subset_span ⟨∅, fun i => by simp, rfl⟩
    | insert i s his ih =>
      intro W hW f hf
      rw [Finset.prod_insert his]
      have hrest := ih W (fun j hj => hW j (Finset.mem_insert_of_mem hj)) f
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hfi := hf i (Finset.mem_insert_self i s)
      have hWi := hW i (Finset.mem_insert_self i s)
      refine mul_mem_of_span_mul (fun _ hm₁ _ hm₂ => ?_) hfi hrest
      obtain ⟨B₁, hB₁W, rfl⟩ := hm₁
      obtain ⟨B₂, hB₂, rfl⟩ := hm₂
      rw [monomial_mul]
      refine Submodule.subset_span ⟨B₁ ∪ B₂, fun j => ?_, rfl⟩
      by_cases hji : j = i
      · subst hji
        have hB₂_empty : (B₂.filter fun p => p.1 = j).card = 0 := by
          have h0 := hB₂ j
          rw [ite_eq_right his] at h0
          exact Nat.eq_zero_of_le_zero h0
        have hsub : (B₁ ∪ B₂).filter (fun p => p.1 = j) ⊆ B₁ ∪ (B₂.filter fun p => p.1 = j) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
          rcases hp.1 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hp.2⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hB₁_le : B₁.card ≤ n / 2 := (Finset.card_le_card hB₁W).trans hWi.2
        simp only [Finset.mem_insert_self, ↓reduceIte]
        omega
      · have hB₁_empty : (B₁.filter fun p => p.1 = j).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp; exact fun heq => hji (heq.symm.trans (hWi.1 p (hB₁W hp)))
        have hsub : (B₁ ∪ B₂).filter (fun p => p.1 = j) ⊆
            (B₁.filter fun p => p.1 = j) ∪ (B₂.filter fun p => p.1 = j) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
          rcases hp.1 with h1 | h2
          · exact Or.inl ⟨h1, hp.2⟩
          · exact Or.inr ⟨h2, hp.2⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hB₂j := hB₂ j
        simp only [Finset.mem_insert, hji, false_or]
        omega
  -- Show every `phaseChar ω S` agrees on `G` with an element of `V`.
  have hphase_agree : ∀ S : Finset (Fin t × Fin n), ∃ p ∈ V, ∀ x ∈ G, p x = phaseChar ω S x := by
    intro S
    let blk (i : Fin t) : Finset (Fin t × Fin n) := Finset.univ.filter fun p => p.1 = i
    let Si (i : Fin t) : Finset (Fin t × Fin n) := S.filter fun p => p.1 = i
    let big : Finset (Fin t) := Finset.univ.filter fun i => ¬(Si i).card ≤ n / 2
    let Wi (i : Fin t) : Finset (Fin t × Fin n) :=
      if (Si i).card ≤ n / 2 then Si i else blk i \ Si i
    let factor (i : Fin t) : ((Fin t × Fin n) → Bool) → F :=
      if (Si i).card ≤ n / 2 then phaseChar ω (Si i)
      else ∏ p ∈ blk i \ Si i, invFactor p
    let Q_big : ((Fin t × Fin n) → Bool) → F := ∏ i ∈ big, P i
    let R_blocks : ((Fin t × Fin n) → Bool) → F := ∏ i : Fin t, factor i
    have hQ_deg : Q_big ∈ lowDegree F (Fin t × Fin n) (t * D) := by
      have h1 : Q_big ∈ lowDegree F (Fin t × Fin n) (big.card * D) :=
        prod_mem_lowDegree big fun i _ => hP i
      have hcard : big.card ≤ t := (Finset.card_le_univ big).trans (by simp)
      exact lowDegree_mono (Nat.mul_le_mul_right D hcard) h1
    have hWi_prop : ∀ i ∈ (Finset.univ : Finset (Fin t)),
        (∀ p ∈ Wi i, p.1 = i) ∧ (Wi i).card ≤ n / 2 := by
      intro i _
      dsimp only [Wi]
      split_ifs with hle
      · exact ⟨fun p hp => (Finset.mem_filter.mp hp).2, hle⟩
      · refine ⟨fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2, ?_⟩
        have hblk_card : (blk i).card = n := by
          refine (Finset.card_bij (fun p _ => p.2) (fun _ _ => mem_univ _) ?_ ?_).trans (by simp)
          · intro p₁ hp₁ p₂ hp₂ h
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (h1.trans h2.symm) h
          · intro j _; exact ⟨(i, j), by simp [blk], rfl⟩
        have hsub : Si i ⊆ blk i := fun p hp =>
          Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hp).2⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hblk_card]
        omega
    have hfactor_mem : ∀ i ∈ (Finset.univ : Finset (Fin t)),
        factor i ∈ Submodule.span F {m | ∃ B, B ⊆ Wi i ∧ m = monomial F B} := by
      intro i _
      dsimp only [factor, Wi]
      split_ifs with hle
      · have hph : phaseChar ω (Si i) =
            ∏ p ∈ Si i, ((1 : F) • monomial F ∅ + (ω - 1) • monomial F {p}) := by
          funext x
          simp only [phaseChar, Finset.prod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            monomial, Finset.prod_empty, Finset.prod_singleton, mul_one]
          refine Finset.prod_congr rfl fun p _ => ?_
          cases x p <;> simp [bitVal]
        rw [hph]
        exact hblock_factor (Si i) _ _
      · have hinv_eq : (∏ p ∈ blk i \ Si i, invFactor p) =
            ∏ p ∈ blk i \ Si i,
              ((1 : F) • monomial F ∅ + (-(ω⁻¹ * (ω - 1))) • monomial F {p}) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [hinv_lin p]
          funext x; simp [monomial]; ring
        rw [hinv_eq]
        exact hblock_factor (blk i \ Si i) _ _
    have hR_mem : R_blocks ∈ halfBlockSpan := by
      have h := hprod_blocks_mem Finset.univ Wi hWi_prop factor hfactor_mem
      refine Submodule.span_mono ?_ h
      rintro m ⟨B, hB, rfl⟩
      exact ⟨B, fun i => by simpa using hB i, rfl⟩
    refine ⟨Q_big * R_blocks, hmul_mem_V hQ_deg hR_mem, fun x hx => ?_⟩
    simp only [Pi.mul_apply, Q_big, R_blocks, Finset.prod_apply]
    -- Factor `phaseChar ω S x` across the `t` disjoint blocks `Si i`.
    have hS_part : S = Finset.univ.biUnion Si := by ext p; simp [Si]
    have hS_prod : phaseChar ω S x = ∏ i : Fin t, phaseChar ω (Si i) x := by
      rw [hS_part, phaseChar, Finset.prod_biUnion]
      · rfl
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
          hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hS_prod]
    have hQ_eq : (∏ i ∈ big, P i x) =
        ∏ i : Fin t, (if (Si i).card ≤ n / 2 then (1 : F) else P i x) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    rw [hQ_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [factor]
    split_ifs with hle
    · rw [one_mul]
    · rw [hG x hx i]
      have hblk_ph : phaseChar ω (blk i) x = ω ^ BitString.weight (fun j : Fin n => x (i, j)) := by
        rw [phaseChar, BitString.weight_eq_sum_toNat, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_bij (fun p _ => p.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
        · intro j _; exact ⟨(i, j), by simp [blk], rfl⟩
        · intro p hp; rw [show p = (i, p.2) from Prod.ext (Finset.mem_filter.mp hp).2 rfl]
      rw [← hblk_ph]
      have hsub : Si i ⊆ blk i := fun p hp =>
        Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hp).2⟩
      have hunion : Si i ∪ (blk i \ Si i) = blk i := Finset.union_sdiff_of_subset hsub
      have hph_split : phaseChar ω (blk i) x =
          phaseChar ω (Si i) x * phaseChar ω (blk i \ Si i) x := by
        conv_lhs => rw [← hunion]
        exact phaseChar_union ω disjoint_sdiff_self_right x
      rw [hph_split, mul_assoc, Finset.prod_apply, hinv_mul (blk i \ Si i) x, mul_one]
  -- Every function `f : ((Fin t × Fin n) → Bool) → F` is a linear combination of `phaseChar ω S`.
  have hV_agree : ∀ f : ((Fin t × Fin n) → Bool) → F, ∃ p ∈ V, ∀ x ∈ G, p x = f x := by
    intro f
    have hf : f ∈ Submodule.span F (Set.range (phaseChar ω (ι := Fin t × Fin n))) := by
      have hle : lowDegree F (Fin t × Fin n) (Fintype.card (Fin t × Fin n)) ≤
          Submodule.span F (Set.range (phaseChar ω (ι := Fin t × Fin n))) := by
        rw [lowDegree, Submodule.span_le]
        rintro _ ⟨S, _, rfl⟩
        have hfun : monomial F S = ∑ T ∈ S.powerset,
            ((ω - 1)⁻¹ ^ #S * (-1 : F) ^ #(S \ T)) • phaseChar ω T := funext fun x => by
          simp only [monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phaseChar]
          have hsplit : ∏ i ∈ S, bitVal F (x i) =
              ∏ i ∈ S, ((ω - 1)⁻¹ * (ω ^ (x i).toNat + (-1 : F))) :=
            Finset.prod_congr rfl fun i _ => by
              cases x i <;> simp [bitVal, ← sub_eq_add_neg, inv_mul_cancel₀ (sub_ne_zero.2 hω1)]
          rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by rw [Finset.prod_const]; ring
        exact hfun ▸ Submodule.sum_mem _ fun T _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
      exact hle (mem_lowDegree_self f)
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨S, rfl⟩ := hg; exact hphase_agree S
    | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨p₁, hp₁, h1⟩ := ih1
      obtain ⟨p₂, hp₂, h2⟩ := ih2
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx => by simp [h1 x hx, h2 x hx]⟩
    | smul c _ _ ih =>
      obtain ⟨p, hp, h1⟩ := ih
      exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx => by simp [h1 x hx]⟩
  -- Surjectivity of restriction `V →ₗ[F] (G → F)` bounds `#G ≤ finrank V ≤ #goodSets`.
  let restrict : V →ₗ[F] (G → F) :=
    { toFun := fun p x => p.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective restrict := fun g => by
    obtain ⟨p, hp, hpx⟩ := hV_agree fun x => if hx : x ∈ G then g ⟨x, hx⟩ else 0
    exact ⟨⟨p, hp⟩, funext fun x => (hpx x.val x.property).trans (dite_eq_left x.property)⟩
  have h := LinearMap.finrank_range_le restrict
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  exact h.trans hfinrank_V

/-- **Exponential Hoeffding bound on `blockExcess`** (combinatorial half of the direct-product
bound): whenever `100 * (10 * D + 1)^2 ≤ n + 1`, the fraction of subsets
`U : Finset (Fin t × Fin n)` with `blockExcess U ≤ t * D` is at most `exp (-(9 / 50) * t)`. -/
theorem card_blockExcess_le_exp {t n D : ℕ} (hn : 100 * (10 * D + 1) ^ 2 ≤ n + 1) :
    (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) /
      (2 : ℝ) ^ (t * n) ≤ Real.exp (-(9 / 50 : ℝ) * (t : ℝ)) := by
  classical
  let s : ℕ := 10 * D + 1
  -- Identify `Finset (Fin t × Fin n)` with `Fin t → Finset (Fin n)`.
  let eBlock : (Fin t → Finset (Fin n)) ≃ Finset (Fin t × Fin n) :=
    { toFun := fun f => Finset.univ.biUnion fun i => (f i).image fun j => (i, j)
      invFun := fun U i => Finset.univ.filter fun j => (i, j) ∈ U
      left_inv := fun f => by
        funext i; ext j; simp
      right_inv := fun U => by
        ext ⟨i, j⟩; simp }
  have hfilter_card (f : Fin t → Finset (Fin n)) (i : Fin t) :
      ((eBlock f).filter fun p => p.1 = i).card = (f i).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [eBlock, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, true_and] at hp
      obtain ⟨⟨i', j, hj, rfl⟩, rfl⟩ := hp
      exact hj
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    · intro j hj
      exact ⟨(i, j), by simp [eBlock, hj], rfl⟩
  have hexcess_eq (f : Fin t → Finset (Fin n)) :
      blockExcess (eBlock f) = ∑ i : Fin t, ((f i).card - n / 2) := by
    rw [blockExcess_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hfilter_card f i]
  -- Handle `t = 0` directly; for `t ≥ 1`, apply Hoeffding concentration across the `t` blocks.
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [blockExcess_eq]
  let U_n : PMF (Finset (Fin n)) := PMF.uniformOfFintype (Finset (Fin n))
  let score : Fin t → Finset (Fin n) → ℝ := fun _ A => if n / 2 + s ≤ A.card then 1 else 0
  have hscore : ∀ i A, A ∈ U_n.support → score i A ∈ Set.Icc 0 1 := by
    intro _ A _; dsimp only [score]; split_ifs <;> norm_num
  have hsmall_le :
      (#(Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ n / 2 + 10 * D) : ℝ) ≤
      (6 / 10 : ℝ) * (2 : ℝ) ^ n := by
    have hnat : 10 * (Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ n / 2 + 10 * D).card ≤
        6 * 2 ^ n := ten_mul_card_filter_card_le_le n (10 * D) hn
    have hreal : (10 : ℝ) *
        (#(Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ n / 2 + 10 * D) : ℝ) ≤
        6 * (2 : ℝ) ^ n := by exact_mod_cast hnat
    linarith
  have hlarge_ge :
      (4 / 10 : ℝ) * (2 : ℝ) ^ n ≤
      (#(Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card) : ℝ) := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun A => A.card ≤ n / 2 + 10 * D) (fun _ => (1 : ℕ))
    have hcompl : (Finset.univ.filter fun A : Finset (Fin n) => ¬A.card ≤ n / 2 + 10 * D) =
        Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]; omega
    simp only [hcompl, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin] at htot
    have htotR : (#(Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ n / 2 + 10 * D) : ℝ) +
        (#(Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast htot
    linarith
  have hmean_ge : ∀ i : Fin t, (4 / 10 : ℝ) ≤ ∑ A : Finset (Fin n), (U_n A).toReal * score i A := by
    intro i
    have hcard : Fintype.card (Finset (Fin n)) = 2 ^ n := by
      rw [Fintype.card_finset, Fintype.card_fin]
    have hsum : ∑ A : Finset (Fin n), (U_n A).toReal * score i A =
        (#(Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card) : ℝ) / (2 : ℝ) ^ n := by
      simp only [U_n, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, hcard, Nat.cast_pow,
        Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, score]
      rw [← Finset.mul_sum, inv_mul_eq_div]
      congr 1
      simp [Finset.sum_boole]
    rw [hsum, le_div_iff₀ (by positivity)]
    exact hlarge_ge
  have hmean_sum_ge : (4 / 10 : ℝ) * (t : ℝ) ≤
      ∑ i : Fin t, ∑ A : Finset (Fin n), (U_n A).toReal * score i A := by
    calc (4 / 10 : ℝ) * (t : ℝ)
        = ∑ _i : Fin t, (4 / 10 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin t, ∑ A : Finset (Fin n), (U_n A).toReal * score i A :=
          Finset.sum_le_sum fun i _ => hmean_ge i
  have hsub : {f : Fin t → Finset (Fin n) | blockExcess (eBlock f) ≤ t * D} ⊆
      {f : Fin t → Finset (Fin n) |
        ∑ i : Fin t, score i (f i) ≤
          (∑ i : Fin t, ∑ A : Finset (Fin n), (U_n A).toReal * score i A) -
            (Fintype.card (Fin t) : ℝ) * (3 / 10 : ℝ)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, hexcess_eq] at hf ⊢
    have hcnt_le : s * (Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card).card ≤
      t * D := by
      calc s * (Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin t => n / 2 + s ≤ (f i).card), s := by
            simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t => n / 2 + s ≤ (f i).card),
              ((f i).card - n / 2) :=
            Finset.sum_le_sum fun i hi => by
              have := (Finset.mem_filter.mp hi).2; omega
        _ ≤ ∑ i : Fin t, ((f i).card - n / 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ t * D := hf
    have hsum_score : ∑ i : Fin t, score i (f i) =
        (#(Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card) : ℝ) := by
      simp only [score, Finset.sum_boole]
    have hscore_le : ∑ i : Fin t, score i (f i) ≤ (1 / 10 : ℝ) * (t : ℝ) := by
      rw [hsum_score]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp only [s]; positivity
      have hcntR : (s : ℝ) * (#(Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card) : ℝ) ≤
          (t : ℝ) * (D : ℝ) := by exact_mod_cast hcnt_le
      have h10D : 10 * (D : ℝ) ≤ (s : ℝ) := by dsimp only [s]; push_cast; linarith
      nlinarith
    rw [Fintype.card_fin]
    linarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin t => U_n) score hscore (γ := (3 / 10 : ℝ)) (by norm_num)
  have hpi_eq : Cslib.Probability.PMF.pi (fun _ : Fin t => U_n) =
      PMF.uniformOfFintype (Fin t → Finset (Fin n)) :=
    Cslib.Probability.PMF.pi_uniformOfFintype (α := fun _ : Fin t => Finset (Fin n))
  have hprob_eq :
      ((Cslib.Probability.PMF.pi (fun _ : Fin t => U_n)).toOuterMeasure
        {f : Fin t → Finset (Fin n) | blockExcess (eBlock f) ≤ t * D}).toReal =
      (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) /
        (2 : ℝ) ^ (t * n) := by
    rw [hpi_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hcard_fn : Fintype.card (Fin t → Finset (Fin n)) = 2 ^ (t * n) := by
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, hcard_fn, Nat.cast_pow,
      Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hsum : (∑ f : Fin t → Finset (Fin n),
        if blockExcess (eBlock f) ≤ t * D then ((2 : ℝ) ^ (t * n))⁻¹ else 0) =
        (#(Finset.univ.filter fun f : Fin t → Finset (Fin n) =>
          blockExcess (eBlock f) ≤ t * D) : ℝ) / (2 : ℝ) ^ (t * n) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hbij : (Finset.univ.filter fun f : Fin t → Finset (Fin n) =>
          blockExcess (eBlock f) ≤ t * D).card =
        (Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D).card := by
      refine Finset.card_bij (fun f _ => eBlock f) ?_ ?_ ?_
      · intro f hf; exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hf).2⟩
      · intro f₁ _ f₂ _ h; exact eBlock.injective h
      · intro U hU
        exact ⟨eBlock.symm U, Finset.mem_filter.mpr ⟨mem_univ _, by
          simpa using (Finset.mem_filter.mp hU).2⟩, eBlock.apply_symm_apply U⟩
    simpa [hbij] using hsum
  rw [← hprob_eq]
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ :=
      (Cslib.Probability.PMF.pi (fun _ : Fin t => U_n)).toOuterMeasure)
      hsub)
  refine hmono.trans ?_
  have hexp' : -2 * (Fintype.card (Fin t) : ℝ) * (3 / 10 : ℝ) ^ 2 = -(9 / 50 : ℝ) * (t : ℝ) := by
    rw [Fintype.card_fin]; ring
  rwa [hexp'] at hhoeff

/-- **Direct-product agreement bound for block phase characters** (original extension of
Smolensky's method [Smolensky1987]): let `F` be a field and `ω ∈ F` with `ω ≠ 0` and `ω ≠ 1`. If
`P : Fin t → ((Fin t × Fin n) → Bool) → F` are `t` polynomials of degree at most `D` that agree
simultaneously on `G` with the `t` block multiplicative phase characters
`x ↦ ω ^ weight (fun j => x (i, j))`, and `100 * (10 * D + 1)^2 ≤ n + 1`, then
`#G / 2 ^ (t * n) ≤ exp (-(9 / 50) * t)`. -/
theorem smolensky_phaseChar_direct_product {F : Type*} [Field F] {t n D : ℕ}
    {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    {P : Fin t → ((Fin t × Fin n) → Bool) → F}
    (hP : ∀ i : Fin t, P i ∈ lowDegree F (Fin t × Fin n) D)
    (G : Finset ((Fin t × Fin n) → Bool))
    (hG : ∀ x ∈ G, ∀ i : Fin t, P i x = ω ^ BitString.weight (fun j : Fin n => x (i, j)))
    (hn : 100 * (10 * D + 1) ^ 2 ≤ n + 1) :
    (#G : ℝ) / (2 : ℝ) ^ (t * n) ≤ Real.exp (-(9 / 50 : ℝ) * (t : ℝ)) := by
  have h1 : (#G : ℝ) ≤
      (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) := by
    exact_mod_cast card_agree_phaseChar_direct_product_le hω0 hω1 hP G hG
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (card_blockExcess_le_exp hn)

end Cslib.Circuits.Boolean.Smolensky
