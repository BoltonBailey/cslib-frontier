/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.JordanHolder

import Mathlib.Tactic.TypeStar

/-!
# Zassenhaus Butterfly, Schreier–Jordan–Hölder, Schur–Zassenhaus, and Fitting Theory

characterization of `NC¹`, solvable vs. non-solvable group-program separations, and group-theoretic
structure theorems).

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of three classical pillars of finite and infinite group
structure, built directly atop Mathlib's `RelSeries`, `JordanHolderLattice` /
`CompositionSeries.jordan_holder`, `Subgroup.Characteristic`, `Subgroup.IsComplement'`,
`Subgroup.lowerCentralSeries`, and `Sylow`:

1. **H. Zassenhaus's (1934) Butterfly Lemma, O. Schreier's (1928) Subnormal Refinement, and
   C. Jordan (1869) / O. Hölder's (1889) Composition-Series Uniqueness:**
   - Normality and Dedekind intersection laws (`zassenhaus_butterfly_normal_left`,
     `zassenhaus_butterfly_normal_right`, `zassenhaus_butterfly_inf_left`,
     `zassenhaus_butterfly_inf_right`, `zassenhaus_butterfly_normal_inf`), explicit fourth
     isomorphism `zassenhausButterflyEquiv` (deriving normality internally) with evaluation
     formula `zassenhausButterflyEquiv_apply`.
   - `SubnormalChain` backed directly by Mathlib's `RelSeries (subnormalRel G)` with
     `Subgroup.subgroupOf` quotients, Schreier refinement `schreier_subnormal_refinement`, scoped
     `JordanHolderLattice (Subgroup G)` routing `jordan_holder_uniqueness` through Mathlib's
     `CompositionSeries.jordan_holder` + `JordanHolderLattice.Iso.rel` +
     `QuotientGroup.quotientInfEquivProdNormalizerQuotient`, composition existence and order-product
     factorization (`exists_composition_subnormalChain`, `subnormalChain_card_prod`,
     `SubnormalChain.length_eq_zero_iff_subsingleton`,
     `exists_composition_subnormalChain_of_isSimpleGroup`), and the prime-cyclic composition-factor
     characterizations of `Group.IsSolvable` (`isSolvable_iff_forall_composition_prime_cyclic`,
     `isSolvable_iff_exists_composition_prime_cyclic`).
2. **I. Schur (1904) and H. Zassenhaus's (1937) Two-Sided Complement Conjugacy:**
   - Unconditional (no `[Finite G]`) `N`-conjugacy of complements under
     `Nat.Coprime (Nat.card N) N.index` and `Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N)` without
     Feit–Thompson (`schur_zassenhaus_conjugate`).
3. **H. Fitting's (1938) Theorem, `O_p(G)` Sylow Cores, and Solvable Self-Centralizer:**
   - Sharp class-`(c + d)` normal nilpotent join (`fitting_sup_lowerCentralSeries_eq_bot`,
     `fitting_sup_isNilpotent`) via Mathlib's `Subgroup.lowerCentralSeries` and
     `Subgroup.top_subtype_lowerCentralSeries`.
   - Characteristic Fitting subgroup `fittingSubgrp G` (`instCharacteristicFittingSubgrp`,
     `fittingSubgrp_isNilpotent`, `le_fittingSubgrp_iff_isNilpotent`), unconditional characteristic
     Sylow `p`-core `sylowPCore p G` (`instCharacteristicSylowPCore`, `sylowPCore_isPGroup`,
     `sylowPCore_isNilpotent`, `le_sylowPCore_of_normal_isPGroup`,
     `fittingSubgrp_eq_iSup_sylowPCore`, `sylowPCore_inf_eq_bot`, `sylowPCore_commute`), Fitting's
     solvable self-centralizer theorem (`fitting_centralizer_le_of_isSolvable`), and the general
     simple non-solvable sharpness theorem (`fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable`,
     `centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable`).

## Main definitions

* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhausButterflyEquiv`: butterfly `MulEquiv`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.subnormalRel`,
  `SubnormalChain`, `SubnormalChain.factor`, `SubnormalChain.IsRefinement`,
  `SubnormalChain.IsEquivalent`, `SubnormalChain.IsComposition`: `RelSeries`-backed subnormal and
  composition chains.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp`, `sylowPCore`.

## Main results

* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_normal_left`,
  `zassenhaus_butterfly_normal_right`, `zassenhaus_butterfly_inf_left`,
  `zassenhaus_butterfly_inf_right`, `zassenhaus_butterfly_normal_inf`,
  `zassenhausButterflyEquiv_apply`, `schreier_subnormal_refinement`, `jordan_holder_uniqueness`,
  `exists_composition_subnormalChain`, `subnormalChain_card_prod`,
  `SubnormalChain.length_eq_zero_iff_subsingleton`,
  `exists_composition_subnormalChain_of_isSimpleGroup`,
  `isSolvable_iff_forall_composition_prime_cyclic`,
  `isSolvable_iff_exists_composition_prime_cyclic`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.schur_zassenhaus_conjugate`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fitting_sup_lowerCentralSeries_eq_bot`,
  `fitting_sup_isNilpotent`, `fittingSubgrp_isNilpotent`, `le_fittingSubgrp_iff_isNilpotent`,
  `sylowPCore_isPGroup`, `sylowPCore_isNilpotent`, `le_sylowPCore_of_normal_isPGroup`,
  `fittingSubgrp_eq_iSup_sylowPCore`, `sylowPCore_inf_eq_bot`, `sylowPCore_commute`,
  `fitting_centralizer_le_of_isSolvable`,
  `fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable`,
  `centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

open scoped BigOperators Pointwise

universe u

/-! ### 1. Zassenhaus (1934) butterfly lemma, Schreier (1928) refinement, & Jordan–Hölder -/

/-- **Zassenhaus Butterfly Lemma (left normality)**: if `A₀ ⊴ A` and `B₀ ⊴ B`, then
`A₀ ⊔ (A ⊓ B₀)` is normal in `A₀ ⊔ (A ⊓ B)`. -/
theorem zassenhaus_butterfly_normal_left {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    ((A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))).Normal := by
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (sup_le_sup_left (inf_le_inf_left A hB) A₀)]
  have := Subgroup.inf_subgroupOf_inf_normal_of_right A B₀ B
  exact sup_le (le_sup_left.trans Subgroup.le_normalizer)
    ((le_inf (inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf hA))
      (Subgroup.le_normalizer_of_normal_subgroupOf (inf_le_inf_left A hB))).trans
      (Subgroup.inf_normalizer_le_normalizer_sup _ _))

/-- **Zassenhaus Butterfly Lemma (right normality)**: if `A₀ ⊴ A` and `B₀ ⊴ B`, then
`B₀ ⊔ (A₀ ⊓ B)` is normal in `B₀ ⊔ (A ⊓ B)`. -/
theorem zassenhaus_butterfly_normal_right {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    ((B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))).Normal := by
  rw [inf_comm A₀ B, inf_comm A B]
  exact zassenhaus_butterfly_normal_left B₀ B A₀ A hB hA

/-- **Zassenhaus Butterfly Lemma (left Dedekind intersection)**:
`(A ⊓ B) ⊓ (A₀ ⊔ (A ⊓ B₀)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀)`. -/
theorem zassenhaus_butterfly_inf_left {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (A ⊓ B) ⊓ (A₀ ⊔ (A ⊓ B₀)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨hzAB, hzSup⟩ := Subgroup.mem_inf.mp hz
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf hA))] at hzSup
    obtain ⟨a, ha, y, hy, rfl⟩ := hzSup
    have haB : a ∈ B := by simpa [mul_assoc] using B.mul_mem hzAB.2 (B.inv_mem (hB hy.2))
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨ha, haB⟩) (Subgroup.mem_sup_right hy)
  · exact sup_le (le_inf (inf_le_inf_right B hA) (inf_le_left.trans le_sup_left))
      (le_inf (inf_le_inf_left A hB) le_sup_right)

/-- **Zassenhaus Butterfly Lemma (right Dedekind intersection)**:
`(A ⊓ B) ⊓ (B₀ ⊔ (A₀ ⊓ B)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀)`. -/
theorem zassenhaus_butterfly_inf_right {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hBN : (B₀.subgroupOf B).Normal]
    (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (A ⊓ B) ⊓ (B₀ ⊔ (A₀ ⊓ B)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀) := by
  rw [inf_comm A B, inf_comm A₀ B, sup_comm (B ⊓ A₀), inf_comm A B₀]
  exact zassenhaus_butterfly_inf_left B₀ B A₀ A hB hA

private theorem butterfly_hom_surj_and_ker {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    let φ : ↥(A ⊓ B) →* ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)) :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
    Function.Surjective φ ∧ φ.ker = ((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B) := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    rw [sup_comm, ← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _
      (inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf hA))] at hg
    obtain ⟨x, hx, a, ha, rfl⟩ := hg
    refine ⟨⟨x, hx⟩, QuotientGroup.eq.mpr ?_⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv,
      Subgroup.coe_inclusion, inv_mul_cancel_left] using Subgroup.mem_sup_left ha
  · ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_inclusion,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      ← zassenhaus_butterfly_inf_left A₀ A B₀ B hA hB, Subgroup.mem_inf, hx, true_and]

/-- **Zassenhaus Butterfly Lemma (middle normality)**:
`(A₀ ⊓ B) ⊔ (A ⊓ B₀)` is normal in `A ⊓ B`. -/
theorem zassenhaus_butterfly_normal_inf {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B)).Normal := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  rw [← (butterfly_hom_surj_and_ker A₀ A B₀ B hA hB).right]
  exact MonoidHom.normal_ker _

/-- **Zassenhaus Butterfly Isomorphism**: explicit `MulEquiv` between
`(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀))` and `(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B))`, deriving both
quotient normality instances internally. -/
noncomputable def zassenhausButterflyEquiv {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
    (↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) ≃*
      (↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) := by
  letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
  let φL : ↥(A ⊓ B) →* ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  let φR : ↥(A ⊓ B) →* ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have hφL := butterfly_hom_surj_and_ker A₀ A B₀ B hA hB
  have hker_eq : φL.ker = φR.ker := by
    rw [hφL.right]
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_inclusion,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      ← zassenhaus_butterfly_inf_right A₀ A B₀ B hA hB, Subgroup.mem_inf, hx, true_and, φR]
  have hsurjR : Function.Surjective φR := fun q => by
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    rw [sup_comm, ← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _
      (inf_le_right.trans (Subgroup.le_normalizer_of_normal_subgroupOf hB))] at hg
    obtain ⟨x, hx, b, hb, rfl⟩ := hg
    refine ⟨⟨x, hx⟩, QuotientGroup.eq.mpr ?_⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv,
      Subgroup.coe_inclusion, inv_mul_cancel_left] using Subgroup.mem_sup_left hb
  exact (QuotientGroup.quotientKerEquivOfSurjective φL hφL.left).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective φR hsurjR))

/-- Explicit evaluation formula for `zassenhausButterflyEquiv`: sends `[a * x]` to `[b * x]` for
any `a ∈ A₀`, `b ∈ B₀`, and `x ∈ A ⊓ B`. -/
theorem zassenhausButterflyEquiv_apply {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    {a b x : G} (ha : a ∈ A₀) (hb : b ∈ B₀) (hx : x ∈ A ⊓ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
    zassenhausButterflyEquiv A₀ A B₀ B hA hB
        (QuotientGroup.mk
          ⟨a * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hx)⟩) =
      QuotientGroup.mk
        ⟨b * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  have := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
  have heqL : (QuotientGroup.mk
        ⟨a * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hx)⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :=
    QuotientGroup.eq.mpr <| by
      have h := (Subgroup.normal_subgroupOf_iff hA).mp hAN _ _ (A₀.inv_mem ha) (A.inv_mem hx.1)
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev,
        inv_inv] using Subgroup.mem_sup_left h
  have heqR : (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk
        ⟨b * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ :=
    QuotientGroup.eq.mpr <| by
      have h := (Subgroup.normal_subgroupOf_iff hB).mp hBN _ _ hb (B.inv_mem hx.2)
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv,
        mul_assoc] using Subgroup.mem_sup_left h
  rw [heqL, ← heqR]
  unfold zassenhausButterflyEquiv
  simp only [MulEquiv.trans_apply]
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective
      ((QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right))
      (butterfly_hom_surj_and_ker A₀ A B₀ B hA hB).1).symm
      (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩) = QuotientGroup.mk ⟨x, hx⟩ :=
    (QuotientGroup.quotientKerEquivOfSurjective _ _).symm_apply_eq.mpr rfl
  rw [h1]
  rfl

/-- Step relation for subnormal series of subgroups: `H ≤ K` and `H.subgroupOf K` is normal
in `K`. -/
@[expose] def subnormalRel (G : Type u) [Group G] : SetRel (Subgroup G) (Subgroup G) :=
  {p | p.1 ≤ p.2 ∧ (p.1.subgroupOf p.2).Normal}

/-- A finite subnormal series `⊥ = G_0 ⊴ G_1 ⊴ ⋯ ⊴ G_n = ⊤` in a group `G`, backed directly by
Mathlib's `RelSeries`. -/
structure SubnormalChain (G : Type u) [Group G] where
  /-- Underlying Mathlib `RelSeries` for `subnormalRel G`. -/
  series : RelSeries (subnormalRel G)
  /-- The chain starts at `⊥`. -/
  head_eq_bot : series.head = ⊥
  /-- The chain ends at `⊤`. -/
  last_eq_top : series.last = ⊤

/-- Normality instance for each consecutive step of a `SubnormalChain`. -/
instance instNormalSubnormalChainStep {G : Type u} [Group G] (S : SubnormalChain G)
    (i : Fin S.series.length) :
    ((S.series i.castSucc).subgroupOf (S.series i.succ)).Normal :=
  (S.series.step i).2

/-- The `i`-th factor group `G_{i+1} ⧸ G_i.subgroupOf G_{i+1}` of a subnormal chain. -/
abbrev SubnormalChain.factor {G : Type u} [Group G] (S : SubnormalChain G)
    (i : Fin S.series.length) : Type u :=
  S.series i.succ ⧸ (S.series i.castSucc).subgroupOf (S.series i.succ)

/-- `R` refines `S` when `S.series` embeds order-preservingly into `R.series`. -/
@[expose] def SubnormalChain.IsRefinement {G : Type u} [Group G]
    (S R : SubnormalChain G) : Prop :=
  ∃ f : Fin (S.series.length + 1) → Fin (R.series.length + 1),
    StrictMono f ∧ ∀ k : Fin (S.series.length + 1), R.series (f k) = S.series k

/-- Two subnormal chains are equivalent when there is a bijection matching their factor groups up
to `MulEquiv`. -/
@[expose] def SubnormalChain.IsEquivalent {G : Type u} [Group G]
    (S T : SubnormalChain G) : Prop :=
  ∃ σ : Fin S.series.length ≃ Fin T.series.length,
    ∀ i : Fin S.series.length, Nonempty (S.factor i ≃* T.factor (σ i))

/-- A subnormal chain is a composition series when every factor group is simple. -/
@[expose] def SubnormalChain.IsComposition {G : Type u} [Group G]
    (S : SubnormalChain G) : Prop :=
  ∀ i : Fin S.series.length, IsSimpleGroup (S.factor i)

/-- **O. Schreier's (1928) Subnormal Refinement Theorem** over arbitrary groups: any two finite
subnormal chains admit equivalent refinements. -/
theorem schreier_subnormal_refinement {G : Type u} [Group G]
    (S T : SubnormalChain G) :
    ∃ S' T' : SubnormalChain G,
      S.IsRefinement S' ∧ T.IsRefinement T' ∧ S'.IsEquivalent T' := by
  have href0 : ∀ {X Y : SubnormalChain G}, X.series.length = 0 → X.IsRefinement Y :=
    fun {X Y} hX0 => ⟨fun _ => 0, fun _ _ hab => by omega, fun k =>
      (Fin.ext (by omega) : k = 0) ▸ Y.head_eq_bot.trans X.head_eq_bot.symm⟩
  by_cases hm0 : S.series.length = 0
  · exact ⟨T, T, href0 hm0, ⟨id, strictMono_id, fun _ => rfl⟩,
      ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
  by_cases hn0 : T.series.length = 0
  · exact ⟨S, S, ⟨id, strictMono_id, fun _ => rfl⟩, href0 hn0,
      ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
  have hm : 0 < S.series.length := Nat.pos_of_ne_zero hm0
  have hn : 0 < T.series.length := Nat.pos_of_ne_zero hn0
  let refineTerm (X Y : SubnormalChain G)
      (i : Fin X.series.length) (j : Fin (Y.series.length + 1)) : Subgroup G :=
    X.series i.castSucc ⊔ (X.series i.succ ⊓ Y.series j)
  let refineFun (X Y : SubnormalChain G) :
      Fin (X.series.length * Y.series.length + 1) → Subgroup G :=
    Fin.lastCases ⊤ fun k => refineTerm X Y k.divNat k.modNat.castSucc
  have hterm0 (X Y : SubnormalChain G) (i : Fin X.series.length) :
      refineTerm X Y i 0 = X.series i.castSucc := by
    have hY0 : Y.series 0 = ⊥ := Y.head_eq_bot
    simp only [refineTerm, hY0, inf_bot_eq, sup_bot_eq]
  have hpair (X Y : SubnormalChain G) (a : Fin X.series.length) (b : Fin Y.series.length) :
      refineFun X Y (finProdFinEquiv (a, b)).castSucc = refineTerm X Y a b.castSucc := by
    have heq := finProdFinEquiv.symm_apply_apply (a, b)
    exact (Fin.lastCases_castSucc (finProdFinEquiv (a, b))).trans <|
      congrArg₂ (refineTerm X Y) (congrArg Prod.fst heq)
        (congrArg Fin.castSucc (congrArg Prod.snd heq))
  have hRef_eq (X Y : SubnormalChain G) (hY : 0 < Y.series.length)
      (r : Fin (X.series.length + 1)) :
      refineFun X Y ⟨r.val * Y.series.length, Nat.lt_succ_of_le
        (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.isLt))⟩ = X.series r :=
    Fin.lastCases ((Fin.lastCases_last : refineFun X Y (Fin.last _) = ⊤).trans X.last_eq_top.symm)
      (fun r => by
        have hr : (⟨r.castSucc.val * Y.series.length, Nat.lt_succ_of_le
              (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.castSucc.isLt))⟩ :
              Fin (X.series.length * Y.series.length + 1)) =
              (finProdFinEquiv (r, ⟨0, hY⟩)).castSucc :=
          Fin.ext (show r.val * Y.series.length = 0 + Y.series.length * r.val by
            rw [zero_add, mul_comm])
        exact (congrArg (refineFun X Y) hr).trans ((hpair X Y r ⟨0, hY⟩).trans (hterm0 X Y r))) r
  have hrefineFun_succ (X Y : SubnormalChain G) (hY : 0 < Y.series.length)
      (k : Fin (X.series.length * Y.series.length)) :
      refineFun X Y k.succ = refineTerm X Y k.divNat k.modNat.succ := by
    set i := k.divNat
    set j := k.modNat
    have hdiv : j.val + Y.series.length * i.val = k.val := Nat.mod_add_div k.val Y.series.length
    by_cases hj : j.val + 1 < Y.series.length
    · have hk : k.succ = (finProdFinEquiv (i, ⟨j.val + 1, hj⟩)).castSucc :=
        Fin.ext (show k.val + 1 = j.val + 1 + Y.series.length * i.val by omega)
      rw [hk, hpair]
      rfl
    · have hYtop : Y.series j.succ = ⊤ :=
        (congrArg Y.series (Fin.ext (show j.val + 1 = Y.series.length by omega))).trans
          Y.last_eq_top
      have hterm : refineTerm X Y i j.succ = X.series i.succ := by
        simp only [refineTerm, hYtop, inf_top_eq, sup_eq_right]
        exact (X.series.step i).1
      have hk : k.succ = ⟨i.succ.val * Y.series.length, Nat.lt_succ_of_le
            (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.succ.isLt))⟩ :=
        Fin.ext (show k.val + 1 = (i.val + 1) * Y.series.length by
          rw [add_mul, one_mul, mul_comm i.val Y.series.length]
          omega)
      exact (congrArg (refineFun X Y) hk).trans ((hRef_eq X Y hY i.succ).trans hterm.symm)
  let buildRefine (X Y : SubnormalChain G) (hY : 0 < Y.series.length) : SubnormalChain G :=
    { series :=
        { length := X.series.length * Y.series.length
          toFun := refineFun X Y
          step := fun k => by
            have := (X.series.step k.divNat).2
            have := (Y.series.step k.modNat).2
            change refineFun X Y k.castSucc ≤ refineFun X Y k.succ ∧
              ((refineFun X Y k.castSucc).subgroupOf (refineFun X Y k.succ)).Normal
            rw [hrefineFun_succ X Y hY k, show refineFun X Y k.castSucc =
              refineTerm X Y k.divNat k.modNat.castSucc from Fin.lastCases_castSucc k]
            exact ⟨sup_le_sup_left (inf_le_inf_left _ (Y.series.step k.modNat).1) _,
              zassenhaus_butterfly_normal_left _ _ _ _
                (X.series.step k.divNat).1 (Y.series.step k.modNat).1⟩ }
      head_eq_bot := (congrArg (refineFun X Y) (Fin.ext (zero_mul _).symm)).trans
        ((hRef_eq X Y hY 0).trans X.head_eq_bot)
      last_eq_top := (Fin.lastCases_last : refineFun X Y (Fin.last _) = ⊤) }
  have hRef (X Y : SubnormalChain G) (hY : 0 < Y.series.length) :
      X.IsRefinement (buildRefine X Y hY) :=
    ⟨fun r => ⟨r.val * Y.series.length,
        Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.isLt))⟩,
      fun _ _ hab => Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right hab hY), hRef_eq X Y hY⟩
  let S' := buildRefine S T hn
  let T' := buildRefine T S hm
  let σ : Fin S'.series.length ≃ Fin T'.series.length :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine ⟨S', T', hRef S T hn, hRef T S hm, σ, fun k => ?_⟩
  have hσ : ((σ k).divNat, (σ k).modNat) = (k.modNat, k.divNat) :=
    finProdFinEquiv.symm_apply_apply (k.modNat, k.divNat)
  have := (S.series.step k.divNat).2
  have := (T.series.step k.modNat).2
  have := zassenhaus_butterfly_normal_left _ _ _ _
    (S.series.step k.divNat).1 (T.series.step k.modNat).1
  have := zassenhaus_butterfly_normal_right _ _ _ _
    (S.series.step k.divNat).1 (T.series.step k.modNat).1
  have hS0 : S'.series k.castSucc = refineTerm S T k.divNat k.modNat.castSucc :=
    (Fin.lastCases_castSucc k : refineFun S T k.castSucc = _)
  have hS1 : S'.series k.succ = refineTerm S T k.divNat k.modNat.succ := hrefineFun_succ S T hn k
  have hT0 : T'.series (σ k).castSucc =
      T.series k.modNat.castSucc ⊔ (S.series k.divNat.castSucc ⊓ T.series k.modNat.succ) :=
    (hpair T S k.modNat k.divNat).trans (congrArg (T.series k.modNat.castSucc ⊔ ·) (inf_comm _ _))
  have hT1 : T'.series (σ k).succ =
      T.series k.modNat.castSucc ⊔ (S.series k.divNat.succ ⊓ T.series k.modNat.succ) := by
    change refineFun T S (σ k).succ = _
    rw [hrefineFun_succ T S hm, (Prod.mk.inj hσ).1, (Prod.mk.inj hσ).2]
    exact congrArg (T.series k.modNat.castSucc ⊔ ·) (inf_comm _ _)
  have := (S'.series.step k).2
  have := (T'.series.step (σ k)).2
  exact ⟨(QuotientGroup.equivQuotientSubgroupOfOfEq hS0 hS1).trans
    ((zassenhausButterflyEquiv _ _ _ _ (S.series.step k.divNat).1 (T.series.step k.modNat).1).trans
      (QuotientGroup.equivQuotientSubgroupOfOfEq hT0.symm hT1.symm))⟩

/-! ### Scoped `JordanHolderLattice (Subgroup G)` routing Jordan–Hölder through Mathlib -/

private theorem secondIso_inf_sup {G : Type u} [Group G] (H₁ H₂ : Subgroup G)
    [hN2 : (H₂.subgroupOf (H₁ ⊔ H₂)).Normal] :
    ∃ (_ : ((H₁ ⊓ H₂).subgroupOf H₁).Normal),
      Nonempty ((H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) ≃*
        ((H₁ ⊔ H₂ : Subgroup G) ⧸ H₂.subgroupOf (H₁ ⊔ H₂))) := by
  have hLE : H₁ ≤ Subgroup.normalizer (H₂ : Set G) :=
    le_sup_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf le_sup_right)
  have := Subgroup.normal_subgroupOf_of_le_normalizer hLE
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hLE
  have hsubEq : (H₁ ⊓ H₂).subgroupOf H₁ = H₂.subgroupOf H₁ := by
    rw [inf_comm, Subgroup.inf_subgroupOf_right]
  have hNinf : ((H₁ ⊓ H₂).subgroupOf H₁).Normal := hsubEq ▸ inferInstance
  exact ⟨hNinf, ⟨(QuotientGroup.quotientMulEquivOfEq hsubEq).trans
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient H₁ H₂ hLE)⟩⟩

/-- Scoped `JordanHolderLattice (Subgroup G)` instance with `IsMaximal H K` meaning `H` is a
maximal normal subgroup of `K` (i.e., `H ≤ K`, `(H.subgroupOf K).Normal`, and
`IsSimpleGroup (K ⧸ H.subgroupOf K)`). Scoped to avoid a `[CommGroup]` diamond with Mathlib's
`IsWeakLowerModularLattice` instance. -/
scoped instance instJordanHolderLatticeSubgroup (G : Type u) [Group G] :
    JordanHolderLattice (Subgroup G) where
  IsMaximal H K :=
    H ≤ K ∧ ∃ (_ : (H.subgroupOf K).Normal), IsSimpleGroup (K ⧸ H.subgroupOf K)
  lt_of_isMaximal := fun {H K} ⟨hHK, hN, hSimp⟩ => by
    refine lt_of_le_of_ne hHK fun hEq => ?_
    subst hEq
    have hsub : Subsingleton (H ⧸ H.subgroupOf H) :=
      Subgroup.subgroupOf_self H ▸ QuotientGroup.subsingleton_quotient_top
    exact not_subsingleton (H ⧸ H.subgroupOf H) hsub
  sup_eq_of_isMaximal := fun {H₁ H₂ K} ⟨h1K, hN1, hS1⟩ ⟨h2K, hN2, hS2⟩ hne => by
    have hbot_le : ∀ {A B : Subgroup G} [(A.subgroupOf K).Normal], B ≤ K →
        (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) = ⊥ → B ≤ A :=
      fun {A B} _ hBK hbot x hxB => by
        have hq : QuotientGroup.mk' (A.subgroupOf K) ⟨x, hBK hxB⟩ ∈
            (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) := ⟨⟨x, hBK hxB⟩, hxB, rfl⟩
        rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
        exact hq
    have htop_le : ∀ {A B : Subgroup G} [(A.subgroupOf K).Normal],
        (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) = ⊤ → K ≤ A ⊔ B :=
      fun {A B} _ htop x hxK => by
        obtain ⟨⟨y, hyK⟩, hyB, hEq⟩ :=
          htop ▸ Subgroup.mem_top (QuotientGroup.mk' (A.subgroupOf K) ⟨x, hxK⟩)
        have hdiff : y⁻¹ * x ∈ A := (QuotientGroup.eq (s := A.subgroupOf K)).mp hEq
        have hx : x = y * (y⁻¹ * x) := by group
        rw [hx]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hyB) (Subgroup.mem_sup_left hdiff)
    apply le_antisymm (sup_le h1K h2K)
    have := hN2.map _ (QuotientGroup.mk'_surjective (H₁.subgroupOf K))
    rcases hS1.eq_bot_or_eq_top_of_normal
        ((H₂.subgroupOf K).map (QuotientGroup.mk' (H₁.subgroupOf K))) with hbot | htop
    · exfalso
      have h2le1 : H₂ ≤ H₁ := hbot_le h2K hbot
      have := hN1.map _ (QuotientGroup.mk'_surjective (H₂.subgroupOf K))
      rcases hS2.eq_bot_or_eq_top_of_normal
          ((H₁.subgroupOf K).map (QuotientGroup.mk' (H₂.subgroupOf K))) with hbot' | htop'
      · exact hne (le_antisymm (hbot_le h1K hbot') h2le1)
      · have h1eqK : H₁ = K := le_antisymm h1K ((htop_le htop').trans (sup_le h2le1 le_rfl))
        have hsub : Subsingleton (K ⧸ H₁.subgroupOf K) := by
          rw [h1eqK, Subgroup.subgroupOf_self]
          exact QuotientGroup.subsingleton_quotient_top
        exact not_subsingleton (K ⧸ H₁.subgroupOf K) hsub
    · exact htop_le htop
  isMaximal_inf_left_of_isMaximal_sup := fun {H₁ H₂} _ ⟨_, hN2, hS2⟩ => by
    obtain ⟨hNinf, ⟨e⟩⟩ := secondIso_inf_sup H₁ H₂
    exact ⟨inf_le_left, hNinf, e.isSimpleGroup⟩

private theorem jordanHolderIso_implies_mulEquiv {G : Type u} [Group G]
    {p q : Subgroup G × Subgroup G}
    (hp : (p.1.subgroupOf p.2).Normal) (hq : (q.1.subgroupOf q.2).Normal)
    (hiso : JordanHolderLattice.Iso p q) :
    Nonempty (p.2 ⧸ p.1.subgroupOf p.2 ≃* q.2 ⧸ q.1.subgroupOf q.2) := by
  let R : Subgroup G × Subgroup G → Subgroup G × Subgroup G → Prop := fun a b =>
    (∃ (_ : (a.1.subgroupOf a.2).Normal) (_ : (b.1.subgroupOf b.2).Normal),
      Nonempty (a.2 ⧸ a.1.subgroupOf a.2 ≃* b.2 ⧸ b.1.subgroupOf b.2)) ∨ a = b
  have hR : R p q := JordanHolderLattice.Iso.rel R (fun {_} => Or.inr rfl)
    (fun h => h.elim (fun ⟨ha, hb, ⟨e⟩⟩ => Or.inl ⟨hb, ha, ⟨e.symm⟩⟩) (fun h => Or.inr h.symm))
    (fun hab hbc => by
      rcases hab with ⟨ha, hb1, ⟨e1⟩⟩ | rfl
      · rcases hbc with ⟨hb2, hc, ⟨e2⟩⟩ | rfl
        · cases Subsingleton.elim hb1 hb2
          exact Or.inl ⟨ha, hc, ⟨e1.trans e2⟩⟩
        · exact Or.inl ⟨ha, hb1, ⟨e1⟩⟩
      · exact hbc)
    (fun {x y} hmax => by
      rcases hmax with ⟨_, hNx, _⟩
      have : (x.subgroupOf (y ⊔ x)).Normal := sup_comm y x ▸ hNx
      obtain ⟨hNyx, ⟨e1⟩⟩ := secondIso_inf_sup y x
      have hNxy : ((x ⊓ y).subgroupOf y).Normal := inf_comm x y ▸ hNyx
      exact Or.inl ⟨hNx, hNxy,
        ⟨(((QuotientGroup.equivQuotientSubgroupOfOfEq (inf_comm x y) rfl).trans e1).trans
          (QuotientGroup.equivQuotientSubgroupOfOfEq rfl (sup_comm y x))).symm⟩⟩)
    hiso
  rcases hR with ⟨hp', hq', ⟨e⟩⟩ | rfl
  · cases Subsingleton.elim hp hp'
    cases Subsingleton.elim hq hq'
    exact ⟨e⟩
  · exact ⟨MulEquiv.refl _⟩

/-- **C. Jordan (1869) and O. Hölder's (1889) Theorem** over arbitrary (finite or infinite)
groups, routed through Mathlib's `CompositionSeries.jordan_holder`: any two composition series of
`G` are equivalent. -/
theorem jordan_holder_uniqueness {G : Type u} [Group G]
    (S T : SubnormalChain G) (hS : S.IsComposition) (hT : T.IsComposition) :
    S.IsEquivalent T := by
  let s₁ : CompositionSeries (Subgroup G) :=
    ⟨S.series.length, S.series, fun i => ⟨(S.series.step i).1, (S.series.step i).2, hS i⟩⟩
  let s₂ : CompositionSeries (Subgroup G) :=
    ⟨T.series.length, T.series, fun i => ⟨(T.series.step i).1, (T.series.step i).2, hT i⟩⟩
  obtain ⟨σ, hσ⟩ := CompositionSeries.jordan_holder s₁ s₂
    (S.head_eq_bot.trans T.head_eq_bot.symm) (S.last_eq_top.trans T.last_eq_top.symm)
  exact ⟨σ, fun i =>
    jordanHolderIso_implies_mulEquiv (S.series.step i).2 (T.series.step (σ i)).2 (hσ i)⟩

/-- Product of composition/subnormal factor orders equals `Nat.card G` (without `[Finite G]`). -/
theorem subnormalChain_card_prod {G : Type u} [Group G] (S : SubnormalChain G) :
    ∏ i : Fin S.series.length, Nat.card (S.factor i) = Nat.card G := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ S.series.length) →
      ∏ i : Fin k, Nat.card (S.factor ⟨i.val, by omega⟩) =
        Nat.card (S.series ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      change 1 = Nat.card S.series.head
      rw [S.head_eq_bot, Subgroup.card_bot]
    | succ k ih =>
      intro hk
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      let i : Fin S.series.length := ⟨k, by omega⟩
      have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup
        ((S.series i.castSucc).subgroupOf (S.series i.succ))
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).toEquiv,
        mul_comm] at hcard
      exact hcard.symm
  have h := hprefix S.series.length le_rfl
  change _ = Nat.card S.series.last at h
  rw [S.last_eq_top, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  exact h

/-- A composition series has length `0` iff `G` is a subsingleton (without `[Finite G]`). -/
theorem SubnormalChain.length_eq_zero_iff_subsingleton {G : Type u} [Group G]
    {S : SubnormalChain G} (hS : S.IsComposition) :
    S.series.length = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 => ?_, fun _ => by_contra fun hne => ?_⟩
  · have hbt : (⊥ : Subgroup G) = ⊤ := by
      rw [← S.head_eq_bot, ← S.last_eq_top]
      exact congrArg S.series (Fin.ext h0.symm)
    exact Subgroup.subsingleton_iff.mp (subsingleton_iff_bot_eq_top.mp hbt)
  · have := (hS ⟨0, Nat.pos_of_ne_zero hne⟩).toNontrivial
    exact not_subsingleton (S.factor ⟨0, Nat.pos_of_ne_zero hne⟩)
      (Quotient.instSubsingletonQuotient _)

/-- Every simple group admits a length-`1` composition series whose sole factor is isomorphic to
`G` (without `[Finite G]`). -/
theorem exists_composition_subnormalChain_of_isSimpleGroup (G : Type u) [Group G]
    [hG : IsSimpleGroup G] :
    ∃ S : SubnormalChain G, S.IsComposition ∧ S.series.length = 1 ∧
      ∀ i : Fin S.series.length, Nonempty (S.factor i ≃* G) := by
  let S : SubnormalChain G :=
    ⟨(RelSeries.singleton (subnormalRel G) ⊥).snoc ⊤
      ⟨bot_le, show ((⊥ : Subgroup G).subgroupOf ⊤).Normal from Subgroup.normal_subgroupOf⟩,
      rfl, rfl⟩
  let e : (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  refine ⟨S, fun i => ?_, rfl, fun i => ?_⟩
  · fin_cases i
    exact e.isSimpleGroup
  · fin_cases i
    exact ⟨e⟩

private theorem card_lt_of_ne_top {G : Type u} [Group G] [Finite G]
    {K : Subgroup G} (hne : K ≠ ⊤) : Nat.card K < Nat.card G := by
  simpa only [Nat.card_congr Subgroup.topEquiv.toEquiv] using
    Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)

/-- Existence of a composition series in every finite group `G`. -/
theorem exists_composition_subnormalChain (G : Type u) [Group G] [Finite G] :
    ∃ S : SubnormalChain G, S.IsComposition := by
  classical
  have hex : ∀ m : ℕ, ∀ (H : Type u) [Group H] [Finite H], Nat.card H = m →
      ∃ S : SubnormalChain H, S.IsComposition := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H _ _ hcard
      by_cases hsub : Subsingleton H
      · exact ⟨⟨RelSeries.singleton (subnormalRel H) ⊥, rfl, Subsingleton.elim ⊥ ⊤⟩,
          fun i => Fin.elim0 i⟩
      · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
        have : Finite (Subgroup H) := Finite.of_injective _ SetLike.coe_injective
        obtain ⟨N, hN_max⟩ := (Set.toFinite {K : Subgroup H | K.Normal ∧ K ≠ ⊤}).exists_maximal
          ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
        have hN_norm : N.Normal := hN_max.prop.1
        have hN_ne_top : N ≠ ⊤ := hN_max.prop.2
        have hQ_simple : IsSimpleGroup (H ⧸ N) := by
          have : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_ne_top
          refine ⟨fun K hK => ?_⟩
          by_cases hM : K.comap (QuotientGroup.mk' N) = ⊤
          · exact Or.inr (Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
              (hM.trans (Subgroup.comap_top _).symm))
          · have hMN : K.comap (QuotientGroup.mk' N) = N :=
              hN_max.eq_of_ge ⟨hK.comap _, hM⟩ (QuotientGroup.le_comap_mk' N K)
            exact Or.inl (Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
              (by rw [hMN, MonoidHom.comap_bot, QuotientGroup.ker_mk']))
        obtain ⟨SN, hSN_comp⟩ := ih (Nat.card N) (hcard ▸ card_lt_of_ne_top hN_ne_top) N rfl
        let lift : RelSeries (subnormalRel H) :=
          { length := SN.series.length
            toFun := fun k => (SN.series k).map N.subtype
            step := fun i =>
              ⟨Subgroup.map_mono (SN.series.step i).1,
                Subgroup.normal_subgroupOf_of_le_normalizer
                  ((Subgroup.map_mono ((Subgroup.normal_subgroupOf_iff_le_normalizer
                    (SN.series.step i).1).mp (SN.series.step i).2)).trans
                    ((SN.series i.castSucc).le_normalizer_map N.subtype))⟩ }
        have hlast : lift.last = N := by
          change (SN.series.last).map N.subtype = N
          rw [SN.last_eq_top, Subgroup.map_top, Subgroup.range_subtype]
        have hrel : (lift.last, ⊤) ∈ subnormalRel H := ⟨le_top, hlast ▸ Subgroup.normal_subgroupOf⟩
        let S : SubnormalChain H :=
          { series := lift.snoc ⊤ hrel
            head_eq_bot := by
              rw [RelSeries.head_snoc]
              change (SN.series.head).map N.subtype = ⊥
              rw [SN.head_eq_bot, Subgroup.map_bot]
            last_eq_top := RelSeries.last_snoc _ _ _ }
        refine ⟨S, fun i => ?_⟩
        have := (S.series.step i).2
        by_cases hi : i.val < SN.series.length
        · let j : Fin SN.series.length := ⟨i.val, hi⟩
          have h0 : S.series i.castSucc = (SN.series j.castSucc).map N.subtype :=
            (congrArg S.series (Fin.ext rfl)).trans (RelSeries.snoc_castSucc lift ⊤ hrel j.castSucc)
          have h1 : S.series i.succ = (SN.series j.succ).map N.subtype :=
            (congrArg S.series (Fin.ext rfl)).trans (RelSeries.snoc_castSucc lift ⊤ hrel j.succ)
          have := (lift.step j).2
          have hmap : ((SN.series j.castSucc).subgroupOf (SN.series j.succ)).map
              (Subgroup.equivMapOfInjective _ N.subtype Subtype.coe_injective).toMonoidHom =
              ((SN.series j.castSucc).map N.subtype).subgroupOf
                ((SN.series j.succ).map N.subtype) := by
            ext ⟨x, _⟩
            rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
            exact ⟨fun ⟨⟨a, _⟩, ha, hEq⟩ => ⟨a, ha, congrArg Subtype.val hEq⟩,
              fun ⟨a, ha, hEq⟩ => ⟨⟨a, (SN.series.step j).1 ha⟩, ha, Subtype.ext hEq⟩⟩
          have := hSN_comp j
          exact ((QuotientGroup.congr _ _ (Subgroup.equivMapOfInjective _ N.subtype
            Subtype.coe_injective) hmap).trans
            (QuotientGroup.equivQuotientSubgroupOfOfEq h0.symm h1.symm)).symm.isSimpleGroup
        · have hi_eq : i.val = SN.series.length :=
            Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hi) i.isLt
          have h0 : S.series i.castSucc = N :=
            (congrArg S.series (Fin.ext hi_eq)).trans
              ((RelSeries.snoc_castSucc lift ⊤ hrel (Fin.last _)).trans hlast)
          have h1 : S.series i.succ = ⊤ :=
            (congrArg S.series (Fin.ext (congrArg (· + 1) hi_eq))).trans
              (RelSeries.last_snoc' lift ⊤ hrel)
          have hmap : N.map Subgroup.topEquiv.symm.toMonoidHom = N.subgroupOf ⊤ := by
            ext ⟨x, _⟩
            rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
            exact ⟨fun ⟨y, hy, hEq⟩ => congrArg Subtype.val hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
          exact ((QuotientGroup.congr N (N.subgroupOf ⊤) Subgroup.topEquiv.symm hmap).trans
            (QuotientGroup.equivQuotientSubgroupOfOfEq h0.symm h1.symm)).symm.isSimpleGroup
  exact hex (Nat.card G) G rfl

private theorem isCyclic_and_prime_card_of_isSimple_isSolvable {Q : Type u} [Group Q]
    [hQ : IsSimpleGroup Q] (hsolv : Group.IsSolvable Q) :
    IsCyclic Q ∧ (Nat.card Q).Prime := by
  have : IsMulCommutative Q := ⟨⟨hQ.comm_iff_isSolvable.mpr hsolv⟩⟩
  have hp : (Nat.card Q).Prime := Group.is_simple_iff_prime_card.mp hQ
  have : Fact (Nat.card Q).Prime := ⟨hp⟩
  exact ⟨isCyclic_of_prime_card rfl, hp⟩

private theorem isSolvable_of_composition_prime_cyclic {G : Type u} [Group G]
    (S : SubnormalChain G)
    (hcyc : ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime) :
    Group.IsSolvable G := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ S.series.length) →
      Group.IsSolvable (S.series ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      change Group.IsSolvable S.series.head
      rw [S.head_eq_bot]
      infer_instance
    | succ k ih =>
      intro hk
      let i : Fin S.series.length := ⟨k, by omega⟩
      have : Group.IsSolvable (S.series i.castSucc) := ih (by omega)
      have hsolvN : Group.IsSolvable ((S.series i.castSucc).subgroupOf (S.series i.succ)) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).toMonoidHom)
          (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).injective
      have : IsCyclic (S.factor i) := (hcyc i).1
      have hsolvQ : Group.IsSolvable (S.factor i) :=
        Group.isSolvable_of_comm (IsCyclic.commGroup (α := S.factor i)).mul_comm
      exact @Group.isSolvable_of_subgroup_quotient _ _
        ((S.series i.castSucc).subgroupOf (S.series i.succ)) (S.series.step i).2 hsolvN hsolvQ
  have htopS : Group.IsSolvable (⊤ : Subgroup G) := by
    have := hprefix S.series.length le_rfl
    change Group.IsSolvable S.series.last at this
    rwa [S.last_eq_top] at this
  exact Group.isSolvable_of_surjective
    (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom) Subgroup.topEquiv.surjective

/-- **Solvability via composition factors (universal form)**: a finite group `G` is solvable iff
every composition series has exclusively prime-order cyclic composition factors. -/
theorem isSolvable_iff_forall_composition_prime_cyclic (G : Type u) [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∀ S : SubnormalChain G, S.IsComposition →
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime := by
  constructor
  · intro _ S hS i
    have : IsSimpleGroup (S.factor i) := hS i
    exact isCyclic_and_prime_card_of_isSimple_isSolvable inferInstance
  · intro hall
    obtain ⟨S₀, hS₀⟩ := exists_composition_subnormalChain G
    exact isSolvable_of_composition_prime_cyclic S₀ (hall S₀ hS₀)

/-- **Solvability via composition factors (existential form)**: a finite group `G` is solvable iff
it admits a composition series with exclusively prime-order cyclic composition factors. -/
theorem isSolvable_iff_exists_composition_prime_cyclic (G : Type u) [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∃ S : SubnormalChain G, S.IsComposition ∧
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime := by
  constructor
  · intro hsolv
    obtain ⟨S₀, hS₀⟩ := exists_composition_subnormalChain G
    exact ⟨S₀, hS₀, (isSolvable_iff_forall_composition_prime_cyclic G).mp hsolv S₀ hS₀⟩
  · rintro ⟨S, _, hcyc⟩
    exact isSolvable_of_composition_prime_cyclic S hcyc

/-! ### 2. Schur (1904) — Zassenhaus (1937) two-sided complement conjugacy -/

private theorem map_conj_comm {G G' : Type u} [Group G] [Group G'] (f : G →* G')
    (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).map f =
      (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  simp only [Subgroup.map_map]
  congr 1
  ext x
  simp

private theorem map_conj_mul {G : Type u} [Group G] (H : Subgroup G) (x y : G) :
    (H.map (MulAut.conj y).toMonoidHom).map (MulAut.conj x).toMonoidHom =
      H.map (MulAut.conj (x * y)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext z
  simp [MulAut.conj_apply, mul_assoc]

private theorem isComplement'_map_conj {G : Type u} [Group G]
    {N H : Subgroup G} [hN : N.Normal] (hcomp : N.IsComplement' H) (g : G) :
    N.IsComplement' (H.map (MulAut.conj g).toMonoidHom) := by
  have hNconj : N.map (MulAut.conj g).toMonoidHom = N := Subgroup.Normal.map_conj_eq N g
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff, ← hNconj, ← Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
      disjoint_iff.mp hcomp.disjoint, Subgroup.map_bot]
  · rw [← Subgroup.normal_mul, ← hNconj, ← Subgroup.map_sup, hcomp.sup_eq_top,
      Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective, Subgroup.coe_top]

private theorem isComplement'_subgroupOf {G : Type u} [Group G] {A B K : Subgroup G}
    (hcomp : A.IsComplement' B) (hAK : A ≤ K) :
    (A.subgroupOf K).IsComplement' (B.subgroupOf K) := by
  refine ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h => ?_, fun ⟨x, hxK⟩ => ?_⟩
  · have hEq := hcomp.1 (a₁ := (⟨a₁.val, ha₁⟩, ⟨b₁.val, hb₁⟩))
      (a₂ := (⟨a₂.val, ha₂⟩, ⟨b₂.val, hb₂⟩)) (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg (Subtype.val ∘ Prod.fst) hEq)))
      (Subtype.ext (Subtype.ext (congrArg (Subtype.val ∘ Prod.snd) hEq)))
  · obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, (hmul : a * b = x)⟩ := hcomp.2 x
    have hbK : b ∈ K := eq_inv_mul_of_mul_eq hmul ▸ K.mul_mem (K.inv_mem (hAK ha)) hxK
    exact ⟨(⟨⟨a, hAK ha⟩, ha⟩, ⟨⟨b, hbK⟩, hb⟩), Subtype.ext hmul⟩

private theorem isComplement'_map_mk' {G : Type u} [Group G] {A B D : Subgroup G}
    [D.Normal] (hcomp : A.IsComplement' B) (hDA : D ≤ A) :
    (A.map (QuotientGroup.mk' D)).IsComplement' (B.map (QuotientGroup.mk' D)) := by
  let π := QuotientGroup.mk' D
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨⟨_, a₁, ha₁, rfl⟩, ⟨_, b₁, hb₁, rfl⟩⟩ ⟨⟨_, a₂, ha₂, rfl⟩, ⟨_, b₂, hb₂, rfl⟩⟩ h
    change π a₁ * π b₁ = π a₂ * π b₂ at h
    have hq : π (b₂ * b₁⁻¹) = π (a₂⁻¹ * a₁) := by
      simp only [map_mul, map_inv]
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
      exact h.symm
    have hmemA : (b₂ * b₁⁻¹)⁻¹ ∈ A := by
      have hd : (b₂ * b₁⁻¹)⁻¹ * (a₂⁻¹ * a₁) ∈ D := QuotientGroup.eq.mp hq
      have hrew : (b₂ * b₁⁻¹)⁻¹ = ((b₂ * b₁⁻¹)⁻¹ * (a₂⁻¹ * a₁)) * (a₂⁻¹ * a₁)⁻¹ := by group
      exact hrew ▸ A.mul_mem (hDA hd) (A.inv_mem (A.mul_mem (A.inv_mem ha₂) ha₁))
    have hb1 : (b₂ * b₁⁻¹)⁻¹ = 1 := Subgroup.mem_bot.mp
      ((disjoint_iff.mp hcomp.disjoint) ▸ ⟨hmemA, B.inv_mem (B.mul_mem hb₂ (B.inv_mem hb₁))⟩)
    have hbEq : b₁ = b₂ := (mul_inv_eq_one.mp (inv_eq_one.mp hb1)).symm
    subst hbEq
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, (rfl : a * b = g)⟩ := hcomp.2 g
    exact ⟨(⟨π a, a, ha, rfl⟩, ⟨π b, b, hb, rfl⟩), (map_mul π a b).symm⟩

private theorem conj_by_mem_of_conj_complement {G : Type u} [Group G]
    {N H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) {g : G}
    (hconj : H₂ = H₁.map (MulAut.conj g).toMonoidHom) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨⟨⟨a, ha⟩, ⟨h, hh⟩⟩, (rfl : a * h = g)⟩ := h₁.2 g
  refine ⟨a, ha, hconj.trans ?_⟩
  have hH1 : H₁.map (MulAut.conj h).toMonoidHom = H₁ :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hh)
  rw [← map_conj_mul, hH1]

private theorem schur_zassenhaus_abelian_conj {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [hN : N.Normal] (hab : ∀ x y : N, x * y = y * x)
    (hcop : Nat.Coprime (Nat.card N) N.index)
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hab }
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let e₁ := h₁.symm.QuotientMulEquiv
  let e₂ := h₂.symm.QuotientMulEquiv
  let t₁ : G ⧸ N →* G := H₁.subtype.comp e₁.toMonoidHom
  let t₂ : G ⧸ N →* G := H₂.subtype.comp e₂.toMonoidHom
  have hz_mem (q : G ⧸ N) : t₂ q * (t₁ q)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (t₂ q) : G ⧸ N) * (QuotientGroup.mk (t₁ q) : G ⧸ N)⁻¹ = 1
    rw [show (QuotientGroup.mk (t₂ q) : G ⧸ N) = q from e₂.symm_apply_apply q,
      show (QuotientGroup.mk (t₁ q) : G ⧸ N) = q from e₁.symm_apply_apply q, mul_inv_cancel]
  let z (q : G ⧸ N) : N := ⟨t₂ q * (t₁ q)⁻¹, hz_mem q⟩
  let φ (p : G ⧸ N) : N →* N := (MulAut.conjNormal (t₁ p)).toMonoidHom
  have hcocycle (p q : G ⧸ N) : z (p * q) = z p * φ p (z q) := Subtype.ext <| by
    change t₂ (p * q) * (t₁ (p * q))⁻¹ = (t₂ p * (t₁ p)⁻¹) * (t₁ p * (t₂ q * (t₁ q)⁻¹) * (t₁ p)⁻¹)
    rw [map_mul t₂, map_mul t₁]
    group
  let w : N := ∏ q : G ⧸ N, z q
  have hw_eq (p : G ⧸ N) : z p ^ N.index * φ p w = w := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const,
      map_prod, ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl fun q _ => (hcocycle p q).symm).trans
      (Fintype.prod_equiv (Equiv.mulLeft p) _ _ fun _ => rfl)
  let a : N := (powCoprime hcop).symm w
  have ha_pow : a ^ N.index = w := (powCoprime hcop).apply_symm_apply w
  have hz_coboundary (p : G ⧸ N) : z p = a * (φ p a)⁻¹ := (powCoprime hcop).injective <| by
    change z p ^ N.index = (a * (φ p a)⁻¹) ^ N.index
    rw [eq_mul_inv_of_mul_eq (hw_eq p), ← ha_pow, map_pow, mul_pow, inv_pow]
  have ht_eq : t₂ = (MulAut.conj a.val).toMonoidHom.comp t₁ := MonoidHom.ext fun p => by
    have h : t₂ p * (t₁ p)⁻¹ = a.val * (t₁ p * a.val * (t₁ p)⁻¹)⁻¹ :=
      congrArg Subtype.val (hz_coboundary p)
    have h2 : a.val * (t₁ p * a.val * (t₁ p)⁻¹)⁻¹ = (a.val * t₁ p * a.val⁻¹) * (t₁ p)⁻¹ := by group
    exact mul_right_cancel (h.trans h2)
  have hr₁ : t₁.range = H₁ := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₁.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  have hr₂ : t₂.range = H₂ := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₂.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  exact ⟨a.val, a.property, by rw [← hr₂, ht_eq, MonoidHom.range_comp, hr₁]⟩

private theorem schur_zassenhaus_conjugate_finite {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  have hcard_quot_lt : ∀ {H : Type u} [Group H] [Finite H] (A : Subgroup H) [A.Normal],
      A ≠ ⊥ → Nat.card (H ⧸ A) < Nat.card H := fun A _ hne =>
    A.card_eq_card_quotient_mul_card_subgroup ▸
      lt_mul_of_one_lt_right Nat.card_pos (A.one_lt_card_iff_ne_bot.mpr hne)
  have hsolv_map : ∀ {A B : Type u} [Group A] [Group B] {S : Subgroup A} [Group.IsSolvable S]
      (f : A →* B), Group.IsSolvable (S.map f) := fun {A B} _ _ S _ f =>
    Group.isSolvable_of_surjective
      (f := (f.comp S.subtype).codRestrict (S.map f) fun ⟨a, ha⟩ => ⟨a, ha, rfl⟩)
      fun ⟨_, a, ha, hEq⟩ => ⟨⟨a, ha⟩, Subtype.ext hEq⟩
  have hsolv_comp : ∀ {A : Type u} [Group A] {N H : Subgroup A} [N.Normal],
      N.IsComplement' H → (Group.IsSolvable (A ⧸ N) ↔ Group.IsSolvable H) := fun h =>
    ⟨fun _ => Group.isSolvable_of_surjective (f := h.symm.QuotientMulEquiv.toMonoidHom)
        h.symm.QuotientMulEquiv.surjective,
     fun _ => Group.isSolvable_of_surjective (f := h.symm.QuotientMulEquiv.symm.toMonoidHom)
        h.symm.QuotientMulEquiv.symm.surjective⟩
  have hsolv_sub : ∀ {A : Type u} [Group A] {S B K : Subgroup A} [Group.IsSolvable B],
      S ≤ B → Group.IsSolvable (S.subgroupOf K) := fun {A} _ {S B K} _ hSB =>
    Group.isSolvable_of_isSolvable_injective
      (f := (K.subtype.comp (S.subgroupOf K).subtype).codRestrict B fun ⟨_, hx⟩ => hSB hx)
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → A) h))
  have hcard_sub : ∀ {A : Type u} [Group A] (S K : Subgroup A),
      Nat.card (S.subgroupOf K) ∣ Nat.card S := fun S K =>
    Subgroup.card_comap_dvd_of_injective S K.subtype Subtype.coe_injective
  have hcop_dvd : ∀ {A B : Type u} [Group A] [Group B] {N H : Subgroup A} {N' H' : Subgroup B},
      Nat.Coprime (Nat.card N) N.index → N.IsComplement' H → N'.IsComplement' H' →
      Nat.card N' ∣ Nat.card N → Nat.card H' ∣ Nat.card H →
      Nat.Coprime (Nat.card N') N'.index := fun hc h h' hdN hdH =>
    (hc.coprime_dvd_left hdN).coprime_dvd_right
      (by rwa [h'.symm.index_eq_card, h.symm.index_eq_card])
  have hlift_conj : ∀ {A : Type u} [Group A] {K H₁ H₂ : Subgroup A} {g : A} {k : K},
      H₁.map (MulAut.conj g).toMonoidHom ≤ K → H₂ ≤ K →
      H₂.subgroupOf K =
        ((H₁.map (MulAut.conj g).toMonoidHom).subgroupOf K).map (MulAut.conj k).toMonoidHom →
      H₂ = H₁.map (MulAut.conj (k.val * g)).toMonoidHom := fun {A} _ {K H₁ H₂ g k} h1K h2K hk => by
    have h := congrArg (Subgroup.map K.subtype) hk
    rwa [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr h2K, map_conj_comm,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr h1K, map_conj_mul] at h
  suffices hmain : ∀ m : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = m →
      ∀ (N : Subgroup G) [N.Normal], Nat.Coprime (Nat.card N) N.index →
      (Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N)) →
      ∀ {H₁ H₂ : Subgroup G}, N.IsComplement' H₁ → N.IsComplement' H₂ →
      ∃ g : G, H₂ = H₁.map (MulAut.conj g).toMonoidHom from
    conj_by_mem_of_conj_complement h₁ (hmain (Nat.card G) G rfl N hcop hsolv h₁ h₂).choose_spec
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ _ hcardG N hN hcop hsolv H₁ H₂ h₁ h₂
    rcases hsolv with hsolvN | hsolvQ
    · by_cases hNbot : N = ⊥
      · subst hNbot
        rw [Subgroup.isComplement'_bot_left.mp h₁, Subgroup.isComplement'_bot_left.mp h₂]
        exact ⟨1, (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm⟩
      · let N' : Subgroup G := ⁅N, N⁆
        have hN'_le : N' ≤ N := Subgroup.commutator_le_self N
        have hN'_norm : N'.Normal := Subgroup.commutator_normal N N
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
        have hN'_lt : N' < N := by
          change ⁅N, N⁆ < N
          conv_rhs => rw [← N.range_subtype, MonoidHom.range_eq_map]
          rw [← Subgroup.map_subtype_commutator, Subgroup.map_subtype_lt_map_subtype]
          exact Group.IsSolvable.commutator_lt_top_of_nontrivial N
        by_cases hN'_bot : N' = ⊥
        · obtain ⟨a, _, ha⟩ := schur_zassenhaus_abelian_conj N
            (Subgroup.commutator_self_eq_bot_iff.mp hN'_bot).is_comm.comm hcop h₁ h₂
          exact ⟨a, ha⟩
        · let π := QuotientGroup.mk' N'
          let Nbar := N.map π
          have h1bar := isComplement'_map_mk' h₁ hN'_le
          have h2bar := isComplement'_map_mk' h₂ hN'_le
          obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ N')) (hcardG ▸ hcard_quot_lt N' hN'_bot)
            (G ⧸ N') rfl Nbar (hcop_dvd hcop h₁ h1bar (Subgroup.card_map_dvd N π)
              (Subgroup.card_map_dvd H₁ π)) (Or.inl (hsolv_map π)) h1bar h2bar
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N' gbar
          let H₁' := H₁.map (MulAut.conj g).toMonoidHom
          have h1' : N.IsComplement' H₁' := isComplement'_map_conj h₁ g
          have hbar_eq : H₂.map π = H₁'.map π := hgbar.trans (map_conj_comm π H₁ g).symm
          let K : Subgroup G := N' ⊔ H₂
          have hH1'_le_K : H₁' ≤ K :=
            (Subgroup.map_le_iff_le_comap.mp hbar_eq.symm.le).trans_eq
              (QuotientGroup.comap_map_mk' N' H₂)
          have hN_inf_K : N ⊓ K = N' := SetLike.coe_injective <| by
            rw [Subgroup.coe_inf, Set.inter_comm, Subgroup.normal_mul,
              ← Subgroup.mul_inf_assoc N' H₂ N hN'_le, inf_comm, disjoint_iff.mp h₂.disjoint,
              Subgroup.coe_bot, Set.singleton_one, mul_one]
          have hNK_eq : N.subgroupOf K = N'.subgroupOf K :=
            (Subgroup.inf_subgroupOf_right N K).symm.trans (congrArg (·.subgroupOf K) hN_inf_K)
          have hK_ne_top : K ≠ ⊤ := fun hKtop => hN'_lt.ne (by rw [← hN_inf_K, hKtop, inf_top_eq])
          have h1'K : (N'.subgroupOf K).IsComplement' (H₁'.subgroupOf K) :=
            hNK_eq ▸ (isComplement'_subgroupOf h1'.symm hH1'_le_K).symm
          have h2K : (N'.subgroupOf K).IsComplement' (H₂.subgroupOf K) :=
            hNK_eq ▸ (isComplement'_subgroupOf h₂.symm le_sup_right).symm
          have hcopK := hcop_dvd hcop h₂ h2K
            ((hcard_sub N' K).trans (Subgroup.card_dvd_of_le hN'_le)) (hcard_sub H₂ K)
          obtain ⟨k, hk⟩ := ih (Nat.card K) (hcardG ▸ card_lt_of_ne_top hK_ne_top) K rfl
            (N'.subgroupOf K) hcopK (Or.inl (hsolv_sub hN'_le)) h1'K h2K
          exact ⟨k.val * g, hlift_conj hH1'_le_K le_sup_right hk⟩
    · by_cases hsubQ : Subsingleton (G ⧸ N)
      · have hNtop : N = ⊤ := QuotientGroup.subgroup_eq_top_of_subsingleton N hsubQ
        subst hNtop
        rw [Subgroup.isComplement'_top_left.mp h₁, Subgroup.isComplement'_top_left.mp h₂]
        exact ⟨1, (Subgroup.map_bot _).symm⟩
      · have : Nontrivial (G ⧸ N) := not_subsingleton_iff_nontrivial.mp hsubQ
        by_cases hsimpQ : IsSimpleGroup (G ⧸ N)
        · let p := N.index
          have hp : p.Prime := (show p = Nat.card (G ⧸ N) from Subgroup.index_eq_card N) ▸
            (isCyclic_and_prime_card_of_isSimple_isSolvable hsolvQ).2
          have : Fact p.Prime := ⟨hp⟩
          let mkSyl : ∀ {H : Subgroup G}, N.IsComplement' H → Sylow p G := fun hH =>
            (IsPGroup.of_card (hH.symm.index_eq_card.symm.trans (pow_one p).symm)).toSylow
              fun hdvd => hp.not_dvd_one
                (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hH.index_eq_card ▸ hdvd) dvd_rfl)
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (mkSyl h₁) (mkSyl h₂)
          exact ⟨g, (congrArg Sylow.toSubgroup hg).symm⟩
        · obtain ⟨R, hR_norm, hR_ne_bot, hR_ne_top⟩ :
              ∃ R : Subgroup (G ⧸ N), R.Normal ∧ R ≠ ⊥ ∧ R ≠ ⊤ := by
            by_contra! hnone
            exact hsimpQ ⟨fun R hR => or_iff_not_imp_left.mpr (hnone R hR)⟩
          let πN := QuotientGroup.mk' N
          let K : Subgroup G := R.comap πN
          have hNK : N ≤ K := QuotientGroup.le_comap_mk' N R
          have hK_ne_top : K ≠ ⊤ := fun h =>
            hR_ne_top (Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
              (h.trans (Subgroup.comap_top _).symm))
          have hL1K := isComplement'_subgroupOf h₁ hNK
          have hL2K := isComplement'_subgroupOf h₂ hNK
          have hcop_NK := hcop_dvd hcop h₁ hL1K (hcard_sub N K) (hcard_sub H₁ K)
          have : Group.IsSolvable H₁ := (hsolv_comp h₁).mp hsolvQ
          have : Group.IsSolvable (H₁.subgroupOf K) := hsolv_sub le_rfl
          obtain ⟨x, hx⟩ := ih (Nat.card K) (hcardG ▸ card_lt_of_ne_top hK_ne_top) K rfl
            (N.subgroupOf K) hcop_NK (Or.inr ((hsolv_comp hL1K).mpr inferInstance)) hL1K hL2K
          let H₁' := H₁.map (MulAut.conj x.val).toMonoidHom
          have h1' : N.IsComplement' H₁' := isComplement'_map_conj h₁ x.val
          let L : Subgroup G := H₂ ⊓ K
          have hL_eq : H₁' ⊓ K = L := by
            have hlift := congrArg (Subgroup.map K.subtype) hx
            rw [Subgroup.subgroupOf_map_subtype, map_conj_comm, Subgroup.subgroupOf_map_subtype,
              Subgroup.map_inf _ _ _ (MulAut.conj (K.subtype x)).injective,
              show K.map (MulAut.conj (K.subtype x)).toMonoidHom = K from
                Subgroup.Normal.map_conj_eq K (K.subtype x)] at hlift
            exact hlift.symm
          have hL_ne_bot : L ≠ ⊥ := fun hLbot => hR_ne_bot <| by
            have hH2K : H₂.subgroupOf K = ⊥ :=
              Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr hLbot)
            have hKN : K ≤ N := fun g hg =>
              show (⟨g, hg⟩ : K) ∈ N.subgroupOf K from
                (Subgroup.isComplement'_bot_right.mp (hH2K ▸ hL2K)).symm ▸ Subgroup.mem_top _
            rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) R,
              Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
            exact hKN
          let M : Subgroup G := Subgroup.normalizer (L : Set G)
          have hH_le_M : ∀ {H : Subgroup G}, H ⊓ K = L → H ≤ M := fun hHK =>
            show _ ≤ Subgroup.normalizer (L : Set G) from hHK ▸
              (le_inf Subgroup.le_normalizer
                ((Subgroup.normalizer_eq_top (H := K)).symm ▸ le_top)).trans
                Subgroup.inf_normalizer_le_normalizer_inf
          have hH2_le_M : H₂ ≤ M := hH_le_M rfl
          have hH1'_le_M : H₁' ≤ M := hH_le_M hL_eq
          let L_M : Subgroup M := L.subgroupOf M
          have hLM_norm : L_M.Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
          let πL := QuotientGroup.mk' L_M
          have hLM_ne : L_M ≠ ⊥ := fun hbot => hL_ne_bot <|
            (inf_eq_left.mpr (Subgroup.le_normalizer : L ≤ M)).symm.trans
              (disjoint_iff.mp (Subgroup.subgroupOf_eq_bot.mp hbot))
          let Nbar : Subgroup (M ⧸ L_M) := (N.subgroupOf M).map πL
          have hL_le1 : L_M ≤ H₁'.subgroupOf M := Subgroup.comap_mono (hL_eq ▸ inf_le_left)
          have hL_le2 : L_M ≤ H₂.subgroupOf M := Subgroup.comap_mono inf_le_left
          have h1'' :=
            (isComplement'_map_mk' (D := L_M)
              (isComplement'_subgroupOf h1'.symm hH1'_le_M) hL_le1).symm
          have h2'' :=
            (isComplement'_map_mk' (D := L_M)
              (isComplement'_subgroupOf h₂.symm hH2_le_M) hL_le2).symm
          have hcop_Mbar := hcop_dvd hcop h₂ h2''
            ((Subgroup.card_map_dvd _ πL).trans (hcard_sub N M))
            ((Subgroup.card_map_dvd _ πL).trans (hcard_sub H₂ M))
          have : Group.IsSolvable H₂ := (hsolv_comp h₂).mp hsolvQ
          have : Group.IsSolvable (H₂.subgroupOf M) := hsolv_sub le_rfl
          have : Group.IsSolvable ((H₂.subgroupOf M).map πL) := hsolv_map πL
          obtain ⟨ybar, hybar⟩ := ih (Nat.card (M ⧸ L_M))
            (hcardG ▸ lt_of_lt_of_le (hcard_quot_lt L_M hLM_ne)
              (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M)))
            (M ⧸ L_M) rfl Nbar hcop_Mbar (Or.inr ((hsolv_comp h2'').mpr inferInstance)) h1'' h2''
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective L_M ybar
          rw [← map_conj_comm πL] at hybar
          have hM_eq := congrArg (Subgroup.comap πL) hybar
          rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk', sup_eq_right.mpr hL_le2,
            sup_eq_right.mpr ((show L_M.map (MulAut.conj y).toMonoidHom = L_M from
              Subgroup.Normal.map_conj_eq L_M y) ▸ Subgroup.map_mono hL_le1)] at hM_eq
          exact ⟨y.val * x.val, hlift_conj hH1'_le_M hH2_le_M hM_eq⟩

/-- **Schur–Zassenhaus Two-Sided Conjugacy Theorem** (unconditional in finiteness): if `N ⊴ G`
satisfies `Nat.Coprime (Nat.card N) N.index` and either `N` or `G ⧸ N` is solvable, then any two
complements of `N` are conjugate by an element of `N`. -/
theorem schur_zassenhaus_conjugate {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  by_cases hN0 : Nat.card N = 0
  · rw [hN0, Nat.coprime_zero_left, Subgroup.index_eq_one] at hcop
    subst hcop
    rw [Subgroup.isComplement'_top_left.mp h₁, Subgroup.isComplement'_top_left.mp h₂]
    exact ⟨1, Subgroup.one_mem _, (Subgroup.map_bot _).symm⟩
  by_cases hidx0 : N.index = 0
  · rw [hidx0, Nat.coprime_zero_right, Nat.card_eq_one_iff_unique] at hcop
    have := hcop.1
    rw [N.eq_bot_of_subsingleton] at h₁ h₂ ⊢
    rw [Subgroup.isComplement'_bot_left.mp h₁, Subgroup.isComplement'_bot_left.mp h₂]
    exact ⟨1, Subgroup.one_mem _,
      (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm⟩
  have : Finite G := Nat.finite_of_card_ne_zero (N.card_mul_index ▸ mul_ne_zero hN0 hidx0)
  exact schur_zassenhaus_conjugate_finite N hcop hsolv h₁ h₂

/-! ### 3. Fitting's (1938) theorem, `fittingSubgrp G`, `O_p(G)` cores, & self-centralizer -/

private theorem commutator_le_of_iSup_left {G : Type u} [Group G] {ι : Type*}
    {A : ι → Subgroup G} {B C : Subgroup G} [C.Normal]
    (h : ∀ i, ⁅A i, B⁆ ≤ C) : ⁅⨆ i, A i, B⁆ ≤ C := by
  simp_rw [← QuotientGroup.ker_mk' C, ← Subgroup.map_eq_bot_iff,
    Subgroup.map_commutator, Subgroup.commutator_eq_bot_iff_le_centralizer] at h ⊢
  rw [Subgroup.map_iSup]
  exact iSup_le h

/-- **H. Fitting's (1938) Theorem (sharp class bound)** over arbitrary groups: if normal subgroups
`H, K ⊴ G` have nilpotency classes at most `c` and `d`, then `H ⊔ K` has nilpotency class at most
`c + d`. -/
theorem fitting_sup_lowerCentralSeries_eq_bot {G : Type u} [Group G]
    (H K : Subgroup G) [hH : H.Normal] [hK : K.Normal] {c d : ℕ}
    (hc : Subgroup.lowerCentralSeries (⊤ : Subgroup H) c = ⊥)
    (hd : Subgroup.lowerCentralSeries (⊤ : Subgroup K) d = ⊥) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(H ⊔ K)) (c + d) = ⊥ := by
  let Γ (A : Subgroup G) : ℕ → Subgroup G
    | 0 => ⊤
    | n + 1 => A.lowerCentralSeries n
  have hΓ_norm : ∀ (A : Subgroup G) [A.Normal] (n : ℕ), (Γ A n).Normal
    | _, _, 0 => Subgroup.normal_top
    | _, _, _ + 1 => inferInstance
  have hΓ_comm_le : ∀ (A : Subgroup G) [A.Normal] (n : ℕ), ⁅Γ A n, A⁆ ≤ Γ A (n + 1)
    | A, _, 0 => Subgroup.commutator_le_right ⊤ A
    | _, _, _ + 1 => le_rfl
  have hΓ_anti (A : Subgroup G) : Antitone (Γ A) :=
    antitone_nat_of_succ_le fun
      | 0 => le_top
      | n + 1 => A.lowerCentralSeries_antitone (Nat.le_succ n)
  let M (n : ℕ) : Subgroup G :=
    ⨆ p : {q : ℕ × ℕ // q.fst + q.snd = n + 1}, Γ H p.val.fst ⊓ Γ K p.val.snd
  have hM_norm (n : ℕ) : (M n).Normal :=
    @Subgroup.iSup_normal _ _ _ _ fun p =>
      have := hΓ_norm H p.val.fst
      have := hΓ_norm K p.val.snd
      Subgroup.normal_inf_normal _ _
  have hbound : ∀ n : ℕ, (H ⊔ K).lowerCentralSeries n ≤ M n := by
    intro n
    induction n with
    | zero =>
      exact sup_le (le_iSup_of_le ⟨(1, 0), rfl⟩ (by simp [Γ]))
        (le_iSup_of_le ⟨(0, 1), rfl⟩ (by simp [Γ]))
    | succ n ih =>
      have := hM_norm n
      have := hM_norm (n + 1)
      refine (Subgroup.commutator_mono ih le_rfl).trans ?_
      rw [Subgroup.commutator_sup_left]
      refine sup_le (commutator_le_of_iSup_left fun p => ?_)
        (commutator_le_of_iSup_left fun p => ?_)
      · have := hΓ_norm K p.val.snd
        exact le_iSup_of_le ⟨(p.val.fst + 1, p.val.snd), by omega⟩ <|
          le_inf ((Subgroup.commutator_mono inf_le_left le_rfl).trans (hΓ_comm_le H p.val.fst))
            ((Subgroup.commutator_mono inf_le_right le_rfl).trans (Subgroup.commutator_le_left _ _))
      · have := hΓ_norm H p.val.fst
        exact le_iSup_of_le ⟨(p.val.fst, p.val.snd + 1), by omega⟩ <|
          le_inf ((Subgroup.commutator_mono inf_le_left le_rfl).trans
              (Subgroup.commutator_le_left _ _))
            ((Subgroup.commutator_mono inf_le_right le_rfl).trans (hΓ_comm_le K p.val.snd))
  have hMcd : M (c + d) ≤ ⊥ := iSup_le fun p => by
    by_cases hci : c + 1 ≤ p.val.fst
    · refine (inf_le_left.trans (hΓ_anti H hci)).trans (le_of_eq ?_)
      change H.lowerCentralSeries c = ⊥
      rw [← Subgroup.top_subtype_lowerCentralSeries, hc, Subgroup.map_bot]
    · have hdi : d + 1 ≤ p.val.snd := by
        have := p.property
        omega
      refine (inf_le_right.trans (hΓ_anti K hdi)).trans (le_of_eq ?_)
      change K.lowerCentralSeries d = ⊥
      rw [← Subgroup.top_subtype_lowerCentralSeries, hd, Subgroup.map_bot]
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.top_subtype_lowerCentralSeries, Subgroup.map_bot]
  exact le_bot_iff.mp ((hbound (c + d)).trans hMcd)

/-- **H. Fitting's (1938) Theorem**: the join `H ⊔ K` of two normal nilpotent subgroups is
nilpotent. -/
theorem fitting_sup_isNilpotent {G : Type u} [Group G]
    (H K : Subgroup G) [H.Normal] [K.Normal]
    (hHnilp : Group.IsNilpotent H) (hKnilp : Group.IsNilpotent K) :
    Group.IsNilpotent ↥(H ⊔ K) := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hHnilp
  obtain ⟨d, hd⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hKnilp
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨c + d, fitting_sup_lowerCentralSeries_eq_bot H K hc hd⟩

/-- The **Fitting subgroup** `F(G)`: join of all normal nilpotent subgroups of `G`. -/
@[expose] def fittingSubgrp (G : Type u) [Group G] : Subgroup G :=
  ⨆ H : {K : Subgroup G // K.Normal ∧ Group.IsNilpotent K}, H.val

/-- `fittingSubgrp G` is characteristic (and hence normal via `Subgroup.normal_of_characteristic`)
in every group `G`. -/
instance instCharacteristicFittingSubgrp (G : Type u) [Group G] :
    (fittingSubgrp G).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  have hle : ∀ ψ : MulAut G, (fittingSubgrp G).map ψ.toMonoidHom ≤ fittingSubgrp G := fun ψ => by
    rw [fittingSubgrp, Subgroup.map_iSup]
    refine iSup_le fun H => ?_
    have hnorm : (H.val.map ψ.toMonoidHom).Normal :=
      H.property.left.map ψ.toMonoidHom ψ.surjective
    have hnilp : Group.IsNilpotent (H.val.map ψ.toMonoidHom) := by
      have := H.property.right
      exact Group.nilpotent_of_mulEquiv
        (Subgroup.equivMapOfInjective H.val ψ.toMonoidHom ψ.injective)
    exact le_iSup (fun K : {L : Subgroup G // L.Normal ∧ Group.IsNilpotent L} => K.val)
      ⟨H.val.map ψ.toMonoidHom, hnorm, hnilp⟩
  exact le_antisymm (hle φ) fun x hx => ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/-- In every finite group `G`, `fittingSubgrp G` is nilpotent. -/
theorem fittingSubgrp_isNilpotent (G : Type u) [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgrp G) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let S := (Set.toFinite {K : Subgroup G | K.Normal ∧ Group.IsNilpotent K}).toFinset
  have hSeq : S.sup id = fittingSubgrp G := le_antisymm
    (Finset.sup_le fun K hK => le_iSup
      (fun L : {M : Subgroup G // M.Normal ∧ Group.IsNilpotent M} => L.val)
      ⟨K, (Set.Finite.mem_toFinset _).mp hK⟩)
    (iSup_le fun H => Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr H.property))
  rw [← hSeq]
  exact (Finset.sup_induction (p := fun K : Subgroup G => K.Normal ∧ Group.IsNilpotent K)
    ⟨Subgroup.normal_bot, Group.isNilpotent_of_subsingleton⟩
    (fun A hA B hB =>
      have := hA.1
      have := hB.1
      ⟨Subgroup.sup_normal A B, fitting_sup_isNilpotent A B hA.2 hB.2⟩)
    (fun K hK => (Set.Finite.mem_toFinset _).mp hK)).2

/-- In every finite group `G`, a normal subgroup is nilpotent iff it is contained in
`fittingSubgrp G`. -/
theorem le_fittingSubgrp_iff_isNilpotent {G : Type u} [Group G] [Finite G]
    {H : Subgroup G} (hH : H.Normal) :
    Group.IsNilpotent H ↔ H ≤ fittingSubgrp G := by
  have : Group.IsNilpotent (fittingSubgrp G) := fittingSubgrp_isNilpotent G
  refine ⟨fun hHnilp =>
      le_iSup (fun L : {M : Subgroup G // M.Normal ∧ Group.IsNilpotent M} => L.val) ⟨H, hH, hHnilp⟩,
    fun hle => Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)⟩

/-- The Sylow `p`-core `O_p(G)`: intersection of all Sylow `p`-subgroups of `G`. -/
@[expose] def sylowPCore (p : ℕ) (G : Type u) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, P.toSubgroup

/-- `sylowPCore p G` is characteristic (and hence normal via `Subgroup.normal_of_characteristic`)
unconditionally in `p` and `G`. -/
instance instCharacteristicSylowPCore (p : ℕ) (G : Type u) [Group G] :
    (sylowPCore p G).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  have hle : ∀ ψ : MulAut G, (sylowPCore p G).map ψ.toMonoidHom ≤ sylowPCore p G := fun ψ => by
    rintro _ ⟨y, hy, rfl⟩
    refine Subgroup.mem_iInf.mpr fun P => ?_
    have hyP := Subgroup.mem_iInf.mp hy (ψ.symm • P)
    rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hyP
    obtain ⟨z, hzP, hzEq⟩ := hyP
    have hzEq' : ψ.symm z = y := hzEq
    exact (by rw [← hzEq', ψ.apply_symm_apply] : ψ y = z).symm ▸ hzP
  exact le_antisymm (hle φ) fun x hx => ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/-- `sylowPCore p G` is a `p`-group unconditionally in `p` and `G`. -/
theorem sylowPCore_isPGroup (p : ℕ) (G : Type u) [Group G] :
    IsPGroup p (sylowPCore p G) :=
  let ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  P.isPGroup.to_le (iInf_le _ P)

/-- For prime `p` and finite `G`, `sylowPCore p G` is nilpotent. -/
theorem sylowPCore_isNilpotent (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    Group.IsNilpotent (sylowPCore p G) :=
  (sylowPCore_isPGroup p G).isNilpotent

/-- In a finite group `G`, `sylowPCore p G` is the unique largest normal `p`-subgroup of `G`. -/
theorem le_sylowPCore_of_normal_isPGroup {p : ℕ} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {K : Subgroup G} (hK : K.Normal) (hKpg : IsPGroup p K) :
    K ≤ sylowPCore p G := by
  refine le_iInf fun P => ?_
  obtain ⟨Q, hKQ⟩ := hKpg.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q P
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def, ← Subgroup.Normal.map_conj_eq K g]
  exact Subgroup.map_mono hKQ

/-- In every finite group `G`, the Fitting subgroup decomposes as the join of its Sylow `p`-cores:
`fittingSubgrp G = ⨆ p, sylowPCore p G`. -/
theorem fittingSubgrp_eq_iSup_sylowPCore (G : Type u) [Group G] [Finite G] :
    fittingSubgrp G = ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G := by
  let U : Subgroup G := ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G
  refine le_antisymm ?_ (iSup_le fun p =>
    have : Fact p.val.Prime := ⟨p.property⟩
    (le_fittingSubgrp_iff_isNilpotent inferInstance).mp (sylowPCore_isNilpotent p.val G))
  let F := fittingSubgrp G
  have : Group.IsNilpotent F := fittingSubgrp_isNilpotent G
  let U_F : Subgroup F := U.subgroupOf F
  by_contra hnot
  have hUF_ne_top : U_F ≠ ⊤ := fun htop =>
    hnot fun x hxF => show (⟨x, hxF⟩ : F) ∈ U_F from htop.symm ▸ Subgroup.mem_top _
  have : Nontrivial (F ⧸ U_F) := QuotientGroup.nontrivial_iff.mpr hUF_ne_top
  let p := (Nat.card (F ⧸ U_F)).minFac
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card (α := F ⧸ U_F)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow p F))
  have : Q.toSubgroup.Characteristic := Sylow.characteristic_of_normal Q inferInstance
  have hQ_le_UF : Q.toSubgroup ≤ U_F := fun a haQ =>
    (le_iSup (fun q : {r : ℕ // r.Prime} => sylowPCore q.val G) ⟨p, hp⟩)
      (le_sylowPCore_of_normal_isPGroup inferInstance (Q.isPGroup.map F.subtype) ⟨a, haQ, rfl⟩)
  exact Q.not_dvd_index ((Nat.minFac_dvd _).trans
    (Subgroup.index_eq_card U_F ▸ Subgroup.index_dvd_of_le hQ_le_UF))

/-- Distinct prime Sylow cores intersect trivially: `O_p(G) ⊓ O_q(G) = ⊥`. -/
theorem sylowPCore_inf_eq_bot {G : Type u} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sylowPCore p G ⊓ sylowPCore q G = ⊥ :=
  disjoint_iff.mp ((sylowPCore_isPGroup p G).disjoint_of_coprime (sylowPCore_isPGroup q G)
    ((Nat.coprime_primes hp hq).mpr hpq))

/-- Distinct prime Sylow cores commute elementwise. -/
theorem sylowPCore_commute {G : Type u} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x y : G} (hx : x ∈ sylowPCore p G) (hy : y ∈ sylowPCore q G) :
    x * y = y * x := by
  have hbot : ⁅sylowPCore p G, sylowPCore q G⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_of_disjoint (disjoint_iff.mpr (sylowPCore_inf_eq_bot hp hq hpq))
  exact (Subgroup.mem_centralizer_iff.mp
    ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot) hx) y hy).symm

/-- **Fitting's Self-Centralizer Theorem**: in every finite solvable group `G`,
`C_G(F(G)) ≤ F(G)`. -/
theorem fitting_centralizer_le_of_isSolvable (G : Type u) [Group G] [Finite G]
    [hsolv : Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G := by
  classical
  let F := fittingSubgrp G
  let C := Subgroup.centralizer (F : Set G)
  by_contra hnot
  let D (k : ℕ) : Subgroup G := (Subgroup.derivedSeries C k).map C.subtype
  have hD_zero : D 0 = C := by
    change (⊤ : Subgroup C).map C.subtype = C
    rw [Subgroup.map_top, Subgroup.range_subtype]
  have hex_le : ∃ k : ℕ, D k ≤ F := by
    obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable C)
    exact ⟨n, by simp only [D, hn, Subgroup.map_bot, bot_le]⟩
  let m := Nat.find hex_le
  have hm_le : D m ≤ F := Nat.find_spec hex_le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hnot (by rwa [h0, hD_zero] at hm_le)
  let A := D (m - 1)
  have hA_nilp : Group.IsNilpotent A :=
    Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := 2) <| by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero, Subgroup.commutator_eq_bot_iff_le_centralizer]
    have hcomm : ⁅A, A⁆ ≤ F := by
      rw [← Subgroup.map_commutator]
      exact (congrArg D (Nat.sub_add_cancel hm_pos)).trans_le hm_le
    exact hcomm.trans ((Subgroup.le_centralizer_iff.mp le_rfl).trans
      (Subgroup.centralizer_le (Subgroup.map_subtype_le _)))
  exact Nat.find_min hex_le (Nat.sub_lt hm_pos one_pos)
    ((le_fittingSubgrp_iff_isNilpotent inferInstance).mp hA_nilp)

/-- **Sharpness of solvability in Fitting's theorem**: every non-solvable simple group `G`
(finite or infinite) has trivial Fitting subgroup `fittingSubgrp G = ⊥`. -/
theorem fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable (G : Type u) [Group G]
    [hG : IsSimpleGroup G] (hnsolv : ¬ Group.IsSolvable G) :
    fittingSubgrp G = ⊥ :=
  le_bot_iff.mp <| iSup_le fun H => by
    have := H.property.left
    rcases hG.eq_bot_or_eq_top_of_normal H.val with hbot | htop
    · exact le_of_eq hbot
    · have : Group.IsNilpotent G := Group.isNilpotent_top.mp (htop ▸ H.property.right)
      exact absurd (inferInstance : Group.IsSolvable G) hnsolv

/-- In every non-solvable simple group `G`, the Fitting self-centralizer inclusion fails:
`¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G)`. -/
theorem centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable (G : Type u) [Group G]
    [hG : IsSimpleGroup G] (hnsolv : ¬ Group.IsSolvable G) :
    ¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G) := by
  rw [fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable G hnsolv,
    Subgroup.centralizer_eq_top_iff_subset.mpr (by simp)]
  exact fun h => bot_ne_top (le_antisymm bot_le h)

end Cslib.GroupTheory.JordanHolderAndSchurZassenhaus
