/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
import CslibFrontier.Foundations.BooleanAnalysis.Linearity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Free `k`-Junta Testing, Chockler–Gutfreund Adaptive LBs, and Dictatorship Testing

1. **FKRSS / Blais dimension-free `k`-junta tester (`blockInfluence`, `juntaTest`)**
   [FischerKindlerRonSafraSamorodnitsky2004] [Blais2009]:
   Fourier identity, monotonicity, subadditivity, random `r`-partition lemma, and
   `O(k ^ 6 / ε ^ 3)` non-adaptive one-sided tester independent of `Fintype.card ι`.
2. **Chockler–Gutfreund adaptive `k`-junta lower bounds (`chocklerGutfreund_adaptive_lower`)**
   [ChocklerGutfreund2004] [Yao1977]:
   exact `k + 1` one-sided and unconditional `k + 1 ≤ 7 * μ.depth` two-sided adaptive lower bounds
   via coordinate-splitting interpolation, fourth-moment influence concentration, and Hamming-1
   edge-direction double counting.
3. **Self-corrected `O(1 / ε)` dictatorship tester (`IsBoolDictator`, `dictatorTest`,
   `dictatorTest_char_and_sound`)** [BellareGoldreichSudan1998] [ParnasRonSamorodnitsky2002]
   [BlumLubyRubinfeld1993]:
   exact algebraic characterization plus `8 * ⌈64 / ε⌉₊`-query one-sided tester for all `|ι| ≥ 0`,
   reducing to BLR linearity testing.

## Main definitions

* `Cslib.BitString.IsJunta`: `k`-junta predicate on `(ι → Bool) → Bool`.
* `Cslib.BitString.blockInfluence`: block influence `Inf_T(f)`.
* `Cslib.BitString.juntaTest`: dimension-free non-adaptive `k`-junta `PCP.LocalTest`.
* `Cslib.BitString.IsBoolDictator`: dictatorship predicate on `(ι → Bool) → Bool`.
* `Cslib.BitString.dictatorTest`: 8-query self-corrected dictatorship `PCP.LocalTest`.

## Main results

* `Cslib.BitString.blockInfluence_fourier_and_subadditive`: Fourier identity, monotonicity, and
  subadditivity of `blockInfluence`.
* `Cslib.BitString.exists_dependsOn_relDist_le_blockInfluence_compl`: relative distance from `f`
  to a `J`-junta is at most `blockInfluence Jᶜ f`.
* `Cslib.BitString.card_partitions_many_influential_blocks`: random `r`-partition lemma yielding
  at least `k + 1` influential blocks with probability at least `3 / 4`.
* `Cslib.BitString.juntaTest_complete_and_sound`: dimension-free completeness and soundness of
  `juntaTest`.
* `Cslib.BitString.chocklerGutfreund_adaptive_lower`: one-sided `k + 1 ≤ μ.depth` and two-sided
  `k + 1 ≤ 7 * μ.depth` adaptive lower bounds for `k`-junta testing.
* `Cslib.BitString.dictatorTest_char_and_sound`: algebraic characterization, completeness, and
  `O(1 / ε)` soundness of `dictatorTest`.

## References

* [M. Bellare, O. Goldreich, M. Sudan, *Free Bits, PCPs, and Nonapproximability—Towards Tight
  Results*][BellareGoldreichSudan1998]
* [E. Blais, *Testing Juntas Nearly Optimally*][Blais2009]
* [M. Blum, M. Luby, R. Rubinfeld, *Self-testing/correcting with applications to numerical
  problems*][BlumLubyRubinfeld1993]
* [H. Chockler, D. Gutfreund, *A Lower Bound for Testing Juntas*][ChocklerGutfreund2004]
* [E. Fischer, G. Kindler, D. Ron, S. Safra, A. Samorodnitsky,
  *Testing Juntas*][FischerKindlerRonSafraSamorodnitsky2004]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [M. Parnas, D. Ron, A. Samorodnitsky, *Testing Basic Boolean
  Formulae*][ParnasRonSamorodnitsky2002]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

open Cslib.ForMathlib.Fintype (card_filter_forall_mem_eq)

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section JuntaAndBlockInfluence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f : (ι → Bool) → Bool` is a **`k`-junta** when it depends on at most `k` coordinates. -/
@[expose] def IsJunta (k : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ J : Finset ι, #J ≤ k ∧ DependsOn f (J : Set ι)

/-- **Block influence** `Inf_T(f)` [FischerKindlerRonSafraSamorodnitsky2004]. -/
@[expose] noncomputable def blockInfluence (T : Finset ι) (f : (ι → Bool) → Bool) : ℝ :=
  𝔼 x, 𝔼 y, if f x = f (T.piecewise y x) then 0 else 1

private theorem not_subset_compl_iff_inter_nonempty (S T : Finset ι) :
    ¬S ⊆ Tᶜ ↔ (S ∩ T).Nonempty := by
  rw [Finset.subset_compl_iff_disjoint_right, Finset.disjoint_iff_inter_eq_empty]
  exact Finset.ne_empty_iff_nonempty

private theorem blockInfluence_eq_fourier (f : (ι → Bool) → Bool) (T : Finset ι) :
    blockInfluence T f =
      (∑ S : Finset ι with (S ∩ T).Nonempty,
        fourierCoeff (fun x => signVal (f x)) S ^ 2) / 2 := by
  unfold blockInfluence
  have hswap :
      (𝔼 x, 𝔼 y, if f x = f (T.piecewise y x) then (0 : ℝ) else 1) =
        𝔼 x, 𝔼 y, if f x = f ((Tᶜ).piecewise x y) then (0 : ℝ) else 1 := by
    simp only [Finset.piecewise_compl]
  rw [hswap, expect_expect_piecewise_ne]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_univ, true_and, not_subset_compl_iff_inter_nonempty]

private theorem blockInfluence_le_one (T : Finset ι) (f : (ι → Bool) → Bool) :
    blockInfluence T f ≤ 1 := by
  calc blockInfluence T f
      ≤ 𝔼 _x : ι → Bool, 𝔼 _y : ι → Bool, (1 : ℝ) :=
        expect_le_expect fun _ _ => expect_le_expect fun _ _ => by split_ifs <;> norm_num
    _ = 1 := by simp

/-- Exact Fourier identity, monotonicity, and subadditivity of `blockInfluence`
[FischerKindlerRonSafraSamorodnitsky2004]. -/
theorem blockInfluence_fourier_and_subadditive (f : (ι → Bool) → Bool) (T₁ T₂ : Finset ι) :
    blockInfluence T₁ f =
      (∑ S : Finset ι with (S ∩ T₁).Nonempty, fourierCoeff (fun x => signVal (f x)) S ^ 2) / 2 ∧
    (T₁ ⊆ T₂ → blockInfluence T₁ f ≤ blockInfluence T₂ f) ∧
    blockInfluence (T₁ ∪ T₂) f ≤ blockInfluence T₁ f + blockInfluence T₂ f := by
  refine ⟨blockInfluence_eq_fourier f T₁, ?_, ?_⟩
  · intro h12
    rw [blockInfluence_eq_fourier, blockInfluence_eq_fourier]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact hS.mono (inter_subset_inter_left h12)
  · rw [blockInfluence_eq_fourier, blockInfluence_eq_fourier, blockInfluence_eq_fourier,
      ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hunion :
        (univ.filter fun S : Finset ι => (S ∩ (T₁ ∪ T₂)).Nonempty) =
          (univ.filter fun S : Finset ι => (S ∩ T₁).Nonempty) ∪
            (univ.filter fun S : Finset ι => (S ∩ T₂).Nonempty) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union, inter_union_distrib_left,
        Finset.union_nonempty]
    rw [hunion]
    have hui := sum_union_inter (s₁ := univ.filter fun S : Finset ι => (S ∩ T₁).Nonempty)
      (s₂ := univ.filter fun S : Finset ι => (S ∩ T₂).Nonempty)
      (f := fun S => fourierCoeff (fun x => signVal (f x)) S ^ 2)
    have hnn : 0 ≤ ∑ S ∈ (univ.filter fun S : Finset ι => (S ∩ T₁).Nonempty) ∩
        (univ.filter fun S : Finset ι => (S ∩ T₂).Nonempty),
        fourierCoeff (fun x => signVal (f x)) S ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- **Junta-distance-to-tail-influence bound**: `relDist(f, J-junta) ≤ blockInfluence Jᶜ f`
[FischerKindlerRonSafraSamorodnitsky2004] [ODonnell2014]. -/
theorem exists_dependsOn_relDist_le_blockInfluence_compl (f : (ι → Bool) → Bool) (J : Finset ι) :
    ∃ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) ∧
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤ blockInfluence Jᶜ f := by
  obtain ⟨g, hg, hfg⟩ :=
    exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J
  refine ⟨g, hg, ?_⟩
  have hbi : blockInfluence Jᶜ f =
      (∑ S : Finset ι with ¬S ⊆ J, fourierCoeff (fun x => signVal (f x)) S ^ 2) / 2 := by
    rw [blockInfluence_eq_fourier]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_univ, true_and, ← not_subset_compl_iff_inter_nonempty, compl_compl]
  linarith

/-! ### Random `r`-partition lemma (FKRSS 2004 / Blais 2009) -/

private theorem expect_eval_eq_const {r : ℕ} (hr : 0 < r) (i : ι) (b : Fin r) :
    (𝔼 π : ι → Fin r, if π i = b then (1 : ℝ) else 0) = 1 / (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [← Fintype.expect_expect_update (fun π : ι → Fin r => if π i = b then (1 : ℝ) else 0) i]
  simp only [update_self, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

private theorem expect_eval_eq_eval {r : ℕ} (hr : 0 < r) {i j : ι} (hij : i ≠ j) :
    (𝔼 π : ι → Fin r, if π i = π j then (1 : ℝ) else 0) = 1 / (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Fintype.expect_apply_pair (fun a b : Fin r => if a = b then (1 : ℝ) else 0) hij]
  have hinner (a : Fin r) : (𝔼 b : Fin r, if a = b then (1 : ℝ) else 0) = 1 / (r : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [hinner, Fintype.expect_const]

private theorem expect_centered_indicator_mul {r : ℕ} (hr : 0 < r) {i j : ι} (hij : i ≠ j)
    (b : Fin r) :
    (𝔼 π : ι → Fin r,
      ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) *
        ((if π j = b then (1 : ℝ) else 0) - 1 / (r : ℝ))) = 0 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Fintype.expect_apply_pair
    (fun a c : Fin r =>
      ((if a = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) *
        ((if c = b then (1 : ℝ) else 0) - 1 / (r : ℝ))) hij]
  refine expect_eq_zero fun a _ => ?_
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sub_self, mul_zero]

private theorem expect_centered_indicator_sq {r : ℕ} (hr : 0 < r) (i : ι) (b : Fin r) :
    (𝔼 π : ι → Fin r, ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) ^ 2) ≤ 1 / (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hexp (π : ι → Fin r) :
      ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) ^ 2 =
        (1 - 2 / (r : ℝ)) * (if π i = b then (1 : ℝ) else 0) + (1 / (r : ℝ)) ^ 2 := by
    split_ifs <;> ring
  simp only [hexp, expect_add_distrib, ← mul_expect, expect_eval_eq_const hr i b]
  rw [Fintype.expect_const]
  have hring :
      (1 - 2 / (r : ℝ)) * (1 / (r : ℝ)) + (1 / (r : ℝ)) ^ 2 =
        1 / (r : ℝ) - (1 / (r : ℝ)) ^ 2 := by ring
  rw [hring]
  linarith [sq_nonneg (1 / (r : ℝ))]

private theorem few_blocks_le_pair_collisions {k r : ℕ} {f : (ι → Bool) → Bool} {θ : ℝ}
    {H₀ : Finset ι} (hH₀_card : #H₀ = k + 1) (hH₀_inf : ∀ i ∈ H₀, θ ≤ blockInfluence {i} f)
    (π : ι → Fin r) :
    (if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} then (0 : ℝ) else 1) ≤
      ∑ i ∈ H₀, ∑ j ∈ H₀.erase i, if π i = π j then (1 : ℝ) else 0 := by
  by_cases hgood : k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
  · simp only [hgood, ↓reduceIte]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · simp only [hgood, ↓reduceIte]
    have hnotinj : ∃ i ∈ H₀, ∃ j ∈ H₀.erase i, π i = π j := by
      by_contra hall
      push Not at hall
      have hinj : (H₀ : Set ι).InjOn π := fun i hi j hj hij => by
        by_contra hne
        exact hall i hi j (mem_erase.2 ⟨Ne.symm hne, hj⟩) hij
      have hsub : H₀.image π ⊆
          univ.filter fun b : Fin r => θ ≤ blockInfluence (univ.filter (π · = b)) f := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        refine mem_filter.2 ⟨mem_univ _, (hH₀_inf i hi).trans
          ((blockInfluence_fourier_and_subadditive f {i} _).2.1 ?_)⟩
        intro x hx
        simp only [mem_singleton.1 hx, mem_filter, mem_univ, true_and]
      have hcard : k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} := by
        calc k + 1 = #H₀ := hH₀_card.symm
          _ = #(H₀.image π) := (card_image_of_injOn hinj).symm
          _ ≤ _ := card_le_card hsub
      exact hgood hcard
    obtain ⟨i, hi, j, hj, hij⟩ := hnotinj
    have h1 : (1 : ℝ) ≤ ∑ j' ∈ H₀.erase i, if π i = π j' then (1 : ℝ) else 0 :=
      (by simp [hij] : (1 : ℝ) = if π i = π j then 1 else 0).trans_le
        (single_le_sum (f := fun j' => if π i = π j' then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hj)
    exact h1.trans (single_le_sum
      (f := fun i' => ∑ j' ∈ H₀.erase i', if π i' = π j' then (1 : ℝ) else 0)
      (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hi)

private theorem expect_few_blocks_of_many_heavy {k r : ℕ} {f : (ι → Bool) → Bool} {θ : ℝ}
    {H₀ : Finset ι} (hH₀_card : #H₀ = k + 1) (hH₀_inf : ∀ i ∈ H₀, θ ≤ blockInfluence {i} f)
    (hr_ge_64 : 64 * ((k + 1 : ℝ) ^ 2) ≤ (r : ℝ)) :
    (𝔼 π : ι → Fin r,
      if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} then (0 : ℝ) else 1) ≤
      1 / 4 := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by nlinarith
  have hr_pos : 0 < r := by exact_mod_cast hr_pos_R
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  calc _ ≤ 𝔼 π : ι → Fin r,
          ∑ i ∈ H₀, ∑ j ∈ H₀.erase i, if π i = π j then (1 : ℝ) else 0 :=
        expect_le_expect fun π _ => few_blocks_le_pair_collisions hH₀_card hH₀_inf π
    _ = ∑ i ∈ H₀, ∑ j ∈ H₀.erase i, 𝔼 π : ι → Fin r, if π i = π j then (1 : ℝ) else 0 := by
        simp only [expect_sum_comm]
    _ = ∑ i ∈ H₀, ∑ _j ∈ H₀.erase i, (1 / (r : ℝ)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
          expect_eval_eq_eval hr_pos (Ne.symm (mem_erase.1 hj).1)
    _ = (#H₀ : ℝ) * ((#H₀ : ℝ) - 1) / (r : ℝ) := by
        have hcard_er (i : ι) (hi : i ∈ H₀) : (#(H₀.erase i) : ℝ) = (#H₀ : ℝ) - 1 := by
          rw [card_erase_of_mem hi, Nat.cast_sub (by omega)]
          simp
        simp only [sum_const, nsmul_eq_mul]
        rw [sum_congr rfl fun i hi => by rw [hcard_er i hi]]
        simp only [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((k + 1 : ℝ) ^ 2) / (r : ℝ) := by
        rw [hH₀_card, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_right (by nlinarith) hr_pos_R.le
    _ ≤ 1 / 4 := (div_le_iff₀ hr_pos_R).2 (by nlinarith)

open scoped Classical in
/-- Fourier subsets meeting `Hᶜ` whose chosen representative in `S ∩ Hᶜ` is `i`. -/
private noncomputable def tailCoordSets (H : Finset ι) (i : ι) : Finset (Finset ι) :=
  (univ.filter fun S : Finset ι => (S ∩ Hᶜ).Nonempty).filter
    fun S => ∃ h : (S ∩ Hᶜ).Nonempty, h.choose = i

open scoped Classical in
/-- Weight assigned to coordinate `i` by partitioning the tail Fourier weight outside `H`. -/
private noncomputable def tailCoordWeight (f : (ι → Bool) → Bool) (H : Finset ι) (i : ι) : ℝ :=
  ∑ S ∈ tailCoordSets H i, fourierCoeff (fun x => signVal (f x)) S ^ 2

open scoped Classical in
private theorem pairwiseDisjoint_tailCoordSets (H : Finset ι) (U : Finset ι) :
    (U : Set ι).PairwiseDisjoint (tailCoordSets H) := by
  intro i₁ _ i₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro S h1 h2
  obtain ⟨_, _, rfl⟩ := mem_filter.1 h1
  obtain ⟨_, _, h2'⟩ := mem_filter.1 h2
  exact hne h2'

open scoped Classical in
private theorem sum_tailCoordWeight (f : (ι → Bool) → Bool) (H : Finset ι) :
    ∑ i ∈ Hᶜ, tailCoordWeight f H i =
      ∑ S : Finset ι with (S ∩ Hᶜ).Nonempty, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  dsimp only [tailCoordWeight]
  rw [← sum_biUnion (pairwiseDisjoint_tailCoordSets H Hᶜ)]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_biUnion, tailCoordSets, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, _, hne, _⟩; exact hne
  · intro hne
    exact ⟨hne.choose, (mem_inter.1 hne.choose_spec).2, hne, hne, rfl⟩

open scoped Classical in
private theorem tailCoordWeight_le_two_mul_blockInfluence_singleton (f : (ι → Bool) → Bool)
    (H : Finset ι) (i : ι) :
    tailCoordWeight f H i ≤ 2 * blockInfluence {i} f := by
  rw [blockInfluence_eq_fourier, mul_div_cancel₀ _ (by norm_num)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro S hS
  obtain ⟨_, hne, hch⟩ := mem_filter.1 hS
  refine mem_filter.2 ⟨mem_univ _, i, mem_inter.2 ⟨?_, mem_singleton_self i⟩⟩
  rw [← hch]
  exact (mem_inter.1 hne.choose_spec).1

open scoped Classical in
private theorem sum_filter_tailCoordWeight_le_two_mul_blockInfluence {r : ℕ}
    (f : (ι → Bool) → Bool) (H : Finset ι) (b : Fin r) (π : ι → Fin r) :
    (∑ i ∈ Hᶜ, if π i = b then tailCoordWeight f H i else 0) ≤
      2 * blockInfluence (univ.filter (π · = b)) f := by
  rw [blockInfluence_eq_fourier, mul_div_cancel₀ _ (by norm_num), ← sum_filter]
  dsimp only [tailCoordWeight]
  rw [← sum_biUnion (pairwiseDisjoint_tailCoordSets H _)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro S hS
  obtain ⟨i, hi, hSF⟩ := mem_biUnion.1 hS
  obtain ⟨_, hpi⟩ := mem_filter.1 hi
  obtain ⟨_, hne, hch⟩ := mem_filter.1 hSF
  refine mem_filter.2 ⟨mem_univ _, i, mem_inter.2 ⟨?_, mem_filter.2 ⟨mem_univ _, hpi⟩⟩⟩
  rw [← hch]
  exact (mem_inter.1 hne.choose_spec).1

private theorem variance_blockWeight_le {r : ℕ} (hr_pos : 0 < r) (U : Finset ι) (w : ι → ℝ)
    {θ W : ℝ} (hw_nn : ∀ i ∈ U, 0 ≤ w i) (hw_le : ∀ i ∈ U, w i ≤ 2 * θ)
    (hw_sum : ∑ i ∈ U, w i = W) (b : Fin r) :
    (𝔼 π : ι → Fin r, ((∑ i ∈ U, if π i = b then w i else 0) - W / (r : ℝ)) ^ 2) ≤
      2 * θ * W / (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  have hdiff (π : ι → Fin r) :
      (∑ i ∈ U, if π i = b then w i else 0) - W / (r : ℝ) =
        ∑ i ∈ U, w i * ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) := by
    rw [← hw_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hsq (π : ι → Fin r) :
      ((∑ i ∈ U, if π i = b then w i else 0) - W / (r : ℝ)) ^ 2 =
        ∑ i ∈ U, ∑ j ∈ U, (w i * w j) *
          (((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) *
            ((if π j = b then (1 : ℝ) else 0) - 1 / (r : ℝ))) := by
    rw [hdiff π, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [hsq, expect_sum_comm, ← mul_expect]
  calc ∑ i ∈ U, ∑ j ∈ U, (w i * w j) *
        𝔼 π : ι → Fin r,
          ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) *
            ((if π j = b then (1 : ℝ) else 0) - 1 / (r : ℝ))
      = ∑ i ∈ U, (w i * w i) *
          𝔼 π : ι → Fin r, ((if π i = b then (1 : ℝ) else 0) - 1 / (r : ℝ)) ^ 2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_eq_single i]
        · simp only [sq]
        · intro j _ hji
          rw [expect_centered_indicator_mul hr_pos (Ne.symm hji) b, mul_zero]
        · intro hni; exact (hni hi).elim
    _ ≤ ∑ i ∈ U, (w i * w i) * (1 / (r : ℝ)) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (expect_centered_indicator_sq hr_pos i b)
          (mul_nonneg (hw_nn i hi) (hw_nn i hi))
    _ ≤ ∑ i ∈ U, (2 * θ * w i) * (1 / (r : ℝ)) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hw_le i hi) (hw_nn i hi)) (by positivity)
    _ = 2 * θ * W / (r : ℝ) := by rw [← sum_mul, ← mul_sum, hw_sum]; ring

private theorem chebyshev_blockWeight_lt {k r : ℕ} (hr_pos : 0 < r) (U : Finset ι) (w : ι → ℝ)
    {ε W : ℝ} (hε0 : 0 < ε) (hW_ge : 2 * ε ≤ W) (hw_nn : ∀ i ∈ U, 0 ≤ w i)
    (hw_le : ∀ i ∈ U, w i ≤ 2 * (ε / (32 * (k + 1 : ℝ) * (r : ℝ)))) (hw_sum : ∑ i ∈ U, w i = W)
    (b : Fin r) :
    (𝔼 π : ι → Fin r,
      if (∑ i ∈ U, if π i = b then w i else 0) < 2 * (ε / (32 * (k + 1 : ℝ) * (r : ℝ)))
        then (1 : ℝ) else 0) ≤ 1 / (8 * (k + 1 : ℝ)) := by
  set θ : ℝ := ε / (32 * (k + 1 : ℝ) * (r : ℝ))
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
  have hW_pos : 0 < W := by linarith
  have hvar := variance_blockWeight_le hr_pos U w hw_nn hw_le hw_sum b
  have h2θ_le : 2 * θ ≤ W / (2 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * θ * (2 * (r : ℝ)) = ε / (8 * (k + 1 : ℝ)) := by
      dsimp only [θ]; field_simp; ring
    have h2 : ε / (8 * (k + 1 : ℝ)) ≤ ε := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have hgap : (W / (2 * (r : ℝ))) ^ 2 *
      (𝔼 π : ι → Fin r, if (∑ i ∈ U, if π i = b then w i else 0) < 2 * θ then (1 : ℝ) else 0) ≤
      𝔼 π : ι → Fin r, ((∑ i ∈ U, if π i = b then w i else 0) - W / (r : ℝ)) ^ 2 := by
    rw [mul_expect]
    refine expect_le_expect fun π _ => ?_
    split_ifs with hlt
    · rw [mul_one]
      have hhalf : W / (r : ℝ) = W / (2 * (r : ℝ)) + W / (2 * (r : ℝ)) := by ring
      have hnn : 0 ≤ W / (2 * (r : ℝ)) := by positivity
      nlinarith
    · rw [mul_zero]; exact sq_nonneg _
  have hbound : (𝔼 π : ι → Fin r,
      if (∑ i ∈ U, if π i = b then w i else 0) < 2 * θ then (1 : ℝ) else 0) ≤
      (2 * θ * W / (r : ℝ)) / (W / (2 * (r : ℝ))) ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (hgap.trans hvar)
  have hsimp : (2 * θ * W / (r : ℝ)) / (W / (2 * (r : ℝ))) ^ 2 = 8 * θ * (r : ℝ) / W := by
    field_simp; ring
  rw [hsimp] at hbound
  refine hbound.trans ?_
  have h8θr : 8 * θ * (r : ℝ) = ε / (4 * (k + 1 : ℝ)) := by dsimp only [θ]; field_simp; ring
  rw [h8θr, div_le_div_iff₀ hW_pos (by positivity)]
  have hmul : ε / (4 * (k + 1 : ℝ)) * (8 * (k + 1 : ℝ)) = 2 * ε := by field_simp; ring
  rw [hmul, one_mul]
  exact hW_ge

private theorem few_blocks_le_sum_light_blocks {k r : ℕ} {f : (ι → Bool) → Bool} {θ : ℝ}
    (hk1_le_r : k + 1 ≤ r) (X : Fin r → (ι → Fin r) → ℝ)
    (hX_le : ∀ b π, X b π ≤ 2 * blockInfluence (univ.filter (π · = b)) f) (π : ι → Fin r) :
    (if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} then (0 : ℝ) else 1) ≤
      ∑ j : Fin (k + 1), if X ⟨j.val, lt_of_lt_of_le j.isLt hk1_le_r⟩ π < 2 * θ
        then (1 : ℝ) else 0 := by
  let idx (j : Fin (k + 1)) : Fin r := ⟨j.val, lt_of_lt_of_le j.isLt hk1_le_r⟩
  by_cases hgood : k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
  · simp only [hgood, ↓reduceIte]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · simp only [hgood, ↓reduceIte]
    have hex : ∃ j : Fin (k + 1), X (idx j) π < 2 * θ := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset (Fin (k + 1))).image idx ⊆
          univ.filter fun b : Fin r => θ ≤ blockInfluence (univ.filter (π · = b)) f := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := mem_image.1 hb
        exact mem_filter.2 ⟨mem_univ _, by linarith [hall j, hX_le (idx j) π]⟩
      have hinj : Function.Injective idx := fun _ _ h =>
        Fin.ext (by simpa [idx] using congrArg Fin.val h)
      have hcard : k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} := by
        calc k + 1 = #(univ : Finset (Fin (k + 1))) := by simp
          _ = #((univ : Finset (Fin (k + 1))).image idx) := (card_image_of_injective _ hinj).symm
          _ ≤ _ := card_le_card hsub
      exact hgood hcard
    obtain ⟨j, hj⟩ := hex
    exact (by simp [hj] : (1 : ℝ) = if X (idx j) π < 2 * θ then 1 else 0).trans_le
      (single_le_sum (f := fun j' => if X (idx j') π < 2 * θ then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ j))

open scoped Classical in
private theorem expect_few_blocks_of_few_heavy {k r : ℕ} {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hr_ge_64 : 64 * ((k + 1 : ℝ) ^ 2) ≤ (r : ℝ))
    (hfar : ∀ g : (ι → Bool) → Bool, IsJunta k g →
      ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι)
    (hH_le : #{i : ι | ε / (32 * (k + 1 : ℝ) * (r : ℝ)) ≤ blockInfluence {i} f} ≤ k) :
    (𝔼 π : ι → Fin r,
      if k + 1 ≤ #{b : Fin r |
        ε / (32 * (k + 1 : ℝ) * (r : ℝ)) ≤ blockInfluence (univ.filter (π · = b)) f}
        then (0 : ℝ) else 1) ≤ 1 / 4 := by
  set θ : ℝ := ε / (32 * (k + 1 : ℝ) * (r : ℝ))
  set H : Finset ι := univ.filter fun i => θ ≤ blockInfluence {i} f
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by nlinarith
  have hr_pos : 0 < r := Nat.cast_pos.1 hr_pos_R
  have hk1_le_r : k + 1 ≤ r := by cast_nlinarith
  obtain ⟨g, hg_dep, hg_dist⟩ := exists_dependsOn_relDist_le_blockInfluence_compl f H
  set W : ℝ := ∑ S : Finset ι with (S ∩ Hᶜ).Nonempty, fourierCoeff (fun x => signVal (f x)) S ^ 2
  have hW_ge : 2 * ε ≤ W := by
    have h1 : ε ≤ blockInfluence Hᶜ f := (hfar g ⟨H, hH_le, hg_dep⟩).trans hg_dist
    rw [blockInfluence_eq_fourier] at h1
    linarith
  have hw_nn (i : ι) (_ : i ∈ Hᶜ) : 0 ≤ tailCoordWeight f H i := sum_nonneg fun _ _ => sq_nonneg _
  have hw_le (i : ι) (hi : i ∈ Hᶜ) : tailCoordWeight f H i ≤ 2 * θ := by
    have hbi : blockInfluence {i} f < θ :=
      lt_of_not_ge (by simpa [H, mem_compl, mem_filter] using hi)
    linarith [tailCoordWeight_le_two_mul_blockInfluence_singleton f H i]
  let X (b : Fin r) (π : ι → Fin r) : ℝ := ∑ i ∈ Hᶜ, if π i = b then tailCoordWeight f H i else 0
  let idx (j : Fin (k + 1)) : Fin r := ⟨j.val, lt_of_lt_of_le j.isLt hk1_le_r⟩
  calc _ ≤ 𝔼 π : ι → Fin r, ∑ j : Fin (k + 1), if X (idx j) π < 2 * θ then (1 : ℝ) else 0 :=
        expect_le_expect fun π _ => few_blocks_le_sum_light_blocks hk1_le_r X
          (fun b π => sum_filter_tailCoordWeight_le_two_mul_blockInfluence f H b π) π
    _ = ∑ j : Fin (k + 1), 𝔼 π : ι → Fin r, if X (idx j) π < 2 * θ then (1 : ℝ) else 0 :=
        expect_sum_comm _ _ _
    _ ≤ ∑ _j : Fin (k + 1), (1 / (8 * (k + 1 : ℝ))) :=
        sum_le_sum fun j _ => chebyshev_blockWeight_lt hr_pos Hᶜ (tailCoordWeight f H) hε0 hW_ge
          hw_nn hw_le (sum_tailCoordWeight f H) (idx j)
    _ = ((k + 1 : ℕ) : ℝ) * (1 / (8 * (k + 1 : ℝ))) := by simp
    _ = 1 / 8 := by rw [Nat.cast_add, Nat.cast_one]; field_simp
    _ ≤ 1 / 4 := by norm_num

open scoped Classical in
/-- **FKRSS / Blais random `r`-partition lemma** (`r = ⌈64 * (k + 1) ^ 2 / ε⌉₊`)
[FischerKindlerRonSafraSamorodnitsky2004] [Blais2009]. -/
theorem card_partitions_many_influential_blocks {k : ℕ} {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfar : ∀ g : (ι → Bool) → Bool, IsJunta k g →
      ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι) :
    let r := ⌈64 * ((k + 1 : ℝ) ^ 2) / ε⌉₊
    let θ := ε / (32 * (k + 1 : ℝ) * (r : ℝ))
    (3 / 4 : ℝ) ≤
      (𝔼 π : ι → Fin r,
        if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f} then 1 else 0) := by
  intro r θ
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_ge : 64 * ((k + 1 : ℝ) ^ 2) / ε ≤ (r : ℝ) := Nat.le_ceil _
  have hr_ge_64 : 64 * ((k + 1 : ℝ) ^ 2) ≤ (r : ℝ) :=
    ((le_div_iff₀ hε0).2 (by nlinarith)).trans hr_ge
  have hr_pos : 0 < r := by exact_mod_cast (by nlinarith : (0 : ℝ) < (r : ℝ))
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  have hcomp :
      (𝔼 π : ι → Fin r,
        if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
          then (1 : ℝ) else 0) =
      1 - 𝔼 π : ι → Fin r,
        if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
          then (0 : ℝ) else 1 := by
    have hpt (π : ι → Fin r) :
        (if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
          then (1 : ℝ) else 0) =
        1 - if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
          then (0 : ℝ) else 1 := by split_ifs <;> norm_num
    simp only [hpt, expect_sub_distrib, Fintype.expect_const]
  rw [hcomp]
  suffices hfail :
      (𝔼 π : ι → Fin r,
        if k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
          then (0 : ℝ) else 1) ≤ 1 / 4 by linarith
  by_cases hH : k + 1 ≤ #{i : ι | θ ≤ blockInfluence {i} f}
  · obtain ⟨H₀, hH₀_sub, hH₀_card⟩ := exists_subset_card_eq hH
    exact expect_few_blocks_of_many_heavy hH₀_card
      (fun i hi => (mem_filter.1 (hH₀_sub hi)).2) hr_ge_64
  · dsimp only [θ] at hH
    exact expect_few_blocks_of_few_heavy hε0 hr_ge_64 hfar (by omega)

/-! ### Dimension-free one-sided `k`-junta tester -/

variable (ι) in
/-- **Dimension-free one-sided non-adaptive `k`-junta `PCP.LocalTest`** (`2 * r * s` queries)
[FischerKindlerRonSafraSamorodnitsky2004]. -/
@[expose] def juntaTest (k r s : ℕ) :
    PCP.LocalTest (ι → Bool) ((ι → Fin r) × (Fin r → Fin s → (ι → Bool) × (ι → Bool)))
      (Fin r × Fin s × Bool) Bool where
  query := fun (π, smp) (b, t, side) =>
    let p := smp b t
    if side then (univ.filter (π · = b)).piecewise p.2 p.1 else p.1
  Accepts _ ans :=
    #{b : Fin r | ∃ t : Fin s, ans (b, t, false) ≠ ans (b, t, true)} ≤ k

instance instDecidableAcceptsJuntaTest (k r s : ℕ)
    (seed : (ι → Fin r) × (Fin r → Fin s → (ι → Bool) × (ι → Bool)))
    (ans : Fin r × Fin s × Bool → Bool) :
    Decidable ((juntaTest ι k r s).Accepts seed ans) :=
  inferInstanceAs
    (Decidable (#{b : Fin r | ∃ t : Fin s, ans (b, t, false) ≠ ans (b, t, true)} ≤ k))

private theorem expect_all_trials_agree {r s : ℕ} (f : (ι → Bool) → Bool)
    (π : ι → Fin r) (b : Fin r) :
    (𝔼 smp : Fin r → Fin s → (ι → Bool) × (ι → Bool),
      if ∀ t : Fin s, f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)
        then (1 : ℝ) else 0) =
      (1 - blockInfluence (univ.filter (π · = b)) f) ^ s := by
  rw [← Fintype.expect_expect_update
    (fun smp : Fin r → Fin s → (ι → Bool) × (ι → Bool) =>
      if ∀ t : Fin s, f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)
        then (1 : ℝ) else 0) b]
  simp only [update_self, Fintype.expect_const]
  have hprod (u : Fin s → (ι → Bool) × (ι → Bool)) :
      (if ∀ t : Fin s, f (u t).1 = f ((univ.filter (π · = b)).piecewise (u t).2 (u t).1)
        then (1 : ℝ) else 0) =
        ∏ t : Fin s,
          if f (u t).1 = f ((univ.filter (π · = b)).piecewise (u t).2 (u t).1)
            then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
    split_ifs <;> rfl
  simp only [hprod]
  have h1 (x y : ι → Bool) :
      (if f x = f ((univ.filter (π · = b)).piecewise y x) then (1 : ℝ) else 0) =
        1 - if f x = f ((univ.filter (π · = b)).piecewise y x) then (0 : ℝ) else 1 := by
    split_ifs <;> norm_num
  have hbase :
      (𝔼 p : (ι → Bool) × (ι → Bool),
          if f p.1 = f ((univ.filter (π · = b)).piecewise p.2 p.1) then (1 : ℝ) else 0) =
        1 - blockInfluence (univ.filter (π · = b)) f := by
    rw [Fintype.expect_prod_type]
    unfold blockInfluence
    simp only [h1, expect_sub_distrib, Fintype.expect_const]
  rw [← hbase, Finset.expect_pow, Fintype.piFinset_univ]

private theorem juntaTest_complete {k r s : ℕ} (hr_pos : 0 < r) {g : (ι → Bool) → Bool}
    (hg : IsJunta k g) : (juntaTest ι k r s).acceptProb g = 1 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  obtain ⟨J, hJcard, hJdep⟩ := hg
  rw [PCP.LocalTest.acceptProb_eq_one_iff]
  rintro ⟨π, smp⟩
  change #{b : Fin r | ∃ t : Fin s,
    g (smp b t).1 ≠ g ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)} ≤ k
  have hsub :
      (univ.filter fun b : Fin r => ∃ t : Fin s,
        g (smp b t).1 ≠ g ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)) ⊆
        J.image π := by
    intro b hb
    obtain ⟨t, hne⟩ := (mem_filter.1 hb).2
    have hdiff : ∃ i ∈ J, (smp b t).1 i ≠
        (univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1 i := by
      by_contra hall
      push Not at hall
      exact hne (hJdep fun i hi => hall i hi)
    obtain ⟨i, hiJ, hidiff⟩ := hdiff
    have hib : i ∈ univ.filter (π · = b) := by
      by_contra hni
      exact hidiff (by simp [Finset.piecewise, hni])
    exact mem_image.2 ⟨i, hiJ, (mem_filter.1 hib).2⟩
  exact (card_le_card hsub).trans (card_image_le.trans hJcard)

open scoped Classical in
private theorem passes_juntaTest_le_sum_all_agree {k r s : ℕ} {f : (ι → Bool) → Bool}
    (π : ι → Fin r) {B : Finset (Fin r)} (hB_card : #B = k + 1)
    (smp : Fin r → Fin s → (ι → Bool) × (ι → Bool)) :
    (if (juntaTest ι k r s).Passes f (π, smp) then (1 : ℝ) else 0) ≤
      ∑ b ∈ B, if ∀ t : Fin s,
        f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)
        then (1 : ℝ) else 0 := by
  split_ifs with hpass
  · have hex : ∃ b ∈ B, ∀ t : Fin s,
        f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1) := by
      by_contra hall
      push Not at hall
      have hsub : B ⊆ univ.filter fun b : Fin r => ∃ t : Fin s,
          f (smp b t).1 ≠ f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1) :=
        fun b hb => mem_filter.2 ⟨mem_univ _, hall b hb⟩
      have hcard : k + 1 ≤ #{b : Fin r | ∃ t : Fin s,
          f (smp b t).1 ≠ f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)} :=
        hB_card ▸ card_le_card hsub
      change #{b : Fin r | ∃ t : Fin s,
          f (smp b t).1 ≠ f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)} ≤ k
        at hpass
      omega
    obtain ⟨b, hbB, hball⟩ := hex
    exact (by simp [hball] : (1 : ℝ) = if ∀ t : Fin s,
        f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)
        then 1 else 0).trans_le
      (single_le_sum (f := fun b' => if ∀ t : Fin s,
        f (smp b' t).1 = f ((univ.filter (π · = b')).piecewise (smp b' t).2 (smp b' t).1)
        then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hbB)
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

open scoped Classical in
private theorem juntaTest_good_partition_accept_le {k r s : ℕ} {f : (ι → Bool) → Bool} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsθ : 16 * (k + 1 : ℝ) ≤ (s : ℝ) * θ)
    (π : ι → Fin r)
    (hπ : k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}) :
    (𝔼 smp : Fin r → Fin s → (ι → Bool) × (ι → Bool),
      if (juntaTest ι k r s).Passes f (π, smp) then (1 : ℝ) else 0) ≤ 1 / 16 := by
  obtain ⟨B, hB_sub, hB_card⟩ := exists_subset_card_eq hπ
  calc _ ≤ 𝔼 smp : Fin r → Fin s → (ι → Bool) × (ι → Bool),
          ∑ b ∈ B, if ∀ t : Fin s,
            f (smp b t).1 = f ((univ.filter (π · = b)).piecewise (smp b t).2 (smp b t).1)
            then (1 : ℝ) else 0 :=
        expect_le_expect fun smp _ => passes_juntaTest_le_sum_all_agree π hB_card smp
    _ = ∑ b ∈ B, (1 - blockInfluence (univ.filter (π · = b)) f) ^ s := by
        rw [expect_sum_comm]
        exact sum_congr rfl fun b _ => expect_all_trials_agree f π b
    _ ≤ ∑ _b ∈ B, (1 - θ) ^ s := sum_le_sum fun b hb =>
        pow_le_pow_left₀ (by linarith [blockInfluence_le_one (univ.filter (π · = b)) f])
          (by linarith [(mem_filter.1 (hB_sub hb)).2]) s
    _ ≤ ∑ _b ∈ B, (1 / (1 + (s : ℝ) * θ)) :=
        sum_le_sum fun _ _ => Real.one_sub_pow_le_one_div_one_add_mul hθ0 hθ1 s
    _ ≤ ∑ _b ∈ B, (1 / (16 * (k + 1 : ℝ))) :=
        sum_le_sum fun _ _ => one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (#B : ℝ) * (1 / (16 * (k + 1 : ℝ))) := by simp
    _ = 1 / 16 := by rw [hB_card, Nat.cast_add, Nat.cast_one]; field_simp

/-- **Dimension-free one-sided `k`-junta testing theorem** (`O(k ^ 6 / ε ^ 3)` queries)
[FischerKindlerRonSafraSamorodnitsky2004] [Blais2009]. -/
theorem juntaTest_complete_and_sound (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let r := ⌈64 * ((k + 1 : ℝ) ^ 2) / ε⌉₊
    let s := ⌈512 * ((k + 1 : ℝ) ^ 2) * (r : ℝ) / ε⌉₊
    Fintype.card (Fin r × Fin s × Bool) = 2 * r * s ∧
    (∀ g : (ι → Bool) → Bool, IsJunta k g → (juntaTest ι k r s).acceptProb g = 1) ∧
    (∀ f : (ι → Bool) → Bool,
      (∀ g : (ι → Bool) → Bool, IsJunta k g →
        ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι) →
      (juntaTest ι k r s).acceptProb f ≤ 1 / 3) := by
  intro r s
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_ge : 64 * ((k + 1 : ℝ) ^ 2) / ε ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
  have hr_pos : 0 < r := by exact_mod_cast hr_pos_R
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  refine ⟨by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring,
    fun _ hg => juntaTest_complete hr_pos hg, fun f hfar => ?_⟩
  classical
  set θ : ℝ := ε / (32 * (k + 1 : ℝ) * (r : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one (by positivity)]
    cast_nlinarith
  have hsθ : 16 * (k + 1 : ℝ) ≤ (s : ℝ) * θ := by
    have h1 : (512 * ((k + 1 : ℝ) ^ 2) * (r : ℝ) / ε) * θ = 16 * (k + 1 : ℝ) := by
      dsimp only [θ]; field_simp; ring
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (512 * ((k + 1 : ℝ) ^ 2) * (r : ℝ) / ε))
      hθ_pos.le]
  have hpart := card_partitions_many_influential_blocks (k := k) hε0 hε1 hfar
  dsimp only at hpart
  rw [PCP.LocalTest.acceptProb, Fintype.expect_prod_type]
  let good (π : ι → Fin r) : Prop :=
    k + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) f}
  have havg_le : (𝔼 π : ι → Fin r, 𝔼 smp : Fin r → Fin s → (ι → Bool) × (ι → Bool),
      if (juntaTest ι k r s).Passes f (π, smp) then (1 : ℝ) else 0) ≤
      𝔼 π : ι → Fin r, if good π then (1 / 16 : ℝ) else 1 := by
    refine expect_le_expect fun π _ => ?_
    split_ifs with hπ
    · exact juntaTest_good_partition_accept_le hθ_pos.le hθ1 hsθ π hπ
    · exact (expect_le_expect fun _ _ => by split_ifs <;> norm_num).trans_eq
        (Fintype.expect_const (1 : ℝ))
  have hsplit : (𝔼 π : ι → Fin r, if good π then (1 / 16 : ℝ) else 1) =
      1 - (15 / 16 : ℝ) * 𝔼 π : ι → Fin r, if good π then (1 : ℝ) else 0 := by
    have hpt (π : ι → Fin r) : (if good π then (1 / 16 : ℝ) else 1) =
        1 - (15 / 16 : ℝ) * if good π then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    simp only [hpt, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  linarith

end JuntaAndBlockInfluence

/-! ### Chockler–Gutfreund (2004) adaptive `k`-junta query lower bounds -/

section ChocklerGutfreund

/-- Splitting a set of bitstrings on a coordinate `i` where two elements `a, b ∈ S` differ yields
two nonempty halves whose cardinalities sum to `#S`. -/
private theorem card_filter_coord_split {m : ℕ} (S : Finset (BitString m)) (i : Fin m)
    {a b : BitString m} (ha : a ∈ S) (hb : b ∈ S) (hab : a i ≠ b i) :
    #(S.filter (· i = false)) + #(S.filter (· i = true)) = #S ∧
      0 < #(S.filter (· i = false)) ∧ 0 < #(S.filter (· i = true)) := by
  have hsum : #(S.filter (· i = false)) + #(S.filter (· i = true)) = #S := by
    have h := card_filter_add_card_filter_not (s := S) (fun x : BitString m => x i = false)
    have heq : S.filter (fun x : BitString m => ¬x i = false) = S.filter (· i = true) := by
      ext x; simp
    rwa [heq] at h
  have hpos0 : 0 < #(S.filter (· i = false)) := by
    cases h : a i
    · exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, h⟩⟩
    · exact card_pos.2 ⟨b, mem_filter.2 ⟨hb, by cases hb0 : b i <;> simp_all⟩⟩
  have hpos1 : 0 < #(S.filter (· i = true)) := by
    cases h : a i
    · exact card_pos.2 ⟨b, mem_filter.2 ⟨hb, by cases hb0 : b i <;> simp_all⟩⟩
    · exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, h⟩⟩
  exact ⟨hsum, hpos0, hpos1⟩

/-- Every set `Q` of bitstrings is separated by at most `#Q - 1` coordinates. -/
private theorem exists_separating_coords {n : ℕ} :
    ∀ m : ℕ, ∀ Q : Finset (BitString n), #Q ≤ m →
      ∃ J : Finset (Fin n), #J ≤ #Q - 1 ∧
        ∀ x ∈ Q, ∀ y ∈ Q, (∀ i ∈ J, x i = y i) → x = y
  | 0, Q, hQ => by
    have hQ0 : Q = ∅ := card_eq_zero.1 (Nat.le_zero.1 hQ)
    exact ⟨∅, by simp [hQ0], by simp [hQ0]⟩
  | m + 1, Q, hQ => by
    by_cases hle1 : #Q ≤ 1
    · refine ⟨∅, by simp, fun x hx y hy _ => ?_⟩
      obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 hle1
      exact (mem_singleton.1 (ha hx)).trans (mem_singleton.1 (ha hy)).symm
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #Q)
      have hdiff : ∃ i : Fin n, a i ≠ b i := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      obtain ⟨i, hi⟩ := hdiff
      set Q₀ : Finset (BitString n) := Q.filter (· i = false)
      set Q₁ : Finset (BitString n) := Q.filter (· i = true)
      obtain ⟨hsum, hQ₀_pos, hQ₁_pos⟩ : #Q₀ + #Q₁ = #Q ∧ 0 < #Q₀ ∧ 0 < #Q₁ :=
        card_filter_coord_split Q i ha hb hi
      obtain ⟨J₀, hJ₀_card, hJ₀_sep⟩ := exists_separating_coords m Q₀ (by omega)
      obtain ⟨J₁, hJ₁_card, hJ₁_sep⟩ := exists_separating_coords m Q₁ (by omega)
      refine ⟨insert i (J₀ ∪ J₁), ?_, ?_⟩
      · have := card_insert_le i (J₀ ∪ J₁)
        have := card_union_le J₀ J₁
        omega
      · intro x hx y hy hagree
        have hxi : x i = y i := hagree i (mem_insert_self i _)
        cases hxv : x i
        · exact hJ₀_sep x (mem_filter.2 ⟨hx, hxv⟩) y (mem_filter.2 ⟨hy, hxi.symm.trans hxv⟩)
            fun j hj => hagree j (mem_insert_of_mem (mem_union_left J₁ hj))
        · exact hJ₁_sep x (mem_filter.2 ⟨hx, hxv⟩) y (mem_filter.2 ⟨hy, hxi.symm.trans hxv⟩)
            fun j hj => hagree j (mem_insert_of_mem (mem_union_right J₀ hj))

/-- Any function on `BitString n` can be interpolated on a finite query set `Q` by a
`(#Q - 1)`-junta. -/
private theorem exists_junta_eqOn {n : ℕ} (f : BitString n → Bool) (Q : Finset (BitString n)) :
    ∃ g : BitString n → Bool, IsJunta (#Q - 1) g ∧ ∀ x ∈ Q, g x = f x := by
  classical
  obtain ⟨J, hJcard, hJsep⟩ := exists_separating_coords (#Q) Q le_rfl
  let g : BitString n → Bool := fun z =>
    if h : ∃ x ∈ Q, ∀ i ∈ J, x i = z i then f h.choose else false
  refine ⟨g, ⟨J, hJcard, ?_⟩, ?_⟩
  · intro z₁ z₂ hagree
    have hiff : (∃ x ∈ Q, ∀ i ∈ J, x i = z₁ i) ↔ (∃ x ∈ Q, ∀ i ∈ J, x i = z₂ i) := by
      constructor <;> rintro ⟨x, hx, hxz⟩ <;> exact ⟨x, hx, fun i hi => by
        have := hagree i hi; simp_all⟩
    dsimp only [g]
    by_cases h1 : ∃ x ∈ Q, ∀ i ∈ J, x i = z₁ i
    · have h2 : ∃ x ∈ Q, ∀ i ∈ J, x i = z₂ i := hiff.1 h1
      simp only [h1, h2, ↓reduceDIte]
      have heq : h1.choose = h2.choose :=
        hJsep h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1 fun i hi => by
          rw [h1.choose_spec.2 i hi, h2.choose_spec.2 i hi, hagree i hi]
      rw [heq]
    · have h2 : ¬∃ x ∈ Q, ∀ i ∈ J, x i = z₂ i := fun h => h1 (hiff.2 h)
      simp only [h1, h2, ↓reduceDIte]
  · intro x hx
    have hex : ∃ y ∈ Q, ∀ i ∈ J, y i = x i := ⟨x, hx, fun _ _ => rfl⟩
    dsimp only [g]
    simp only [hex, ↓reduceDIte]
    rw [hJsep hex.choose hex.choose_spec.1 x hx hex.choose_spec.2]

/-- Flipping a single coordinate `c` is an involution preserving expected disagreement. -/
private theorem expect_disagree_flip {n : ℕ} (c : Fin n) (f g : BitString n → Bool) :
    (𝔼 x : BitString n, if f (update x c (!x c)) ≠ g (update x c (!x c)) then (1 : ℝ) else 0) =
      (hammingDist f g : ℝ) / 2 ^ n := by
  have hinv : Function.Involutive (fun x : BitString n => update x c (!x c)) := fun x => by
    funext j
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  rw [Fintype.expect_equiv hinv.toPerm
      (fun x => if f (update x c (!x c)) ≠ g (update x c (!x c)) then (1 : ℝ) else 0)
      (fun x => if f x ≠ g x then (1 : ℝ) else 0) fun _ => rfl]
  simpa only [Fintype.card_fin] using (hammingDist_div_two_pow_eq_expect f g).symm

/-- Parity on a `(k + 1)`-element set is `1 / 2`-far from every `k`-junta. -/
private theorem half_le_relDist_parityOn_of_junta {n k : ℕ} {S₀ : Finset (Fin n)}
    (hS₀ : #S₀ = k + 1) {g : BitString n → Bool} (hg : IsJunta k g) :
    (1 / 2 : ℝ) ≤ (hammingDist (parityOn S₀) g : ℝ) / 2 ^ n := by
  obtain ⟨J, hJcard, hJdep⟩ := hg
  have hdiff : (S₀ \ J).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have := card_le_card hemp
    omega
  obtain ⟨i₀, hi₀⟩ := hdiff
  obtain ⟨hi₀S, hi₀J⟩ := mem_sdiff.1 hi₀
  let flip : BitString n → BitString n := fun x => update x i₀ (!x i₀)
  have hflip_g (x : BitString n) : g (flip x) = g x :=
    hJdep fun j hj => by
      have hne : j ≠ i₀ := fun h => hi₀J (h ▸ hj)
      simp [flip, hne]
  have hflip_par (x : BitString n) : parityOn S₀ (flip x) = !parityOn S₀ x := by
    rw [parityOn_eq_xor_erase hi₀S, parityOn_eq_xor_erase hi₀S,
      parityOn_update_of_notMem (notMem_erase i₀ S₀)]
    simp only [flip, update_self]
    cases x i₀ <;> cases parityOn (S₀.erase i₀) x <;> rfl
  have hsum :
      (𝔼 x : BitString n, if parityOn S₀ x ≠ g x then (1 : ℝ) else 0) +
        (𝔼 x : BitString n, if parityOn S₀ (flip x) ≠ g (flip x) then (1 : ℝ) else 0) = 1 := by
    rw [← expect_add_distrib]
    have hpt (x : BitString n) :
        (if parityOn S₀ x ≠ g x then (1 : ℝ) else 0) +
          (if parityOn S₀ (flip x) ≠ g (flip x) then (1 : ℝ) else 0) = 1 := by
      rw [hflip_g, hflip_par]
      cases parityOn S₀ x <;> cases g x <;> norm_num
    simp only [hpt, Fintype.expect_const]
  have hdist : (hammingDist (parityOn S₀) g : ℝ) / 2 ^ n =
      𝔼 x : BitString n, if parityOn S₀ x ≠ g x then (1 : ℝ) else 0 := by
    simpa only [Fintype.card_fin] using hammingDist_div_two_pow_eq_expect (parityOn S₀) g
  have hflip_avg := expect_disagree_flip i₀ (parityOn S₀) g
  linarith

/-- The set of Hamming-1 edge directions inside a finite set `P ⊆ BitString m` has size
`≤ #P - 1`. -/
private theorem card_edgeDirs_le {m : ℕ} :
    ∀ t : ℕ, ∀ P : Finset (BitString m), #P ≤ t →
      #{i : Fin m | ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ ∀ j : Fin m, j ≠ i → u j = v j} ≤ #P - 1
  | 0, P, hP => by
    have hP0 : P = ∅ := card_eq_zero.1 (Nat.le_zero.1 hP)
    simp [hP0]
  | t + 1, P, hP => by
    classical
    let E (S : Finset (BitString m)) : Finset (Fin m) :=
      univ.filter fun i => ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∀ j : Fin m, j ≠ i → u j = v j
    change #(E P) ≤ #P - 1
    by_cases hE : (E P).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hE
      obtain ⟨u, hu, v, hv, huv, huv_eq⟩ := (mem_filter.1 hi₀).2
      have huvi₀ : u i₀ ≠ v i₀ := fun h => huv (funext fun j =>
        if hj : j = i₀ then hj ▸ h else huv_eq j hj)
      set P₀ : Finset (BitString m) := P.filter (· i₀ = false)
      set P₁ : Finset (BitString m) := P.filter (· i₀ = true)
      obtain ⟨hsum, hP₀_pos, hP₁_pos⟩ : #P₀ + #P₁ = #P ∧ 0 < #P₀ ∧ 0 < #P₁ :=
        card_filter_coord_split P i₀ hu hv huvi₀
      have hsub : E P ⊆ insert i₀ (E P₀ ∪ E P₁) := by
        intro i hi
        by_cases hii₀ : i = i₀
        · subst hii₀; exact mem_insert_self i _
        · refine mem_insert_of_mem ?_
          obtain ⟨a, ha, b, hb, hab, hab_eq⟩ := (mem_filter.1 hi).2
          have hai₀ : a i₀ = b i₀ := hab_eq i₀ (Ne.symm hii₀)
          cases ha0 : a i₀
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,
              a, mem_filter.2 ⟨ha, ha0⟩, b, mem_filter.2 ⟨hb, hai₀.symm.trans ha0⟩, hab, hab_eq⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,
              a, mem_filter.2 ⟨ha, ha0⟩, b, mem_filter.2 ⟨hb, hai₀.symm.trans ha0⟩, hab, hab_eq⟩)
      have h0 : #(E P₀) ≤ #P₀ - 1 := card_edgeDirs_le t P₀ (by omega)
      have h1 : #(E P₁) ≤ #P₁ - 1 := card_edgeDirs_le t P₁ (by omega)
      have hc1 : #(E P) ≤ #(insert i₀ (E P₀ ∪ E P₁)) := card_le_card hsub
      have hc2 : #(insert i₀ (E P₀ ∪ E P₁)) ≤ 1 + #(E P₀) + #(E P₁) := by
        have := card_insert_le i₀ (E P₀ ∪ E P₁)
        have := card_union_le (E P₀) (E P₁)
        omega
      omega
    · rw [not_nonempty_iff_eq_empty.1 hE, card_empty]
      exact Nat.zero_le _

/-- Fourth moment of a sum of independent uniform `±1` variables indexed by `BitString k`:
`𝔼_X [(∑ z, X z)^4] ≤ 3 * (2 ^ k)^2`. -/
private theorem expect_sum_rademacher_pow_four (k : ℕ) :
    (𝔼 X : BitString k → Bool,
      (∑ z : BitString k, signVal (X z)) ^ 4) ≤ 3 * ((2 : ℝ) ^ k) ^ 2 := by
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] using
    expect_sum_mul_signVal_pow_four_le (fun _ : BitString k => (1 : ℝ))

/-- For `k ≥ 7`, `(k + 1) * 243 / 4 ^ k ≤ 2 / 15`. -/
private theorem fourth_moment_tail_le {k : ℕ} (hk : 7 ≤ k) :
    ((k + 1 : ℝ) * 243) / (4 : ℝ) ^ k ≤ 2 / 15 := by
  have hnat : ∀ m : ℕ, 7 ≤ m → 15 * (m + 1) * 243 ≤ 2 * 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hstep : 15 * (m + 1 + 1) * 243 ≤ 4 * (15 * (m + 1) * 243) := by linarith
      calc 15 * (m + 1 + 1) * 243 ≤ 4 * (15 * (m + 1) * 243) := hstep
        _ ≤ 4 * (2 * 4 ^ m) := Nat.mul_le_mul_left 4 ih
        _ = 2 * 4 ^ (m + 1) := by rw [pow_succ]; ring
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := hnat k hk
  cast_linarith

/-- Number of functions `BitString m → Bool` agreeing with a prescribed value on a subset `A`. -/
private theorem card_agree_on {m : ℕ} (A : Finset (BitString m)) (v : BitString m → Bool) :
    #{h : BitString m → Bool | ∀ u ∈ A, h u = v u} = 2 ^ (2 ^ m - #A) := by
  rw [card_filter_forall_mem_eq A v, Fintype.card_bool, card_compl, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Leading `k + 1` coordinates of `BitString n`. -/
private def cgLeadSet {n k : ℕ} (hkn : k + 1 ≤ n) : Finset (Fin n) :=
  (univ : Finset (Fin (k + 1))).map
    ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def cgProj {n k : ℕ} (hkn : k + 1 ≤ n) (x : BitString n) : BitString (k + 1) :=
  fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩

private def cgDrop {k : ℕ} (i : Fin (k + 1)) (u : BitString (k + 1)) : BitString k :=
  fun j => u (i.succAbove j)

private def cgLiftNo {n k : ℕ} (hkn : k + 1 ≤ n) (f : BitString (k + 1) → Bool) :
    BitString n → Bool :=
  fun x => f (cgProj hkn x)

private def cgLiftYes {n k : ℕ} (hkn : k + 1 ≤ n) (i : Fin (k + 1)) (g : BitString k → Bool) :
    BitString n → Bool :=
  fun x => g (cgDrop i (cgProj hkn x))

private noncomputable def cgInfl {k : ℕ} (i₀ : Fin (k + 1)) (f : BitString (k + 1) → Bool) : ℝ :=
  𝔼 z : BitString k,
    if f (Fin.insertNth i₀ false z) ≠ f (Fin.insertNth i₀ true z) then (1 : ℝ) else 0

private theorem cgDrop_insertNth {k : ℕ} (i₀ : Fin (k + 1)) (b : Bool) (z : BitString k) :
    cgDrop i₀ (Fin.insertNth i₀ b z) = z := by
  funext j
  simp [cgDrop, Fin.insertNth_apply_succAbove]

private theorem chocklerGutfreund_one_sided_lower {n k : ℕ} (hkn : k + 1 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomp : ∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g = 0)
    (hsound : ∀ f : BitString n → Bool,
      (∀ g, IsJunta k g → (1 / 2 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
      0 < μ.errorProb (fun _ => true) f) :
    k + 1 ≤ μ.depth := by
  classical
  have hS₀_card : #(cgLeadSet hkn) = k + 1 := by simp [cgLeadSet]
  by_contra! hlt
  have hpos : 0 < μ.errorProb (fun _ => true) (parityOn (cgLeadSet hkn)) :=
    hsound (parityOn (cgLeadSet hkn)) fun g hg => half_le_relDist_parityOn_of_junta hS₀_card hg
  have hex : ∃ t ∈ μ.weights.support, t.eval (parityOn (cgLeadSet hkn)) ≠ true := by
    by_contra hall
    push Not at hall
    exact hpos.ne' (RandomizedDecisionTree.errorProb_eq_zero_iff.2 hall)
  obtain ⟨t, ht_supp, ht_rej⟩ := hex
  have ht_depth : t.depth ≤ k := (RandomizedDecisionTree.depth_le_depth ht_supp).trans (by omega)
  let Q : Finset (BitString n) := t.queries (parityOn (cgLeadSet hkn))
  have hQcard : #Q ≤ k := (t.card_queries_le_depth _).trans ht_depth
  obtain ⟨g, ⟨J, hJcard, hJdep⟩, hgeq⟩ := exists_junta_eqOn (parityOn (cgLeadSet hkn)) Q
  have hg_acc : t.eval g = true :=
    RandomizedDecisionTree.errorProb_eq_zero_iff.1 (hcomp g ⟨J, hJcard.trans (by omega), hJdep⟩)
      t ht_supp
  have heval_eq : t.eval g = t.eval (parityOn (cgLeadSet hkn)) :=
    t.eval_eq_of_forall_mem_queries fun x hx => hgeq x hx
  exact ht_rej (heval_eq.symm.trans hg_acc)

private theorem cg_depth_pos {n k : ℕ} (hkn : k + 1 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomp : ∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool,
      (∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    1 ≤ μ.depth := by
  classical
  have hS₀_card : #(cgLeadSet hkn) = k + 1 := by simp [cgLeadSet]
  by_contra! h0
  have hd0 : μ.depth = 0 := by omega
  let g0 : BitString n → Bool := fun _ => false
  have hfar : ∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist (parityOn (cgLeadSet hkn)) g : ℝ) /
      2 ^ n :=
    fun g hg => (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2).trans
      (half_le_relDist_parityOn_of_junta hS₀_card hg)
  have he1 := hcomp g0 ⟨∅, by simp, fun _ _ _ => rfl⟩
  have he2 := hsound (parityOn (cgLeadSet hkn)) hfar
  have hsame (t : DecisionTree (BitString n) Bool) (ht : t ∈ μ.weights.support) :
      t.eval g0 = t.eval (parityOn (cgLeadSet hkn)) := by
    have ht0 : t.depth = 0 :=
      Nat.le_zero.1 ((RandomizedDecisionTree.depth_le_depth ht).trans hd0.le)
    cases t with
    | leaf b => rfl
    | node _ _ _ => simp [DecisionTree.depth] at ht0
  have hsum1 : μ.errorProb (fun _ => true) g0 +
      μ.errorProb (fun _ => false) (parityOn (cgLeadSet hkn)) = 1 := by
    rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum,
      Finsupp.sum, Finsupp.sum, ← sum_add_distrib]
    calc (∑ t ∈ μ.weights.support,
            (μ.weights t * (if t.eval g0 = true then (0 : ℝ) else 1) +
              μ.weights t * (if t.eval (parityOn (cgLeadSet hkn)) = false then (0 : ℝ) else 1)))
        = ∑ t ∈ μ.weights.support, μ.weights t * 1 := by
          refine sum_congr rfl fun t ht => ?_
          rw [hsame t ht]
          cases t.eval (parityOn (cgLeadSet hkn)) <;> simp
      _ = 1 := by simp only [mul_one]; exact μ.total
  linarith

private theorem cgLiftYes_isJunta {n k : ℕ} (hkn : k + 1 ≤ n) (i : Fin (k + 1))
    (g : BitString k → Bool) : IsJunta k (cgLiftYes hkn i g) := by
  let J : Finset (Fin n) := (univ : Finset (Fin k)).map
    ⟨fun j => ⟨(i.succAbove j).val, lt_of_lt_of_le (i.succAbove j).isLt hkn⟩,
      fun _ _ h => i.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  refine ⟨J, by simp [J], fun x y hxy => ?_⟩
  dsimp only [cgLiftYes, cgDrop, cgProj]
  congr 1
  funext j
  exact hxy ⟨(i.succAbove j).val, lt_of_lt_of_le (i.succAbove j).isLt hkn⟩
    (mem_map.2 ⟨j, mem_univ j, rfl⟩)

private theorem cg_expect_flip_eq_infl {n k : ℕ} (hkn : k + 1 ≤ n) (i₀ : Fin (k + 1))
    (f : BitString (k + 1) → Bool) :
    (𝔼 x : BitString n,
      if cgLiftNo hkn f x ≠ cgLiftNo hkn f (update x ⟨i₀.val, lt_of_lt_of_le i₀.isLt hkn⟩
        (!x ⟨i₀.val, lt_of_lt_of_le i₀.isLt hkn⟩))
      then (1 : ℝ) else 0) = cgInfl i₀ f := by
  set c₀ : Fin n := ⟨i₀.val, lt_of_lt_of_le i₀.isLt hkn⟩
  have hproj_flip (x : BitString n) :
      (if cgLiftNo hkn f x ≠ cgLiftNo hkn f (update x c₀ (!x c₀)) then (1 : ℝ) else 0) =
        if f (Fin.insertNth i₀ false (cgDrop i₀ (cgProj hkn x))) ≠
          f (Fin.insertNth i₀ true (cgDrop i₀ (cgProj hkn x))) then (1 : ℝ) else 0 := by
    have h1 (b : Bool) :
        Fin.insertNth i₀ b (cgDrop i₀ (cgProj hkn x)) = update (cgProj hkn x) i₀ b := by
      funext j
      refine Fin.succAboveCases i₀ (by simp) (fun l => by simp [cgDrop]) j
    have hp : cgProj hkn (update x c₀ (!x c₀)) = update (cgProj hkn x) i₀ (!(cgProj hkn x i₀)) := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [cgProj, c₀]
      · have hne : (⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ : Fin n) ≠ c₀ :=
          fun he => hj (Fin.ext (by simpa [c₀] using congrArg Fin.val he))
        simp [cgProj, hne, hj]
    simp only [cgLiftNo, hp, h1 false, h1 true]
    cases hx : cgProj hkn x i₀
    · rw [show update (cgProj hkn x) i₀ false = cgProj hkn x by rw [← hx]; exact update_eq_self _ _,
        Bool.not_false]
    · simp only [show update (cgProj hkn x) i₀ true = cgProj hkn x by
        rw [← hx]; exact update_eq_self _ _, Bool.not_true, ne_comm]
  simp only [hproj_flip]
  let emb : Fin k ↪ Fin n :=
    ⟨fun j => ⟨(i₀.succAbove j).val, lt_of_lt_of_le (i₀.succAbove j).isLt hkn⟩,
      fun _ _ h => i₀.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  exact Fintype.expect_comp_embedding emb
    (fun z => if f (Fin.insertNth i₀ false z) ≠ f (Fin.insertNth i₀ true z)
      then (1 : ℝ) else 0)

private theorem cg_far_of_infl {n k : ℕ} (hkn : k + 1 ≤ n) (f : BitString (k + 1) → Bool)
    (hinf : ∀ i₀ : Fin (k + 1), (1 / 3 : ℝ) ≤ cgInfl i₀ f) :
    ∀ h : BitString n → Bool, IsJunta k h →
      (1 / 6 : ℝ) ≤ (hammingDist (cgLiftNo hkn f) h : ℝ) / 2 ^ n := by
  rintro h ⟨J, hJcard, hJdep⟩
  have hS₀_card : #(cgLeadSet hkn) = k + 1 := by simp [cgLeadSet]
  have hdiff : (cgLeadSet hkn \ J).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have := card_le_card hemp
    omega
  obtain ⟨idx₀, hidx₀⟩ := hdiff
  obtain ⟨hidx₀S, hidx₀J⟩ := mem_sdiff.1 hidx₀
  obtain ⟨i₀, -, hi₀_eq⟩ := mem_map.1 hidx₀S
  let c₀ : Fin n := ⟨i₀.val, lt_of_lt_of_le i₀.isLt hkn⟩
  have hc₀_eq : c₀ = idx₀ := hi₀_eq
  let flip : BitString n → BitString n := fun x => update x c₀ (!x c₀)
  have hflip_h (x : BitString n) : h (flip x) = h x :=
    hJdep fun j hj => by
      have hne : j ≠ c₀ := fun he => hidx₀J (hc₀_eq ▸ he ▸ hj)
      simp [flip, hne]
  have hdist_eq : (hammingDist (cgLiftNo hkn f) h : ℝ) / 2 ^ n =
      𝔼 x : BitString n, if cgLiftNo hkn f x ≠ h x then (1 : ℝ) else 0 := by
    simpa only [Fintype.card_fin] using hammingDist_div_two_pow_eq_expect (cgLiftNo hkn f) h
  have hflip_avg := (expect_disagree_flip c₀ (cgLiftNo hkn f) h).trans hdist_eq
  have hpair (x : BitString n) :
      (if cgLiftNo hkn f x ≠ cgLiftNo hkn f (flip x) then (1 : ℝ) else 0) ≤
        (if cgLiftNo hkn f x ≠ h x then (1 : ℝ) else 0) +
          (if cgLiftNo hkn f (flip x) ≠ h (flip x) then (1 : ℝ) else 0) := by
    rw [hflip_h]
    cases cgLiftNo hkn f x <;> cases cgLiftNo hkn f (flip x) <;> cases h x <;> norm_num
  have h2le : cgInfl i₀ f ≤ 2 * ((hammingDist (cgLiftNo hkn f) h : ℝ) / 2 ^ n) := by
    rw [hdist_eq, ← cg_expect_flip_eq_infl hkn i₀ f]
    calc _ ≤ 𝔼 x : BitString n, ((if cgLiftNo hkn f x ≠ h x then (1 : ℝ) else 0) +
            (if cgLiftNo hkn f (flip x) ≠ h (flip x) then (1 : ℝ) else 0)) :=
          expect_le_expect fun x _ => hpair x
      _ = 2 * 𝔼 x : BitString n, if cgLiftNo hkn f x ≠ h x then (1 : ℝ) else 0 := by
          rw [expect_add_distrib, hflip_avg]; ring
  linarith [hinf i₀]

/-- Split `f : BitString (k + 1) → Bool` into its `false`-slice and its `i₀`-derivative. -/
private def cgSliceXorEquiv {k : ℕ} (i₀ : Fin (k + 1)) :
    (BitString (k + 1) → Bool) ≃ (BitString k → Bool) × (BitString k → Bool) where
  toFun f :=
    (fun z => f (Fin.insertNth i₀ false z),
     fun z => f (Fin.insertNth i₀ false z) ^^ f (Fin.insertNth i₀ true z))
  invFun p u :=
    if u i₀ = false then p.1 (cgDrop i₀ u)
    else p.1 (cgDrop i₀ u) ^^ p.2 (cgDrop i₀ u)
  left_inv f := funext fun u => by
    have hins (b : Bool) (h : u i₀ = b) : Fin.insertNth i₀ b (cgDrop i₀ u) = u := by
      funext j
      exact Fin.succAboveCases i₀ (by simp [h]) (fun l => by simp [cgDrop]) j
    cases hu : u i₀
    · simp only [hu, ↓reduceIte, hins false hu]
    · simp only [hu, Bool.true_eq_false, ↓reduceIte, hins true hu]
      cases f (Fin.insertNth i₀ false (cgDrop i₀ u)) <;> cases f u <;> rfl
  right_inv := fun ⟨a, b⟩ => Prod.ext
    (funext fun z => by simp [cgDrop_insertNth])
    (funext fun z => by simp [cgDrop_insertNth])

private theorem cg_expect_low_infl_le {k : ℕ} (i₀ : Fin (k + 1)) :
    (𝔼 f : BitString (k + 1) → Bool, if cgInfl i₀ f < 1 / 3 then (1 : ℝ) else 0) ≤
      243 / (4 : ℝ) ^ k := by
  have hinfl_eq (f : BitString (k + 1) → Bool) :
      cgInfl i₀ f = (1 / 2 : ℝ) -
        (∑ z : BitString k, signVal ((cgSliceXorEquiv i₀ f).2 z)) / (2 * (2 : ℝ) ^ k) := by
    dsimp only [cgInfl, cgSliceXorEquiv]
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by simp
    rw [hcard]
    have hterm (z : BitString k) :
        (if f (Fin.insertNth i₀ false z) ≠ f (Fin.insertNth i₀ true z) then (1 : ℝ) else 0) =
          (1 - signVal (f (Fin.insertNth i₀ false z) ^^ f (Fin.insertNth i₀ true z))) / 2 := by
      cases f (Fin.insertNth i₀ false z) <;> cases f (Fin.insertNth i₀ true z) <;>
        norm_num [signVal]
    simp only [hterm, ← sum_div, sum_sub_distrib, sum_const, card_univ, hcard, nsmul_eq_mul,
      mul_one]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_div, sub_div, mul_comm 2 ((2 : ℝ) ^ k)]
    congr 1; field_simp [h2k]
  rw [Fintype.expect_equiv (cgSliceXorEquiv i₀)
      (fun f => if cgInfl i₀ f < 1 / 3 then (1 : ℝ) else 0)
      (fun p => if (1 / 2 : ℝ) - (∑ z : BitString k, signVal (p.2 z)) / (2 * (2 : ℝ) ^ k) < 1 / 3
        then (1 : ℝ) else 0) (fun f => by rw [hinfl_eq]),
    Fintype.expect_prod_type]
  simp only [Fintype.expect_const]
  have hmarkov : ((2 : ℝ) ^ k / 3) ^ 4 *
      (𝔼 X : BitString k → Bool,
        if (1 / 2 : ℝ) - (∑ z : BitString k, signVal (X z)) / (2 * (2 : ℝ) ^ k) < 1 / 3
          then (1 : ℝ) else 0) ≤
      𝔼 X : BitString k → Bool, (∑ z : BitString k, signVal (X z)) ^ 4 := by
    rw [mul_expect]
    refine expect_le_expect fun X _ => ?_
    split_ifs with hlt
    · rw [mul_one]
      have h1 : (1 / 6 : ℝ) < (∑ z : BitString k, signVal (X z)) / (2 * (2 : ℝ) ^ k) := by linarith
      rw [lt_div_iff₀ (by positivity)] at h1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    · rw [mul_zero, show (∑ z : BitString k, signVal (X z)) ^ 4 =
        ((∑ z : BitString k, signVal (X z)) ^ 2) ^ 2 by ring]
      exact sq_nonneg _
  have hle := (le_div_iff₀' (by positivity : 0 < ((2 : ℝ) ^ k / 3) ^ 4)).2
    (hmarkov.trans (expect_sum_rademacher_pow_four k))
  refine hle.trans_eq ?_
  rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]]
  field_simp; ring

private theorem cg_expect_bad_no_le {k : ℕ} (hk : 7 ≤ k) :
    (𝔼 f : BitString (k + 1) → Bool,
      if ∀ i₀ : Fin (k + 1), (1 / 3 : ℝ) ≤ cgInfl i₀ f then (0 : ℝ) else 1) ≤ 2 / 15 := by
  have hpt (f : BitString (k + 1) → Bool) :
      (if ∀ i₀ : Fin (k + 1), (1 / 3 : ℝ) ≤ cgInfl i₀ f then (0 : ℝ) else 1) ≤
        ∑ i₀ : Fin (k + 1), if cgInfl i₀ f < 1 / 3 then (1 : ℝ) else 0 := by
    split_ifs with hall
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact (ite_eq_left hi₀).symm.trans_le
        (single_le_sum (f := fun i' => if cgInfl i' f < 1 / 3 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_univ i₀))
  calc _ ≤ 𝔼 f : BitString (k + 1) → Bool,
          ∑ i₀ : Fin (k + 1), if cgInfl i₀ f < 1 / 3 then (1 : ℝ) else 0 :=
        expect_le_expect fun f _ => hpt f
    _ = ∑ i₀ : Fin (k + 1),
          𝔼 f : BitString (k + 1) → Bool, if cgInfl i₀ f < 1 / 3 then (1 : ℝ) else 0 :=
        expect_sum_comm _ _ _
    _ ≤ ∑ _i₀ : Fin (k + 1), (243 / (4 : ℝ) ^ k) :=
        sum_le_sum fun i₀ _ => cg_expect_low_infl_le i₀
    _ = ((k + 1 : ℝ) * 243) / (4 : ℝ) ^ k := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ 2 / 15 := fourth_moment_tail_le hk

private noncomputable def cgLoss {n k : ℕ} (hkn : k + 1 ≤ n)
    (t : DecisionTree (BitString n) Bool) : ℝ :=
  (𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
      if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0) +
    (𝔼 f : BitString (k + 1) → Bool,
      if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0)

private theorem cg_yes_loss_le {n k : ℕ} (hkn : k + 1 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomp : ∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g ≤ 1 / 3) :
    (μ.weights.sum fun t w =>
      w * 𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
        if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0) ≤ 1 / 3 := by
  have hswap :
      (μ.weights.sum fun t w => w * 𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
        if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0) =
      𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
        μ.errorProb (fun _ => true) (cgLiftYes hkn i g) := by
    simp only [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, mul_expect]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun i _ => ?_
    rw [← expect_sum_comm]
    refine expect_congr rfl fun g _ => sum_congr rfl fun t _ => ?_
    cases t.eval (cgLiftYes hkn i g) <;> simp
  rw [hswap]
  exact (expect_le_expect fun i _ => expect_le_expect fun g _ =>
    hcomp (cgLiftYes hkn i g) (cgLiftYes_isJunta hkn i g)).trans_eq (by simp)

private theorem cg_no_loss_le {n k : ℕ} (hkn : k + 1 ≤ n) (hk : 7 ≤ k)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hsound : ∀ f : BitString n → Bool,
      (∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    (μ.weights.sum fun t w =>
      w * 𝔼 f : BitString (k + 1) → Bool,
        if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0) ≤ 7 / 15 := by
  classical
  have hswap :
      (μ.weights.sum fun t w => w * 𝔼 f : BitString (k + 1) → Bool,
        if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0) =
      𝔼 f : BitString (k + 1) → Bool, μ.errorProb (fun _ => false) (cgLiftNo hkn f) := by
    simp only [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, mul_expect]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun f _ => sum_congr rfl fun t _ => ?_
    cases t.eval (cgLiftNo hkn f) <;> simp
  rw [hswap]
  calc _ ≤ 𝔼 f : BitString (k + 1) → Bool,
          ((1 / 3 : ℝ) + if ∀ i₀ : Fin (k + 1), (1 / 3 : ℝ) ≤ cgInfl i₀ f then (0 : ℝ) else 1) := by
        refine expect_le_expect fun f _ => ?_
        split_ifs with hinf
        · rw [add_zero]; exact hsound (cgLiftNo hkn f) (cg_far_of_infl hkn f hinf)
        · linarith [RandomizedDecisionTree.errorProb_le_one (μ := μ) (f := fun _ => false)
            (x := cgLiftNo hkn f)]
    _ = 1 / 3 + 𝔼 f : BitString (k + 1) → Bool,
          if ∀ i₀ : Fin (k + 1), (1 / 3 : ℝ) ≤ cgInfl i₀ f then (0 : ℝ) else 1 := by
        rw [expect_add_distrib, Fintype.expect_const]
    _ ≤ 1 / 3 + 2 / 15 := by linarith [cg_expect_bad_no_le hk]
    _ = 7 / 15 := by norm_num

private theorem cg_exists_det_tree_loss_le {n k : ℕ} (hkn : k + 1 ≤ n) (hk : 7 ≤ k)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomp : ∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool,
      (∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    ∃ t : DecisionTree (BitString n) Bool, t.depth ≤ μ.depth ∧ cgLoss hkn t ≤ 4 / 5 := by
  have hmean : (μ.weights.sum fun t w => w * cgLoss hkn t) ≤ 4 / 5 := by
    have hsplit : (μ.weights.sum fun t w => w * cgLoss hkn t) =
        (μ.weights.sum fun t w => w * 𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
          if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0) +
        (μ.weights.sum fun t w => w * 𝔼 f : BitString (k + 1) → Bool,
          if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0) := by
      simp only [cgLoss, mul_add, Finsupp.sum, sum_add_distrib]
    linarith [cg_yes_loss_le hkn μ hcomp, cg_no_loss_le hkn hk μ hsound]
  obtain ⟨t, ht_supp, ht_loss⟩ :=
    Convexity.StdSimplex.exists_mem_support_le_sum_mul μ (cgLoss hkn)
  exact ⟨t, RandomizedDecisionTree.depth_le_depth ht_supp, ht_loss.trans hmean⟩

private def cgQproj {n k : ℕ} (hkn : k + 1 ≤ n) (t : DecisionTree (BitString n) Bool)
    (f : BitString (k + 1) → Bool) : Finset (BitString (k + 1)) :=
  (t.queries (cgLiftNo hkn f)).image (cgProj hkn)

private def cgBadDirs {n k : ℕ} (hkn : k + 1 ≤ n) (t : DecisionTree (BitString n) Bool)
    (f : BitString (k + 1) → Bool) : Finset (Fin (k + 1)) :=
  univ.filter fun i => ∃ u ∈ cgQproj hkn t f, ∃ v ∈ cgQproj hkn t f,
    u ≠ v ∧ ∀ j : Fin (k + 1), j ≠ i → u j = v j

private theorem cg_double_count_lhs {n k : ℕ} (hkn : k + 1 ≤ n)
    (t : DecisionTree (BitString n) Bool) (i : Fin (k + 1)) :
    let Good : Finset (BitString (k + 1) → Bool) :=
      univ.filter fun f => t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f
    (#Good : ℝ) * (2 : ℝ) ^ (2 ^ k) =
      ∑ f ∈ Good, ∑ g : BitString k → Bool,
        if ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u then
          (2 : ℝ) ^ #(cgQproj hkn t f)
        else 0 := by
  classical
  intro Good
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  symm
  have hi_not : i ∉ cgBadDirs hkn t f := (mem_filter.1 hf).2.2
  have hinj : ((cgQproj hkn t f : Set (BitString (k + 1)))).InjOn (cgDrop i) := by
    intro u hu v hv huv
    by_contra hne
    apply hi_not
    refine mem_filter.2 ⟨mem_univ _, u, hu, v, hv, hne, fun j hj => ?_⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun huv l
  let A : Finset (BitString k) := (cgQproj hkn t f).image (cgDrop i)
  have hAcard : #A = #(cgQproj hkn t f) := card_image_of_injOn hinj
  have hAle : #A ≤ 2 ^ k := (card_le_univ A).trans_eq (by simp)
  let val : BitString k → Bool := fun z =>
    if h : ∃ u ∈ cgQproj hkn t f, cgDrop i u = z then f h.choose else false
  have hiff (g : BitString k → Bool) :
      (∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u) ↔ ∀ z ∈ A, g z = val z := by
    constructor
    · intro hg z hz
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
      have hex : ∃ u' ∈ cgQproj hkn t f, cgDrop i u' = cgDrop i u := ⟨u, hu, rfl⟩
      dsimp only [val]
      simp only [hex, ↓reduceDIte]
      rw [hinj hex.choose_spec.1 hu hex.choose_spec.2, hg u hu]
    · intro hg u hu
      have hex : ∃ u' ∈ cgQproj hkn t f, cgDrop i u' = cgDrop i u := ⟨u, hu, rfl⟩
      have hval := hg (cgDrop i u) (mem_image.2 ⟨u, hu, rfl⟩)
      dsimp only [val] at hval
      simp only [hex, ↓reduceDIte] at hval
      rwa [hinj hex.choose_spec.1 hu hex.choose_spec.2] at hval
  have hsum_g :
      (∑ g : BitString k → Bool,
        if ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u then (2 : ℝ) ^ #(cgQproj hkn t f) else 0) =
      (#{g : BitString k → Bool | ∀ z ∈ A, g z = val z} : ℝ) * (2 : ℝ) ^ #(cgQproj hkn t f) := by
    simp only [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [hsum_g, card_agree_on A val, hAcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
    Nat.sub_add_cancel (hAcard ▸ hAle)]

private theorem cg_double_count_rhs_step {n k : ℕ} (hkn : k + 1 ≤ n)
    (t : DecisionTree (BitString n) Bool) (i : Fin (k + 1)) (g : BitString k → Bool) :
    let Good : Finset (BitString (k + 1) → Bool) :=
      univ.filter fun f => t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f
    (∑ f ∈ Good,
      if ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u then (2 : ℝ) ^ #(cgQproj hkn t f) else 0) ≤
      if t.eval (cgLiftYes hkn i g) = false then (2 : ℝ) ^ (2 ^ (k + 1)) else 0 := by
  classical
  intro Good
  by_cases hg : t.eval (cgLiftYes hkn i g) = false
  · simp only [hg, ↓reduceIte]
    let Qg : Finset (BitString (k + 1)) := (t.queries (cgLiftYes hkn i g)).image (cgProj hkn)
    have hQgle : #Qg ≤ 2 ^ (k + 1) := (card_le_univ Qg).trans_eq (by simp)
    have hpt (f : BitString (k + 1) → Bool) :
        (if ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u then (2 : ℝ) ^ #(cgQproj hkn t f) else 0) ≤
          if ∀ u ∈ Qg, f u = g (cgDrop i u) then (2 : ℝ) ^ #Qg else 0 := by
      by_cases h1 : ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u
      · have hagree : ∀ x ∈ t.queries (cgLiftNo hkn f), cgLiftYes hkn i g x = cgLiftNo hkn f x :=
          fun x hx => h1 (cgProj hkn x) (mem_image.2 ⟨x, hx, rfl⟩)
        have hqeq : t.queries (cgLiftYes hkn i g) = t.queries (cgLiftNo hkn f) :=
          t.queries_eq_of_forall_mem_queries hagree
        have hQeq : Qg = cgQproj hkn t f := by dsimp only [Qg, cgQproj]; rw [hqeq]
        have h2 : ∀ u ∈ Qg, f u = g (cgDrop i u) := fun u hu => (h1 u (hQeq ▸ hu)).symm
        rw [ite_eq_left h1, ite_eq_left h2, hQeq]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> positivity
    calc _ ≤ ∑ f : BitString (k + 1) → Bool,
            if ∀ u ∈ Qg, f u = g (cgDrop i u) then (2 : ℝ) ^ #Qg else 0 :=
          (sum_le_sum fun f _ => hpt f).trans
            (sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity)
      _ = (#{f : BitString (k + 1) → Bool | ∀ u ∈ Qg, f u = g (cgDrop i u)} : ℝ) *
            (2 : ℝ) ^ #Qg := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (2 ^ (k + 1)) := by
          rw [card_agree_on Qg (fun u => g (cgDrop i u)), Nat.cast_pow, Nat.cast_ofNat,
            ← pow_add, Nat.sub_add_cancel hQgle]
  · simp only [hg]
    refine le_of_eq (sum_eq_zero fun f hf => ite_eq_right fun h1 => ?_)
    have hagree : ∀ x ∈ t.queries (cgLiftNo hkn f), cgLiftYes hkn i g x = cgLiftNo hkn f x :=
      fun x hx => h1 (cgProj hkn x) (mem_image.2 ⟨x, hx, rfl⟩)
    have hev : t.eval (cgLiftYes hkn i g) = t.eval (cgLiftNo hkn f) :=
      t.eval_eq_of_forall_mem_queries hagree
    exact hg (hev.trans (mem_filter.1 hf).2.1)

private theorem cg_double_count_expect_le {n k : ℕ} (hkn : k + 1 ≤ n)
    (t : DecisionTree (BitString n) Bool) (i : Fin (k + 1)) :
    (𝔼 f : BitString (k + 1) → Bool,
      if t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f then (1 : ℝ) else 0) ≤
    𝔼 g : BitString k → Bool, if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0 := by
  classical
  let Good : Finset (BitString (k + 1) → Bool) :=
    univ.filter fun f => t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f
  let YesFalse : Finset (BitString k → Bool) :=
    univ.filter fun g => t.eval (cgLiftYes hkn i g) = false
  have hRHS :
      (∑ f ∈ Good, ∑ g : BitString k → Bool,
        if ∀ u ∈ cgQproj hkn t f, g (cgDrop i u) = f u then (2 : ℝ) ^ #(cgQproj hkn t f) else 0) ≤
      (#YesFalse : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1)) := by
    rw [sum_comm]
    calc _ ≤ ∑ g : BitString k → Bool,
            if t.eval (cgLiftYes hkn i g) = false then (2 : ℝ) ^ (2 ^ (k + 1)) else 0 :=
          sum_le_sum fun g _ => cg_double_count_rhs_step hkn t i g
      _ = (#YesFalse : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hineq := (cg_double_count_lhs hkn t i).trans_le hRHS
  have hcard1 : (Fintype.card (BitString (k + 1) → Bool) : ℝ) = (2 : ℝ) ^ (2 ^ (k + 1)) := by simp
  have hcard2 : (Fintype.card (BitString k → Bool) : ℝ) = (2 : ℝ) ^ (2 ^ k) := by simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hcard1, hcard2,
    ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact hineq

private theorem cg_avg_double_count_le {n k d : ℕ} (hkn : k + 1 ≤ n)
    (t : DecisionTree (BitString n) Bool) (ht_depth : t.depth ≤ d) :
    (1 - (d : ℝ) / (k + 1 : ℝ)) *
      (𝔼 f : BitString (k + 1) → Bool, if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0) ≤
    𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
      if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0 := by
  classical
  have hbadDirs_card (f : BitString (k + 1) → Bool) : #(cgBadDirs hkn t f) ≤ d := by
    have hQle : #(cgQproj hkn t f) ≤ d :=
      card_image_le.trans ((t.card_queries_le_depth _).trans ht_depth)
    exact (card_edgeDirs_le (#(cgQproj hkn t f)) (cgQproj hkn t f) le_rfl).trans (by omega)
  calc (1 - (d : ℝ) / (k + 1 : ℝ)) *
        (𝔼 f : BitString (k + 1) → Bool, if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0)
      = 𝔼 f : BitString (k + 1) → Bool,
          (1 - (d : ℝ) / (k + 1 : ℝ)) * (if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0) :=
        mul_expect _ _ _
    _ ≤ 𝔼 f : BitString (k + 1) → Bool, 𝔼 i : Fin (k + 1),
          if t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f then (1 : ℝ) else 0 := by
        refine expect_le_expect fun f _ => ?_
        by_cases hf : t.eval (cgLiftNo hkn f) = false
        · simp only [hf, ↓reduceIte, mul_one, true_and]
          have hcard_compl : (𝔼 i : Fin (k + 1), if i ∉ cgBadDirs hkn t f then (1 : ℝ) else 0) =
              1 - (#(cgBadDirs hkn t f) : ℝ) / (k + 1 : ℝ) := by
            have hpt (i : Fin (k + 1)) : (if i ∉ cgBadDirs hkn t f then (1 : ℝ) else 0) =
                1 - if i ∈ cgBadDirs hkn t f then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            simp only [hpt, expect_sub_distrib, Fintype.expect_const]
            rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_filter,
              filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
              Nat.cast_add, Nat.cast_one]
          rw [hcard_compl]
          have hbd : (#(cgBadDirs hkn t f) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbadDirs_card f
          linarith [div_le_div_of_nonneg_right hbd (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]
        · simp [hf]
    _ = 𝔼 i : Fin (k + 1), 𝔼 f : BitString (k + 1) → Bool,
          if t.eval (cgLiftNo hkn f) = false ∧ i ∉ cgBadDirs hkn t f then (1 : ℝ) else 0 :=
        expect_comm _ _ _
    _ ≤ 𝔼 i : Fin (k + 1), 𝔼 g : BitString k → Bool,
          if t.eval (cgLiftYes hkn i g) = false then (1 : ℝ) else 0 :=
        expect_le_expect fun i _ => cg_double_count_expect_le hkn t i

private theorem chocklerGutfreund_two_sided_lower {n k : ℕ} (hkn : k + 1 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomp : ∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool,
      (∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    k + 1 ≤ 7 * μ.depth := by
  have hdepth_pos := cg_depth_pos hkn μ hcomp hsound
  by_cases hk7 : k < 7
  · omega
  obtain ⟨t, ht_depth, ht_loss⟩ := cg_exists_det_tree_loss_le hkn (by omega) μ hcomp hsound
  have havg_double := cg_avg_double_count_le hkn t ht_depth
  have hno_compl :
      (𝔼 f : BitString (k + 1) → Bool, if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0) =
        1 - 𝔼 f : BitString (k + 1) → Bool,
          if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0 := by
    have hpt (f : BitString (k + 1) → Bool) :
        (if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0) =
          1 - if t.eval (cgLiftNo hkn f) = true then (1 : ℝ) else 0 := by
      cases t.eval (cgLiftNo hkn f) <;> norm_num
    simp only [hpt, expect_sub_distrib, Fintype.expect_const]
  have hp_le1 :
      (𝔼 f : BitString (k + 1) → Bool,
        if t.eval (cgLiftNo hkn f) = false then (1 : ℝ) else 0) ≤ 1 :=
    (expect_le_expect fun _ _ => by split_ifs <;> norm_num).trans_eq (Fintype.expect_const (1 : ℝ))
  have hd_div_ge : (1 / 5 : ℝ) ≤ (μ.depth : ℝ) / (k + 1 : ℝ) := by
    have hnonneg : 0 ≤ (μ.depth : ℝ) / (k + 1 : ℝ) := by positivity
    dsimp only [cgLoss] at ht_loss
    nlinarith
  have h5 : (k + 1 : ℝ) ≤ 5 * (μ.depth : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hd_div_ge
    linarith
  have h5nat : k + 1 ≤ 5 * μ.depth := by exact_mod_cast h5
  omega

/-- **Chockler–Gutfreund one-sided and two-sided adaptive `k`-junta query lower bounds**
[ChocklerGutfreund2004] [Yao1977]. -/
theorem chocklerGutfreund_adaptive_lower {n k : ℕ} (hkn : k + 1 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool) :
    ((∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g = 0) →
      (∀ f : BitString n → Bool,
        (∀ g, IsJunta k g → (1 / 2 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
        0 < μ.errorProb (fun _ => true) f) →
      k + 1 ≤ μ.depth) ∧
    ((∀ g : BitString n → Bool, IsJunta k g → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
      (∀ f : BitString n → Bool,
        (∀ g, IsJunta k g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ n) →
        μ.errorProb (fun _ => false) f ≤ 1 / 3) →
      k + 1 ≤ 7 * μ.depth) :=
  ⟨chocklerGutfreund_one_sided_lower hkn μ, chocklerGutfreund_two_sided_lower hkn μ⟩

end ChocklerGutfreund

/-! ### Self-corrected `O(1 / ε)` dictatorship testing -/

section DictatorTesting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dictatorship predicate on `(ι → Bool) → Bool`. -/
@[expose] def IsBoolDictator (f : (ι → Bool) → Bool) : Prop := ∃ i : ι, f = fun x => x i

/-- **8-query self-corrected `O(1 / ε)` one-sided non-adaptive dictatorship tester**
[BellareGoldreichSudan1998] [ParnasRonSamorodnitsky2002]. -/
@[expose] def dictatorTest (ι : Type*) :
    PCP.LocalTest (ι → Bool)
      ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) (Fin 8) Bool where
  query := fun (x, y, u, v, w) =>
    ![x, y, x + y, u, v, (fun i => u i && v i) + w, (fun _ => true) + w, w]
  Accepts _ a :=
    ((a 0 ^^ a 1) = a 2) ∧ ((a 3 && a 4) = (a 5 ^^ a 7)) ∧ ((a 6 ^^ a 7) = true)

instance instDecidableAcceptsDictatorTest (ι : Type*)
    (seed : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool))
    (a : Fin 8 → Bool) :
    Decidable ((dictatorTest ι).Accepts seed a) :=
  inferInstanceAs
    (Decidable (((a 0 ^^ a 1) = a 2) ∧ ((a 3 && a 4) = (a 5 ^^ a 7)) ∧ ((a 6 ^^ a 7) = true)))

/-- For any fixed residual bits `(a, b, c)`, at least `6` of the `16` choices of
`(u₁, u₂, v₁, v₂) ∈ Bool⁴` violate the AND-homomorphism identity on two coordinates. -/
private theorem six_le_card_and_disagree (a b c : Bool) :
    6 ≤ #{p : Bool × Bool × Bool × Bool |
      let (u₁, u₂, v₁, v₂) := p
      ((u₁ ^^ u₂ ^^ a) && (v₁ ^^ v₂ ^^ b)) ≠ ((u₁ && v₁) ^^ (u₂ && v₂) ^^ c)} := by
  revert a b c
  decide

/-- Split `ι → Bool` at two distinct coordinates `i ≠ j`. -/
private def splitTwoCoords (i j : ι) (hij : i ≠ j) :
    (ι → Bool) ≃ (Bool × Bool) × ({l : ι // l ≠ i ∧ l ≠ j} → Bool) where
  toFun x := ((x i, x j), fun l => x l.val)
  invFun p l :=
    if hl1 : l = i then p.1.1
    else if hl2 : l = j then p.1.2
    else p.2 ⟨l, hl1, hl2⟩
  left_inv x := funext fun l => by
    by_cases h1 : l = i
    · subst h1; simp
    · by_cases h2 : l = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext
    (Prod.ext (by simp) (by simp [hij.symm]))
    (funext fun ⟨_, h1, h2⟩ => by simp [h1, h2])

private theorem three_eighths_le_expect_bool4_and_ne (a b c : Bool) :
    (3 / 8 : ℝ) ≤
      𝔼 p₁ : Bool × Bool, 𝔼 p₂ : Bool × Bool,
        if ((p₁.1 ^^ p₁.2 ^^ a) && (p₂.1 ^^ p₂.2 ^^ b)) ≠
            ((p₁.1 && p₂.1) ^^ (p₁.2 && p₂.2) ^^ c) then (1 : ℝ) else 0 := by
  let e4 : (Bool × Bool) × (Bool × Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      invFun := fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← Fintype.expect_prod_type
      (f := fun p : (Bool × Bool) × (Bool × Bool) =>
        if ((p.1.1 ^^ p.1.2 ^^ a) && (p.2.1 ^^ p.2.2 ^^ b)) ≠
          ((p.1.1 && p.2.1) ^^ (p.1.2 && p.2.2) ^^ c) then (1 : ℝ) else 0),
    Fintype.expect_equiv e4
      (fun p : (Bool × Bool) × (Bool × Bool) =>
        if ((p.1.1 ^^ p.1.2 ^^ a) && (p.2.1 ^^ p.2.2 ^^ b)) ≠
          ((p.1.1 && p.2.1) ^^ (p.1.2 && p.2.2) ^^ c) then (1 : ℝ) else 0)
      (fun q => if ((q.1 ^^ q.2.1 ^^ a) && (q.2.2.1 ^^ q.2.2.2 ^^ b)) ≠
          ((q.1 && q.2.2.1) ^^ (q.2.1 && q.2.2.2) ^^ c) then (1 : ℝ) else 0)
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl,
    Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hcard16 : (Fintype.card (Bool × Bool × Bool × Bool) : ℝ) = 16 := by norm_num
  rw [hcard16]
  have h6 : (6 : ℝ) ≤
      (#{p : Bool × Bool × Bool × Bool |
        let (u₁, u₂, v₁, v₂) := p
        ((u₁ ^^ u₂ ^^ a) && (v₁ ^^ v₂ ^^ b)) ≠ ((u₁ && v₁) ^^ (u₂ && v₂) ^^ c)} : ℝ) := by
    exact_mod_cast six_le_card_and_disagree a b c
  linarith

/-- A parity on `#S ≥ 2` coordinates violates `χ u && χ v = χ (u && v)` with probability
`≥ 3 / 8`. -/
private theorem three_eighths_le_expect_parityOn_and_ne {S : Finset ι} (hS : 2 ≤ #S) :
    (3 / 8 : ℝ) ≤
      𝔼 u : ι → Bool, 𝔼 v : ι → Bool,
        if (parityOn S u && parityOn S v) ≠ parityOn S (fun l => u l && v l)
          then (1 : ℝ) else 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < #S)
  let R : Finset ι := (S.erase i).erase j
  have hiR : i ∉ R := fun h => notMem_erase i S (mem_of_mem_erase h)
  have hjR : j ∉ R := notMem_erase j _
  have hS_eq : S = insert i (insert j R) := by
    rw [insert_erase (mem_erase.2 ⟨hij.symm, hj⟩), insert_erase hi]
  have hpar (x : ι → Bool) : parityOn S x = (x i ^^ x j ^^ parityOn R x) := by
    rw [hS_eq, parityOn_insert (by simp [hij, hiR]), parityOn_insert hjR, Bool.xor_assoc]
  let e := splitTwoCoords i j hij
  have hrest_eq (x : ι → Bool) {l : ι} (hl : l ∈ R) :
      x l = e.symm ((false, false), (e x).2) l := by
    have hli : l ≠ i := fun h => hiR (h ▸ hl)
    have hlj : l ≠ j := fun h => hjR (h ▸ hl)
    simp [e, splitTwoCoords, hli, hlj]
  have hparR (x : ι → Bool) :
      parityOn R x = parityOn R (e.symm ((false, false), (e x).2)) :=
    parityOn_congr fun l hl => hrest_eq x hl
  have hparR_and (u v : ι → Bool) :
      parityOn R (fun l => u l && v l) =
        parityOn R (fun l => e.symm ((false, false), (e u).2) l &&
          e.symm ((false, false), (e v).2) l) :=
    parityOn_congr fun l hl => by rw [hrest_eq u hl, hrest_eq v hl]
  let Rest := {l : ι // l ≠ i ∧ l ≠ j} → Bool
  let G (p q : (Bool × Bool) × Rest) : ℝ :=
    if (((p.1.1 ^^ p.1.2 ^^ parityOn R (e.symm ((false, false), p.2))) &&
         (q.1.1 ^^ q.1.2 ^^ parityOn R (e.symm ((false, false), q.2)))) ≠
        ((p.1.1 && q.1.1) ^^ (p.1.2 && q.1.2) ^^
         parityOn R (fun l => e.symm ((false, false), p.2) l &&
           e.symm ((false, false), q.2) l))) then (1 : ℝ) else 0
  have hev (u v : ι → Bool) :
      (if (parityOn S u && parityOn S v) ≠ parityOn S (fun l => u l && v l) then (1 : ℝ) else 0) =
        G (e u) (e v) := by
    dsimp only [G]
    rw [hpar u, hpar v, hpar (fun l => u l && v l), hparR u, hparR v, hparR_and u v]
    rfl
  rw [Fintype.expect_equiv e _ (fun p => 𝔼 q : (Bool × Bool) × Rest, G p q)
      fun u => Fintype.expect_equiv e _ (fun q => G (e u) q) fun v => hev u v,
    Fintype.expect_prod_type]
  have hinner_prod (b₁ : Bool × Bool) (ru : Rest) :
      (𝔼 q : (Bool × Bool) × Rest, G (b₁, ru) q) =
        𝔼 b₂ : Bool × Bool, 𝔼 rv : Rest, G (b₁, ru) (b₂, rv) :=
    Fintype.expect_prod_type (fun q => G (b₁, ru) q)
  simp only [hinner_prod]
  rw [expect_comm (t := (univ : Finset Rest))]
  refine (le_of_eq (Fintype.expect_const (ι := Rest) (3 / 8 : ℝ)).symm).trans
    (expect_le_expect fun ru _ => ?_)
  have hswap_inner (b₁ : Bool × Bool) :
      (𝔼 b₂ : Bool × Bool, 𝔼 rv : Rest, G (b₁, ru) (b₂, rv)) =
        𝔼 rv : Rest, 𝔼 b₂ : Bool × Bool, G (b₁, ru) (b₂, rv) :=
    expect_comm _ _ _
  simp only [hswap_inner]
  rw [expect_comm (s := (univ : Finset (Bool × Bool))) (t := (univ : Finset Rest))]
  refine (le_of_eq (Fintype.expect_const (ι := Rest) (3 / 8 : ℝ)).symm).trans
    (expect_le_expect fun rv _ => ?_)
  dsimp only [G]
  exact three_eighths_le_expect_bool4_and_ne _ _ _

private theorem dictatorTest_acceptProb_le_expect_of_imp (f : (ι → Bool) → Bool)
    (Q : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) → Prop)
    [∀ x y u v w, Decidable (Q x y u v w)]
    (himp : ∀ x y u v w, (dictatorTest ι).Passes f (x, y, u, v, w) → Q x y u v w) :
    (dictatorTest ι).acceptProb f ≤
      𝔼 x, 𝔼 y, 𝔼 u, 𝔼 v, 𝔼 w, if Q x y u v w then (1 : ℝ) else 0 := by
  rw [PCP.LocalTest.acceptProb]
  simp only [Fintype.expect_prod_type]
  refine expect_le_expect fun x _ => expect_le_expect fun y _ => expect_le_expect fun u _ =>
    expect_le_expect fun v _ => expect_le_expect fun w _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (himp x y u v w h1)).elim
  · norm_num
  · exact le_rfl

private theorem dictatorTest_reject_of_empty_parity (f : (ι → Bool) → Bool) :
    1 - 2 * ((hammingDist f (parityOn ∅) : ℝ) / 2 ^ Fintype.card ι) ≤
      1 - (dictatorTest ι).acceptProb f := by
  set δ : ℝ := (hammingDist f (parityOn ∅) : ℝ) / 2 ^ Fintype.card ι
  have hδ_eq : δ = 𝔼 z : ι → Bool, if f z ≠ false then (1 : ℝ) else 0 := by
    simpa only [parityOn_empty] using hammingDist_div_two_pow_eq_expect f (parityOn ∅)
  have hp_le : (dictatorTest ι).acceptProb f ≤
      𝔼 w : ι → Bool, if (f ((fun _ => true) + w) ^^ f w) = true then (1 : ℝ) else 0 := by
    have h := dictatorTest_acceptProb_le_expect_of_imp f
      (fun _ _ _ _ w => (f ((fun _ => true) + w) ^^ f w) = true) fun _ _ _ _ _ h => h.2.2
    simpa only [Fintype.expect_const] using h
  have hfail :
      (𝔼 w : ι → Bool, if (f ((fun _ => true) + w) ^^ f w) = true then (1 : ℝ) else 0) ≤ 2 * δ := by
    have hpt (w : ι → Bool) :
        (if (f ((fun _ => true) + w) ^^ f w) = true then (1 : ℝ) else 0) ≤
          (if f ((fun _ => true) + w) ≠ false then (1 : ℝ) else 0) +
            (if f w ≠ false then (1 : ℝ) else 0) := by
      cases f ((fun _ => true) + w) <;> cases f w <;> norm_num
    have hshift :
        (𝔼 w : ι → Bool, if f ((fun _ => true) + w) ≠ false then (1 : ℝ) else 0) = δ := by
      rw [Fintype.expect_add_left (fun z => if f z ≠ false then (1 : ℝ) else 0) (fun _ => true),
        hδ_eq]
    calc _ ≤ 𝔼 w : ι → Bool, ((if f ((fun _ => true) + w) ≠ false then (1 : ℝ) else 0) +
            (if f w ≠ false then (1 : ℝ) else 0)) := expect_le_expect fun w _ => hpt w
      _ = 2 * δ := by rw [expect_add_distrib, hshift, ← hδ_eq]; ring
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem dictatorTest_and_pt_bound (f : (ι → Bool) → Bool) (S : Finset ι)
    (u v w : ι → Bool) :
    (if (parityOn S u && parityOn S v) ≠ parityOn S (fun l => u l && v l) then (1 : ℝ) else 0) ≤
      (1 - if (f u && f v) = (f ((fun l => u l && v l) + w) ^^ f w) then (1 : ℝ) else 0) +
        (if f u ≠ parityOn S u then (1 : ℝ) else 0) +
        (if f v ≠ parityOn S v then (1 : ℝ) else 0) +
        (if f ((fun l => u l && v l) + w) ≠ parityOn S ((fun l => u l && v l) + w)
          then (1 : ℝ) else 0) +
        (if f w ≠ parityOn S w then (1 : ℝ) else 0) := by
  by_cases hu : f u = parityOn S u
  · by_cases hv : f v = parityOn S v
    · by_cases huw : f ((fun l => u l && v l) + w) = parityOn S ((fun l => u l && v l) + w)
      · by_cases hw : f w = parityOn S w
        · have hxor :
              (f ((fun l => u l && v l) + w) ^^ f w) = parityOn S (fun l => u l && v l) := by
            rw [huw, hw, parityOn_add, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          rw [hu, hv, hxor]
          simp only [huw, hw, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          by_cases he : (parityOn S u && parityOn S v) = parityOn S (fun l => u l && v l) <;>
            simp [he]
        · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [huw, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num

private theorem dictatorTest_reject_of_large_parity (f : (ι → Bool) → Bool) {S : Finset ι}
    (hS : 2 ≤ #S) :
    (3 / 8 : ℝ) ≤ (1 - (dictatorTest ι).acceptProb f) +
      4 * ((hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι) := by
  set δ : ℝ := (hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι
  have hδ_eq : δ = 𝔼 z : ι → Bool, if f z ≠ parityOn S z then (1 : ℝ) else 0 :=
    hammingDist_div_two_pow_eq_expect f (parityOn S)
  have hp_le : (dictatorTest ι).acceptProb f ≤
      𝔼 u : ι → Bool, 𝔼 v : ι → Bool, 𝔼 w : ι → Bool,
        if (f u && f v) = (f ((fun l => u l && v l) + w) ^^ f w) then (1 : ℝ) else 0 := by
    have h := dictatorTest_acceptProb_le_expect_of_imp f
      (fun _ _ u v w => (f u && f v) = (f ((fun l => u l && v l) + w) ^^ f w))
      fun _ _ _ _ _ h => h.2.1
    simpa only [Fintype.expect_const] using h
  have hshift (u v : ι → Bool) :
      (𝔼 w : ι → Bool,
        if f ((fun l => u l && v l) + w) ≠ parityOn S ((fun l => u l && v l) + w)
          then (1 : ℝ) else 0) = δ := by
    rw [Fintype.expect_add_left (fun z => if f z ≠ parityOn S z then (1 : ℝ) else 0), hδ_eq]
  calc (3 / 8 : ℝ)
      ≤ 𝔼 u : ι → Bool, 𝔼 v : ι → Bool,
          if (parityOn S u && parityOn S v) ≠ parityOn S (fun l => u l && v l)
            then (1 : ℝ) else 0 := three_eighths_le_expect_parityOn_and_ne hS
    _ = 𝔼 u : ι → Bool, 𝔼 v : ι → Bool, 𝔼 _w : ι → Bool,
          if (parityOn S u && parityOn S v) ≠ parityOn S (fun l => u l && v l)
            then (1 : ℝ) else 0 := by simp
    _ ≤ 𝔼 u : ι → Bool, 𝔼 v : ι → Bool, 𝔼 w : ι → Bool,
          ((1 - if (f u && f v) = (f ((fun l => u l && v l) + w) ^^ f w) then (1 : ℝ) else 0) +
            (if f u ≠ parityOn S u then (1 : ℝ) else 0) +
            (if f v ≠ parityOn S v then (1 : ℝ) else 0) +
            (if f ((fun l => u l && v l) + w) ≠ parityOn S ((fun l => u l && v l) + w)
              then (1 : ℝ) else 0) +
            (if f w ≠ parityOn S w then (1 : ℝ) else 0)) :=
        expect_le_expect fun u _ => expect_le_expect fun v _ => expect_le_expect fun w _ =>
          dictatorTest_and_pt_bound f S u v w
    _ = (1 - 𝔼 u : ι → Bool, 𝔼 v : ι → Bool, 𝔼 w : ι → Bool,
          if (f u && f v) = (f ((fun l => u l && v l) + w) ^^ f w) then (1 : ℝ) else 0) +
        4 * δ := by
        simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, hshift, ← hδ_eq]
        ring
    _ ≤ (1 - (dictatorTest ι).acceptProb f) + 4 * δ := by linarith

/-- One-trial rejection lower bound `ε / 16 ≤ 1 - (dictatorTest ι).acceptProb f`. -/
private theorem dictatorTest_one_trial_reject {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfar : ∀ g : (ι → Bool) → Bool, IsBoolDictator g →
      ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι) :
    ε / 16 ≤ 1 - (dictatorTest ι).acceptProb f := by
  set p : ℝ := (dictatorTest ι).acceptProb f
  set η : ℝ := 1 - p
  have hblr_le : p ≤ blrAcceptance f := by
    have h := dictatorTest_acceptProb_le_expect_of_imp f
      (fun x y _ _ _ => (f x ^^ f y) = f (x + y)) fun _ _ _ _ _ h => h.1
    rw [blrAcceptance]
    simpa only [Fintype.expect_const] using h
  obtain ⟨S, hSdist⟩ := exists_hammingDist_parityOn_le_of_le_blrAcceptance
    (show 1 - η ≤ blrAcceptance f by dsimp only [η]; linarith)
  rcases Nat.lt_trichotomy #S 1 with hS0 | hS1 | hS2
  · have hSemp : S = ∅ := card_eq_zero.1 (by omega)
    rw [hSemp] at hSdist
    linarith [dictatorTest_reject_of_empty_parity f]
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hS1
    have hε_le := hfar (parityOn {i}) ⟨i, funext fun x => parityOn_singleton i x⟩
    linarith
  · linarith [dictatorTest_reject_of_large_parity f (by omega : 2 ≤ #S)]

omit [Fintype ι] in
private theorem parityOn_indicator_eq_true {S : Finset ι} {i : ι} (hi : i ∈ S) :
    parityOn S (fun l => decide (l = i)) = true := by
  rw [parityOn_eq_sum, sum_eq_single i]
  · simp
  · intro l _ hli; simp [hli]; rfl
  · intro hni; exact (hni hi).elim

omit [Fintype ι] [DecidableEq ι] in
private theorem isBoolDictator_iff_add_and_top [Finite ι] (f : (ι → Bool) → Bool) :
    IsBoolDictator f ↔
      (∀ x y, f (x + y) = (f x ^^ f y)) ∧
      (∀ x y, f (fun i => x i && y i) = (f x && f y)) ∧ f (fun _ => true) = true := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · rintro ⟨hadd, hand, htop⟩
    obtain ⟨S, rfl⟩ := exists_eq_parityOn_iff.2 hadd
    have hSne : S.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      simp [parityOn_empty] at htop
    have hcard1 : #S = 1 := by
      by_contra hne1
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by have := card_pos.2 hSne; omega : 1 < #S)
      let x : ι → Bool := fun l => decide (l = i)
      let y : ι → Bool := fun l => decide (l = j)
      have hxy0 : (fun l => x l && y l) = fun _ => false := by
        funext l
        by_cases h1 : l = i
        · subst h1; simp [x, y, hij]
        · simp [x, h1]
      have hcontra := hand x y
      rw [hxy0, parityOn_indicator_eq_true hi, parityOn_indicator_eq_true hj,
        parityOn_eq_sum] at hcontra
      have hsum0 : (∑ _l ∈ S, false) = false := sum_const_zero
      simp [hsum0] at hcontra
    obtain ⟨i, rfl⟩ := card_eq_one.1 hcard1
    exact ⟨i, funext fun x => parityOn_singleton i x⟩

private theorem acceptProb_repeatAll_dictatorTest_of_dictator (k : ℕ) {g : (ι → Bool) → Bool}
    (hg : IsBoolDictator g) : ((dictatorTest ι).repeatAll k).acceptProb g = 1 := by
  obtain ⟨i, rfl⟩ := hg
  rw [PCP.LocalTest.acceptProb_repeatAll]
  have h1 : (dictatorTest ι).acceptProb (fun x => x i) = 1 := by
    rw [PCP.LocalTest.acceptProb_eq_one_iff]
    rintro ⟨x, y, u, v, w⟩
    change ((x i ^^ y i) = (x + y) i) ∧ ((u i && v i) = (((u i && v i) ^^ w i) ^^ w i)) ∧
      (((true ^^ w i) ^^ w i) = true)
    refine ⟨rfl, ?_, ?_⟩ <;> simp
  rw [h1, one_pow]

/-- Exact dictator characterization and `O(1 / ε)` soundness of `dictatorTest ι` (all `|ι| ≥ 0`)
[BellareGoldreichSudan1998] [ParnasRonSamorodnitsky2002] [BlumLubyRubinfeld1993]. -/
theorem dictatorTest_char_and_sound (k : ℕ) :
    (∀ f : (ι → Bool) → Bool, IsBoolDictator f ↔
      (∀ x y, f (x + y) = (f x ^^ f y)) ∧
      (∀ x y, f (fun i => x i && y i) = (f x && f y)) ∧ f (fun _ => true) = true) ∧
    (∀ g : (ι → Bool) → Bool, IsBoolDictator g →
      ((dictatorTest ι).repeatAll k).acceptProb g = 1) ∧
    (∀ f : (ι → Bool) → Bool, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ g : (ι → Bool) → Bool, IsBoolDictator g →
        ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι) →
      64 ≤ ε * (k : ℝ) → ((dictatorTest ι).repeatAll k).acceptProb f ≤ 1 / 3) := by
  refine ⟨isBoolDictator_iff_add_and_top, fun _ hg =>
    acceptProb_repeatAll_dictatorTest_of_dictator k hg, fun f ε hε0 hε1 hfar hk => ?_⟩
  rw [PCP.LocalTest.acceptProb_repeatAll]
  have hrej := dictatorTest_one_trial_reject hε0 hε1 hfar
  have hp_nn : 0 ≤ (dictatorTest ι).acceptProb f :=
    expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (dictatorTest ι).acceptProb f ^ k
      ≤ (1 - ε / 16) ^ k := pow_le_pow_left₀ hp_nn (by linarith) k
    _ ≤ 1 / (1 + (k : ℝ) * (ε / 16)) :=
        Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (by linarith) k
    _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)

end DictatorTesting

end Cslib.BitString
