/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.SocialChoice.RandomSocialChoice
public import CslibFrontier.GameTheory.SocialChoice.WeakGibbardSatterthwaite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Clients for weak-order Gibbard–Satterthwaite and Gibbard's 1977 theorem

This is a `module` importing the public surfaces of
`CslibFrontier.GameTheory.SocialChoice.WeakGibbardSatterthwaite` and
`CslibFrontier.GameTheory.SocialChoice.RandomSocialChoice`:

* **Weak-order Gibbard–Satterthwaite and serial dictatorship:** on `(Fin 2, Fin 3)` weak profiles,
  `serialDictatorship [0, 1] t` is strategy-proof, surjective, and dictated by voter `0`, yet on a
  concrete profile where voter `0` is indifferent between top alternatives `0` and `1`, changing
  voter `1`'s ballot switches the outcome from `0` to `1`.
* **Random dictatorship (unilateral mixture):** on `(Fin 2, Fin 3)`, the uniform mixture of
  voters `0` and `1`'s deterministic dictatorships is SD-strategy-proof and realizes a nontrivial
  unilateral mixture.
* **Uniform random pairwise comparison (duple mixture):** on `(Fin 3, Fin 3)`, the uniform mixture
  of deterministic pairwise majority rules over `{0, 1}`, `{1, 2}`, and `{0, 2}` is
  SD-strategy-proof, neither unilateral nor duple on its own (assigning probability `1/3` to all
  three alternatives on the Condorcet cycle), and explicitly built from three duple rules.
* **Non-SD-strategy-proof counterexample:** plurality with uniform tie-breaking on `(Fin 3, Fin 3)`
  fails SD-strategy-proofness: on the 3-way tie profile `(0 ≻ 1 ≻ 2, 1 ≻ 2 ≻ 0, 2 ≻ 1 ≻ 0)`,
  voter `0` increases the probability of `{0, 1}` from `2/3` to `1` by voting for `1`.
-/

@[expose] public section

namespace CslibFrontierTests.SocialChoiceGibbard

open Cslib.GameTheory Cslib.GameTheory.SocialChoice

/-! ### Score-vector rankings on `Fin 3` -/

/-- Strict ranking of `Fin 3` induced by an injective score vector (higher score ranks higher). -/
def ofScore (s : Fin 3 → ℕ) (hs : Function.Injective s) : Ranking (Fin 3) where
  Prefers x y := s y < s x
  irrefl _ := lt_irrefl _
  trans _ _ _ h1 h2 := h2.trans h1
  total x y hxy := by
    rcases lt_trichotomy (s x) (s y) with h | h | h
    · exact Or.inr h
    · exact absurd (hs h) hxy
    · exact Or.inl h

@[simp] theorem ofScore_prefers (s : Fin 3 → ℕ) (hs : Function.Injective s) {x y : Fin 3} :
    (ofScore s hs).Prefers x y ↔ s y < s x := Iff.rfl

/-- Weak ranking of `Fin 3` induced by a (possibly non-injective) score vector. -/
def ofWeakScore (s : Fin 3 → ℕ) : WeakRanking (Fin 3) where
  AtLeast x y := s y ≤ s x
  total x y := le_total (s y) (s x)
  trans _ _ _ h1 h2 := h2.trans h1

@[simp] theorem ofWeakScore_atLeast (s : Fin 3 → ℕ) {x y : Fin 3} :
    (ofWeakScore s).AtLeast x y ↔ s y ≤ s x := Iff.rfl

@[simp] theorem ofWeakScore_prefers (s : Fin 3 → ℕ) {x y : Fin 3} :
    (ofWeakScore s).Prefers x y ↔ s y < s x := Nat.not_le

/-- Concrete strict rankings on `Fin 3`. -/
def r012 : Ranking (Fin 3) := ofScore ![2, 1, 0] (by decide)
def r102 : Ranking (Fin 3) := ofScore ![1, 2, 0] (by decide)
def r120 : Ranking (Fin 3) := ofScore ![0, 2, 1] (by decide)
def r201 : Ranking (Fin 3) := ofScore ![1, 0, 2] (by decide)
def r210 : Ranking (Fin 3) := ofScore ![0, 1, 2] (by decide)

/-! ### 1. Weak-order Gibbard–Satterthwaite and 2-voter serial dictatorship -/

section WeakOrderWitness

/-- Weak-order Gibbard–Satterthwaite on `(Fin 3, Fin 3)`: every strategy-proof surjective weak
social choice function has a unique dictator. -/
example (f : WeakSocialChoiceFunction (Fin 3) (Fin 3)) (hf : f.IsStrategyProof)
    (hs : Function.Surjective f) : ∃! i, f.IsDictator i := by
  have h3 : 3 ≤ (Set.range f).encard := by
    have huniv : (Set.univ : Set (Fin 3)).encard = 3 :=
      Set.encard_eq_three.2 ⟨(0 : Fin 3), 1, 2, by decide, by decide, by decide,
        Set.ext fun x => by fin_cases x <;> simp⟩
    rw [hs.range_eq, huniv]
  exact WeakSocialChoiceFunction.existsUnique_isDictator_of_isStrategyProof hf h3

/-- Weak ranking where `0` and `1` are tied at the top strictly above `2`. -/
def topTie01 : WeakRanking (Fin 3) := ofWeakScore ![1, 1, 0]

/-- Concrete 2-voter, 3-alternative serial dictatorship `[0, 1]` with tie-breaker `r012`. -/
noncomputable def sd23 : WeakSocialChoiceFunction (Fin 2) (Fin 3) :=
  WeakSocialChoiceFunction.serialDictatorship [0, 1] r012

theorem sd23_properties :
    sd23.IsStrategyProof ∧ Function.Surjective sd23 ∧ sd23.IsDictator 0 :=
  ⟨WeakSocialChoiceFunction.isStrategyProof_serialDictatorship [0, 1] r012,
    WeakSocialChoiceFunction.surjective_serialDictatorship 0 [1] r012,
    WeakSocialChoiceFunction.isDictator_serialDictatorship 0 [1] r012⟩

/-- On an indifferent profile where voter `0` ties `0` and `1` on top and voter `1` ranks
`0 ≻ 1 ≻ 2`, `sd23` chooses `0`. -/
theorem sd23_eval_zero : sd23 ![topTie01, r012.toWeakRanking] = 0 := by
  refine ((WeakSocialChoiceFunction.lexRanking ![topTie01, r012.toWeakRanking] [0, 1]
    r012).isTop_iff_eq_top.1 fun x hx => ?_).symm
  rw [WeakSocialChoiceFunction.lexRanking_cons_prefers]
  fin_cases x
  · exact absurd rfl hx
  · right
    refine ⟨by simp [topTie01], by simp [topTie01], ?_⟩
    rw [WeakSocialChoiceFunction.lexRanking_cons_prefers]
    left
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Ranking.toWeakRanking_prefers, r012,
      ofScore_prefers]
    decide
  · left
    simp only [Matrix.cons_val_zero, topTie01, ofWeakScore_prefers]
    decide

/-- When voter `1` instead reports `1 ≻ 0 ≻ 2` while voter `0` keeps `topTie01`, `sd23` switches to
`1`, witnessing genuine dependence on voter `1` under indifference. -/
theorem sd23_eval_one : sd23 ![topTie01, r102.toWeakRanking] = 1 := by
  refine ((WeakSocialChoiceFunction.lexRanking ![topTie01, r102.toWeakRanking] [0, 1]
    r012).isTop_iff_eq_top.1 fun x hx => ?_).symm
  rw [WeakSocialChoiceFunction.lexRanking_cons_prefers]
  fin_cases x
  · right
    refine ⟨by simp [topTie01], by simp [topTie01], ?_⟩
    rw [WeakSocialChoiceFunction.lexRanking_cons_prefers]
    left
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Ranking.toWeakRanking_prefers, r102,
      ofScore_prefers]
    decide
  · exact absurd rfl hx
  · left
    simp only [Matrix.cons_val_zero, topTie01, ofWeakScore_prefers]
    decide

theorem sd23_depends_on_voter1 :
    sd23 ![topTie01, r012.toWeakRanking] ≠ sd23 ![topTie01, r102.toWeakRanking] := by
  rw [sd23_eval_zero, sd23_eval_one]
  decide

end WeakOrderWitness

/-! ### 2. Random dictatorship (uniform unilateral mixture) -/

section RandomDictatorship

noncomputable def halfWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem isMixedStrategy_halfWeights : IsMixedStrategy halfWeights := by
  rw [isMixedStrategy_iff]
  refine ⟨fun i => by fin_cases i <;> simp [halfWeights], ?_⟩
  rw [Fin.sum_univ_two]
  norm_num [halfWeights]

/-- Uniform random dictatorship on `(Fin 2, Fin 3)`. -/
noncomputable def randomDict23 : RandomSocialChoiceFunction (Fin 2) (Fin 3) :=
  RandomSocialChoiceFunction.convexComb halfWeights isMixedStrategy_halfWeights
    fun i => RandomSocialChoiceFunction.deterministic (SocialChoiceFunction.dictatorship i)

theorem isUnilateral_detDict (i : Fin 2) :
    (RandomSocialChoiceFunction.deterministic
      (SocialChoiceFunction.dictatorship (V := Fin 2) (A := Fin 3) i)).IsUnilateral :=
  ⟨i, fun P Q hPQ => by
    simp only [RandomSocialChoiceFunction.deterministic, SocialChoiceFunction.dictatorship_apply,
      hPQ]⟩

theorem isSDStrategyProof_randomDict23 : randomDict23.IsSDStrategyProof :=
  RandomSocialChoiceFunction.isSDStrategyProof_convexComb isMixedStrategy_halfWeights fun i =>
    RandomSocialChoiceFunction.isSDStrategyProof_deterministic_iff.2
      (SocialChoiceFunction.isStrategyProof_dictatorship i)

/-- Instantiating Gibbard's 1977 theorem on `randomDict23`. -/
example : randomDict23.IsMixtureOf
    {ψ | ψ.IsSDStrategyProof ∧ (ψ.IsUnilateral ∨ ψ.IsDuple)} :=
  RandomSocialChoiceFunction.exists_mixture_unilateral_duple_of_isSDStrategyProof
    isSDStrategyProof_randomDict23

end RandomDictatorship

/-! ### 3. Uniform random pairwise comparison (duple mixture) -/

section UniformPairwise

noncomputable def thirdWeights : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

theorem isMixedStrategy_thirdWeights : IsMixedStrategy thirdWeights := by
  rw [isMixedStrategy_iff]
  refine ⟨fun i => by fin_cases i <;> simp [thirdWeights], ?_⟩
  rw [Fin.sum_univ_three]
  norm_num [thirdWeights]

open Classical in
/-- Deterministic majority between two alternatives `a` and `b` on `Fin 3` voters. -/
noncomputable def pairMaj3 (a b : Fin 3) : SocialChoiceFunction (Fin 3) (Fin 3) :=
  fun P => if 2 ≤ support P a b then a else b

theorem isStrategyProof_pairMaj3 {a b : Fin 3} (hab : a ≠ b) :
    (pairMaj3 a b).IsStrategyProof := by
  classical
  intro P Q i hPQ hman
  have hmono : ∀ (P₁ P₂ : Profile (Fin 3) (Fin 3)),
      (∀ k, (P₁ k).Prefers a b → (P₂ k).Prefers a b) →
      pairMaj3 a b P₁ = a → pairMaj3 a b P₂ = a := by
    intro P₁ P₂ h h1
    unfold pairMaj3 at h1 ⊢
    have hle : support P₁ a b ≤ support P₂ a b :=
      Finset.card_le_card fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact h k hk
    split_ifs at h1 with h2
    · rw [ite_eq_left (by omega)]
    · exact absurd h1.symm hab
  have hne := (P i).ne_of_prefers hman
  have hP : pairMaj3 a b P = a ∨ pairMaj3 a b P = b := by unfold pairMaj3; split_ifs <;> simp
  have hQ : pairMaj3 a b Q = a ∨ pairMaj3 a b Q = b := by unfold pairMaj3; split_ifs <;> simp
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ] at hne hman
  · exact hne rfl
  · refine hab ((hmono P Q (fun j hj => ?_) hP).symm.trans hQ)
    by_cases hji : j = i
    · subst hji; exact absurd hj ((P j).asymm hman)
    · rw [← hPQ j hji]; exact hj
  · refine hab ((hmono Q P (fun j hj => ?_) hQ).symm.trans hP)
    by_cases hji : j = i
    · subst hji; exact (P j).prefers_of_not_prefers hab.symm ((P j).asymm hman)
    · rw [hPQ j hji]; exact hj
  · exact hne rfl

theorem isDuple_detPairMaj3 (a b : Fin 3) :
    (RandomSocialChoiceFunction.deterministic (pairMaj3 a b)).IsDuple := by
  refine ⟨a, b, fun P x hxa hxb => ?_⟩
  simp only [RandomSocialChoiceFunction.deterministic, Lottery.pure_apply, pairMaj3]
  by_cases h : 2 ≤ support P a b
  · simp [h, hxa]
  · simp [h, hxb]

/-- The three pairwise majority duple components on `Fin 3`. -/
noncomputable def pairComp : Fin 3 → RandomSocialChoiceFunction (Fin 3) (Fin 3)
  | 0 => RandomSocialChoiceFunction.deterministic (pairMaj3 0 1)
  | 1 => RandomSocialChoiceFunction.deterministic (pairMaj3 1 2)
  | 2 => RandomSocialChoiceFunction.deterministic (pairMaj3 2 0)

/-- Uniform random pairwise majority on `(Fin 3, Fin 3)`: picks one of the three pairs `{0, 1}`,
`{1, 2}`, `{2, 0}` uniformly at random and runs majority rule on that pair. -/
noncomputable def uniformPairwise3 : RandomSocialChoiceFunction (Fin 3) (Fin 3) :=
  RandomSocialChoiceFunction.convexComb thirdWeights isMixedStrategy_thirdWeights pairComp

theorem isSDStrategyProof_uniformPairwise3 : uniformPairwise3.IsSDStrategyProof :=
  RandomSocialChoiceFunction.isSDStrategyProof_convexComb isMixedStrategy_thirdWeights fun t => by
    fin_cases t <;>
      exact RandomSocialChoiceFunction.isSDStrategyProof_deterministic_iff.2
        (isStrategyProof_pairMaj3 (by decide))

/-- Condorcet cycle profile `0 ≻ 1 ≻ 2`, `1 ≻ 2 ≻ 0`, `2 ≻ 0 ≻ 1`. -/
def cycleProfile : Profile (Fin 3) (Fin 3) := ![r012, r120, r201]

private theorem support_cycleProfile (a b : Fin 3) :
    support cycleProfile a b =
      (if (![2, 1, 0] : Fin 3 → ℕ) b < ![2, 1, 0] a then 1 else 0) +
      (if (![0, 2, 1] : Fin 3 → ℕ) b < ![0, 2, 1] a then 1 else 0) +
      (if (![1, 0, 2] : Fin 3 → ℕ) b < ![1, 0, 2] a then 1 else 0) := by
  classical
  unfold support cycleProfile r012 r120 r201
  rw [Finset.card_filter, Fin.sum_univ_three]
  convert rfl <;> exact Iff.rfl

/-- On `cycleProfile`, `uniformPairwise3` assigns probability `1/3` to every alternative, proving
it is NOT duple (despite being a mixture of three duple SD-strategy-proof rules). -/
theorem uniformPairwise3_cycleProfile (x : Fin 3) :
    uniformPairwise3 cycleProfile x = 1 / 3 := by
  have h01 : pairMaj3 0 1 cycleProfile = 0 := by
    unfold pairMaj3; rw [support_cycleProfile]; decide
  have h12 : pairMaj3 1 2 cycleProfile = 1 := by
    unfold pairMaj3; rw [support_cycleProfile]; decide
  have h20 : pairMaj3 2 0 cycleProfile = 2 := by
    unfold pairMaj3; rw [support_cycleProfile]; decide
  simp only [uniformPairwise3, RandomSocialChoiceFunction.convexComb, Lottery.convexComb_apply,
    Fin.sum_univ_three, pairComp, RandomSocialChoiceFunction.deterministic, h01, h12, h20,
    Lottery.pure_apply, thirdWeights]
  fin_cases x <;> norm_num

theorem not_isDuple_uniformPairwise3 : ¬ uniformPairwise3.IsDuple := by
  rintro ⟨a, b, hab⟩
  have hex : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨c, hca, hcb⟩ := hex
  have h0 := hab cycleProfile c hca hcb
  rw [uniformPairwise3_cycleProfile c] at h0
  norm_num at h0

end UniformPairwise

/-! ### 4. Non-SD-strategy-proof counterexample: plurality with uniform tie-breaking -/

section PluralityUniform

open Classical in
/-- Top-vote winners of a profile on `(Fin 3, Fin 3)`. -/
noncomputable def pluralityWinners (P : Profile (Fin 3) (Fin 3)) : Finset (Fin 3) :=
  Finset.univ.filter fun a => ∀ b : Fin 3, pluralityCount P b ≤ pluralityCount P a

private theorem pluralityWinners_nonempty (P : Profile (Fin 3) (Fin 3)) :
    (pluralityWinners P).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (pluralityCount P) Finset.univ_nonempty
  exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, fun b => ha b (Finset.mem_univ b)⟩⟩

open Classical in
/-- **Plurality with uniform tie-breaking** on `(Fin 3, Fin 3)`: splits probability `1` evenly among
all candidates achieving the maximum number of first-place votes. -/
noncomputable def pluralityUniform : RandomSocialChoiceFunction (Fin 3) (Fin 3) := fun P =>
  let W := pluralityWinners P
  { prob := fun a => if a ∈ W then (1 : ℝ) / W.card else 0
    nonneg := fun a => by
      split_ifs
      · positivity
      · exact le_rfl
    sum_eq_one := by
      have hne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pluralityWinners_nonempty P).card_pos.ne'
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      field_simp [hne] }

/-- Truthful 3-way tie profile: `0 ≻ 1 ≻ 2`, `1 ≻ 2 ≻ 0`, `2 ≻ 1 ≻ 0`. -/
def plurTruth : Profile (Fin 3) (Fin 3) := ![r012, r120, r210]

/-- Strategic profile: voter `0` reports `1 ≻ 0 ≻ 2` while voters `1` and `2` keep theirs. -/
def plurLie : Profile (Fin 3) (Fin 3) := ![r102, r120, r210]

private theorem pluralityCount_three (s₀ s₁ s₂ : Fin 3 → ℕ)
    (h₀ : Function.Injective s₀) (h₁ : Function.Injective s₁) (h₂ : Function.Injective s₂)
    (a : Fin 3) :
    pluralityCount ![ofScore s₀ h₀, ofScore s₁ h₁, ofScore s₂ h₂] a =
      (if ∀ x, x ≠ a → s₀ x < s₀ a then 1 else 0) +
      (if ∀ x, x ≠ a → s₁ x < s₁ a then 1 else 0) +
      (if ∀ x, x ≠ a → s₂ x < s₂ a then 1 else 0) := by
  classical
  unfold pluralityCount Ranking.IsTop
  rw [Finset.card_filter, Fin.sum_univ_three]
  convert rfl <;> exact Iff.rfl

private theorem pluralityCount_plurTruth (a : Fin 3) : pluralityCount plurTruth a = 1 := by
  unfold plurTruth r012 r120 r210
  rw [pluralityCount_three]
  fin_cases a <;> decide

private theorem pluralityCount_plurLie :
    pluralityCount plurLie 0 = 0 ∧ pluralityCount plurLie 1 = 2 ∧ pluralityCount plurLie 2 = 1 := by
  unfold plurLie r102 r120 r210
  simp only [pluralityCount_three]
  decide

/-- **Plurality with uniform tie-breaking is not SD-strategy-proof**: voter `0` (`0 ≻ 1 ≻ 2`)
raises the probability of the upper contour `{0, 1}` from `2/3` to `1` by voting for `1`. -/
theorem not_isSDStrategyProof_pluralityUniform : ¬ pluralityUniform.IsSDStrategyProof := by
  classical
  intro hsp
  have hdom := hsp plurTruth plurLie 0 (fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl) 1
  have hWtruth : pluralityWinners plurTruth = Finset.univ := by
    ext a
    simp [pluralityWinners, pluralityCount_plurTruth]
  have hWlie : pluralityWinners plurLie = {1} := by
    obtain ⟨h0, h1, h2⟩ := pluralityCount_plurLie
    ext a
    simp only [pluralityWinners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases a
    · change (∀ b : Fin 3, pluralityCount plurLie b ≤ pluralityCount plurLie 0) ↔ (0 : Fin 3) = 1
      refine iff_of_false (fun h => by have := h 1; omega) (by decide)
    · change (∀ b : Fin 3, pluralityCount plurLie b ≤ pluralityCount plurLie 1) ↔ (1 : Fin 3) = 1
      refine iff_of_true (fun b => by
        fin_cases b
        · change pluralityCount plurLie 0 ≤ pluralityCount plurLie 1; omega
        · change pluralityCount plurLie 1 ≤ pluralityCount plurLie 1; omega
        · change pluralityCount plurLie 2 ≤ pluralityCount plurLie 1; omega) rfl
    · change (∀ b : Fin 3, pluralityCount plurLie b ≤ pluralityCount plurLie 2) ↔ (2 : Fin 3) = 1
      refine iff_of_false (fun h => by have := h 1; omega) (by decide)
  have hcond : ∀ x : Fin 3, (x = 1 ∨ (plurTruth 0).Prefers x 1) ↔ x = 0 ∨ x = 1 := fun x => by
    simp only [plurTruth, Matrix.cons_val_zero, r012, ofScore_prefers]
    fin_cases x <;> decide
  have hmass_truth : Lottery.upperMass (plurTruth 0) (pluralityUniform plurTruth) 1 = 2 / 3 := by
    unfold Lottery.upperMass
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp only [hcond, pluralityUniform, hWtruth, Finset.mem_univ, ite_true, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hmass_lie : Lottery.upperMass (plurTruth 0) (pluralityUniform plurLie) 1 = 1 := by
    unfold Lottery.upperMass
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp only [hcond, pluralityUniform, hWlie, Finset.mem_singleton, Finset.card_singleton]
    norm_num
  rw [hmass_truth, hmass_lie] at hdom
  norm_num at hdom

end PluralityUniform

end CslibFrontierTests.SocialChoiceGibbard
