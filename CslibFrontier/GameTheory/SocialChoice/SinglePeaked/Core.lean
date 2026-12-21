/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.SocialChoice.Ranking
import CslibFrontier.Foundations.Data.Fintype.UpdateInduction

/-!
# Shared peaked-preference social choice foundations

This module provides the domain-independent foundations shared by ordinal single-peaked social
choice on closed real intervals (`CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Basic`) and
on finite tree metric graphs (`CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree`).

A `PeakedRanking α` is a complete preorder (`WeakRanking α`) with a unique most-preferred
alternative `peak : α`. A `PeakedPreference P` restricts to a domain predicate
`P : PeakedRanking α → Prop` (such as interval or tree single-peakedness). Over any such domain,
`PeakedRule ι P` defines the standard social choice axioms (`IsStrategyProof`,
`IsGroupStrategyProof`, `IsAnonymous`, `IsUnanimous`, `IsParetoOptimal`, `IsStrongParetoOptimal`,
`IsPeaksOnly`, `IsIndividuallyRational`, `optionSet`) together with the domain-independent core of
[SchummerVohra2007] Lemma 10.1 (`IsStrategyProof.surjective_iff_isUnanimous`,
`IsParetoOptimal.isUnanimous`), single-agent option-set utilities, and peaks-only / section
restriction lemmas.

## Main definitions

* `Cslib.GameTheory.SocialChoice.SinglePeaked.PeakedRanking`: a `WeakRanking α` with a unique
  strict top alternative `peak`, together with its order interface (`AtLeast`, `Prefers`, `refl`,
  `atLeast_of_prefers`, `prefers_irrefl`, `prefers_asymm`, `atLeast_peak`,
  `eq_peak_of_atLeast_peak`, `ext`).
* `Cslib.GameTheory.SocialChoice.SinglePeaked.PeakedPreference`: a `PeakedRanking α` satisfying a
  domain predicate `P`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.HasAllPeaks`: witnesses that every alternative in `α`
  occurs as the peak of some preference in domain `P`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.PeakedProfile`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.PeakedRule`: profiles and social choice rules on `P`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.PeakedRule.IsStrategyProof`,
  `PeakedRule.IsGroupStrategyProof`, `PeakedRule.IsAnonymous`, `PeakedRule.IsUnanimous`,
  `PeakedRule.IsParetoOptimal`, `PeakedRule.IsStrongParetoOptimal`, `PeakedRule.IsPeaksOnly`,
  `PeakedRule.IsIndividuallyRational`, `PeakedRule.optionSet`: social choice axioms and
  single-agent option sets.

## Main results

* `PeakedRule.IsStrategyProof.surjective_iff_isUnanimous`: for a strategy-proof rule on a finite
  electorate over any domain realizing all peaks, surjectivity is equivalent to unanimity
  ([SchummerVohra2007], Lemma 10.1, pp. 245–246).
* `PeakedRule.IsParetoOptimal.isUnanimous`, `PeakedRule.IsUnanimous.surjective`: every
  Pareto-optimal rule on a peaked domain is unanimous, and every unanimous rule on a domain
  realizing all peaks is surjective.
* `PeakedRule.IsStrategyProof.eq_of_update_comparisons`,
  `PeakedRule.IsStrategyProof.mem_optionSet_of_split`,
  `PeakedRule.isPeaksOnly_of_update_eq`: update-induction invariance, option-set convexity, and
  peaks-only principles.

## References

* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

namespace Cslib.GameTheory.SocialChoice.SinglePeaked

open Cslib.ForMathlib.Function (update_induction)

/-- A complete preorder (`WeakRanking α`) on an alternative space `α` with a unique
most-preferred point `peak`. -/
structure PeakedRanking (α : Type*) where
  /-- The underlying complete preorder on `α`. -/
  ranking : WeakRanking α
  /-- The unique most-preferred point (peak) of the preference relation. -/
  peak : α
  /-- The peak is strictly preferred to every other alternative. -/
  prefers_peak : ∀ {x : α}, x ≠ peak → ranking.Prefers peak x

namespace PeakedRanking

variable {α : Type*}

/-- Weak preference `x ⪰ y` under `R`. -/
@[expose] def AtLeast (R : PeakedRanking α) (x y : α) : Prop :=
  R.ranking.AtLeast x y

/-- Strict preference `x ≻ y` under `R`. -/
@[expose] def Prefers (R : PeakedRanking α) (x y : α) : Prop :=
  R.ranking.Prefers x y

theorem refl (R : PeakedRanking α) (x : α) : R.AtLeast x x :=
  R.ranking.refl x

theorem atLeast_of_prefers (R : PeakedRanking α) {x y : α} (h : R.Prefers x y) :
    R.AtLeast x y :=
  R.ranking.atLeast_of_prefers h

theorem prefers_irrefl (R : PeakedRanking α) (x : α) : ¬ R.Prefers x x :=
  R.ranking.prefers_irrefl x

theorem prefers_asymm (R : PeakedRanking α) {x y : α} (h : R.Prefers x y) :
    ¬ R.Prefers y x :=
  R.ranking.prefers_asymm h

theorem atLeast_peak (R : PeakedRanking α) (x : α) : R.AtLeast R.peak x := by
  by_cases hx : x = R.peak
  · subst hx; exact R.refl _
  · exact R.atLeast_of_prefers (R.prefers_peak hx)

theorem eq_peak_of_atLeast_peak (R : PeakedRanking α) {x : α} (h : R.AtLeast x R.peak) :
    x = R.peak := by
  by_contra hx
  exact R.prefers_peak hx h

/-- Two peaked rankings with the same underlying weak ranking are equal, since the peak is
uniquely determined as the strict top element. -/
@[ext] theorem ext {R₁ R₂ : PeakedRanking α} (h : R₁.ranking = R₂.ranking) : R₁ = R₂ := by
  have hpeak : R₁.peak = R₂.peak := by_contra fun hne =>
    R₁.ranking.prefers_asymm (R₁.prefers_peak (Ne.symm hne)) (h ▸ R₂.prefers_peak hne)
  cases R₁
  cases R₂
  simp only [mk.injEq]
  exact ⟨h, hpeak⟩

end PeakedRanking

/-- A peaked preference over `α` satisfying a domain condition `P : PeakedRanking α → Prop`. -/
structure PeakedPreference {α : Type*} (P : PeakedRanking α → Prop) extends PeakedRanking α where
  /-- Membership of the underlying peaked ranking in the domain `P`. -/
  admissible : P toPeakedRanking

/-- Two preferences in the same peaked domain with the same underlying weak ranking are equal. -/
@[ext] theorem PeakedPreference.ext {α : Type*} {P : PeakedRanking α → Prop}
    {R₁ R₂ : PeakedPreference P} (h : R₁.ranking = R₂.ranking) : R₁ = R₂ := by
  cases R₁
  cases R₂
  simp only [PeakedPreference.mk.injEq]
  exact PeakedRanking.ext h

/-- Domain `P` contains a preference peaking at every alternative `x : α`. -/
class HasAllPeaks {α : Type*} (P : PeakedRanking α → Prop) : Prop where
  exists_peak : ∀ x : α, ∃ R : PeakedPreference P, R.peak = x

/-- A preference profile for agents `ι` over the peaked domain `P`. -/
abbrev PeakedProfile (ι : Type*) {α : Type*} (P : PeakedRanking α → Prop) :=
  ι → PeakedPreference P

/-- A social choice rule mapping preference profiles in `P` to outcomes in `α`. -/
abbrev PeakedRule (ι : Type*) {α : Type*} (P : PeakedRanking α → Prop) :=
  PeakedProfile ι P → α

namespace PeakedRule

variable {ι α : Type*} {D : PeakedRanking α → Prop} (f : PeakedRule ι D)

/-- `f` is **strategy-proof**: no agent can obtain a strictly preferred outcome by misreporting
its preference relation ([SchummerVohra2007], §10.1–10.2, pp. 244–245). -/
@[expose] def IsStrategyProof : Prop :=
  ∀ (P Q : PeakedProfile ι D) (i : ι), (∀ j, j ≠ i → P j = Q j) → (P i).AtLeast (f P) (f Q)

/-- `f` is **strongly group strategy-proof**: no coalition `A` can jointly misreport so that
every member of `A` is weakly better off and at least one member is strictly better off. -/
@[expose] def IsGroupStrategyProof : Prop :=
  ∀ (P Q : PeakedProfile ι D) (A : Set ι), (∀ j, j ∉ A → P j = Q j) →
    ¬ ((∀ i ∈ A, (P i).AtLeast (f Q) (f P)) ∧ ∃ i ∈ A, (P i).Prefers (f Q) (f P))

/-- `f` is **anonymous**: permuting the agents leaves the outcome unchanged
([SchummerVohra2007], §10.2.1, p. 247). -/
@[expose] def IsAnonymous : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : PeakedProfile ι D), f (P ∘ σ) = f P

/-- `f` is **unanimous**: whenever every agent has peak `x`, the outcome is `x`
([SchummerVohra2007], §10.2, p. 245). -/
@[expose] def IsUnanimous : Prop :=
  ∀ (P : PeakedProfile ι D) (x : α), (∀ i, (P i).peak = x) → f P = x

/-- `f` is **Pareto-optimal** (weak Pareto): at no profile is there an alternative strictly
preferred to `f P` by every agent ([SchummerVohra2007], §10.2, p. 245). -/
@[expose] def IsParetoOptimal : Prop :=
  ∀ (P : PeakedProfile ι D) (x : α), ¬ ∀ i, (P i).Prefers x (f P)

/-- `f` is **strongly Pareto-optimal**: at no profile is there an alternative weakly preferred by
every agent and strictly preferred by at least one agent. -/
@[expose] def IsStrongParetoOptimal : Prop :=
  ∀ (P : PeakedProfile ι D) (x : α),
    ¬ ((∀ i, (P i).AtLeast x (f P)) ∧ ∃ i, (P i).Prefers x (f P))

/-- `f` is **peaks-only**: its outcome depends only on the profile of peaks
([Ching1997]; [SchummerVohra2007], §10.2.1, p. 247). -/
@[expose] def IsPeaksOnly : Prop :=
  ∀ P Q : PeakedProfile ι D, (∀ i, (P i).peak = (Q i).peak) → f P = f Q

/-- `f` is **individually rational** with respect to `statusQuo`: at every profile, every agent
weakly prefers `f P` to `statusQuo` ([SchummerVohra2007], §10.2.2, p. 252). -/
@[expose] def IsIndividuallyRational (statusQuo : α) : Prop :=
  ∀ (P : PeakedProfile ι D) (i : ι), (P i).AtLeast (f P) statusQuo

/-- The **option set** of agent `i` at profile `P`: the outcomes obtainable by varying agent `i`'s
preference while keeping all other agents fixed ([SchummerVohra2007], §10.2.1, p. 248 and
Exercise 10.3, p. 264). -/
@[expose] def optionSet (P : PeakedProfile ι D) (i : ι) : Set α :=
  { x | ∃ Q : PeakedProfile ι D, (∀ j, j ≠ i → P j = Q j) ∧ f Q = x }

variable {f}

theorem mem_optionSet_iff_update [DecidableEq ι] (P : PeakedProfile ι D) (i : ι) (x : α) :
    x ∈ f.optionSet P i ↔ ∃ R' : PeakedPreference D, f (Function.update P i R') = x :=
  ⟨fun ⟨Q, hQ, h⟩ => ⟨Q i, h ▸ congrArg f (funext fun j => by
    by_cases hj : j = i <;> simp [hj, hQ])⟩,
   fun ⟨R', h⟩ => ⟨Function.update P i R', fun _ hji => (Function.update_of_ne hji R' P).symm, h⟩⟩

theorem optionSet_update_self [DecidableEq ι] (P : PeakedProfile ι D) (i : ι)
    (R' : PeakedPreference D) :
    f.optionSet (Function.update P i R') i = f.optionSet P i := by
  ext x
  simp only [mem_optionSet_iff_update, Function.update_idem]

theorem IsGroupStrategyProof.isStrategyProof (hf : f.IsGroupStrategyProof) : f.IsStrategyProof :=
  fun P Q i hPQ => by_contra fun hnot =>
    hf P Q {i} (fun j hj => hPQ j hj) ⟨fun _ hj =>
      Set.mem_singleton_iff.mp hj ▸ (P i).atLeast_of_prefers hnot, i, Set.mem_singleton i, hnot⟩

private theorem IsStrategyProof.atLeast_update [DecidableEq ι] (hf : f.IsStrategyProof)
    (P : PeakedProfile ι D) (i : ι) (R' : PeakedPreference D) :
    (P i).AtLeast (f P) (f (Function.update P i R')) :=
  hf P (Function.update P i R') i fun _ hji => (Function.update_of_ne hji R' P).symm

private theorem IsStrategyProof.atLeast_update_rev [DecidableEq ι] (hf : f.IsStrategyProof)
    (P : PeakedProfile ι D) (i : ι) (R' : PeakedPreference D) :
    R'.AtLeast (f (Function.update P i R')) (f P) := by
  simpa only [Function.update_self] using
    hf (Function.update P i R') P i fun _ hji => Function.update_of_ne hji R' P

theorem IsStrategyProof.atLeast_of_mem_optionSet (hf : f.IsStrategyProof)
    (P : PeakedProfile ι D) (i : ι) {x : α} (hx : x ∈ f.optionSet P i) :
    (P i).AtLeast (f P) x := by
  rcases hx with ⟨Q, hQ, rfl⟩
  exact hf P Q i hQ

theorem IsStrategyProof.atLeast_update_of_mem_optionSet [DecidableEq ι] (hf : f.IsStrategyProof)
    (P : PeakedProfile ι D) (i : ι) (R' : PeakedPreference D) {x : α}
    (hx : x ∈ f.optionSet P i) :
    R'.AtLeast (f (Function.update P i R')) x := by
  have h := hf.atLeast_of_mem_optionSet (Function.update P i R') i
    ((optionSet_update_self P i R').symm ▸ hx)
  rwa [Function.update_self] at h

theorem IsStrategyProof.eq_of_update_comparisons [Finite ι] (hf : f.IsStrategyProof)
    {P Q : PeakedProfile ι D} {x : α} (hx : f P = x)
    (h : ∀ i, P i ≠ Q i → ∀ y, (P i).AtLeast x y → (Q i).AtLeast y x → y = x) :
    f Q = x := by
  classical
  refine update_induction (P := fun R => f R = x) hx ?_
  intro R _ hR i hRi hne
  exact h i (hRi ▸ hne) _
    (hR ▸ hRi ▸ hf.atLeast_update R i (Q i)) (hR ▸ hf.atLeast_update_rev R i (Q i))

theorem IsStrongParetoOptimal.isParetoOptimal [Nonempty ι] (hSPO : f.IsStrongParetoOptimal) :
    f.IsParetoOptimal := by
  intro P x hpref
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact hSPO P x ⟨fun i => (P i).atLeast_of_prefers (hpref i), i₀, hpref i₀⟩

theorem IsParetoOptimal.isUnanimous (hPO : f.IsParetoOptimal) : f.IsUnanimous := by
  intro P x hpeaks
  by_contra hne
  refine hPO P x fun i => ?_
  rw [← hpeaks i] at hne ⊢
  exact (P i).prefers_peak hne

theorem IsUnanimous.surjective [HasAllPeaks D] (hU : f.IsUnanimous) : Function.Surjective f :=
  fun x =>
    let ⟨R, hR⟩ := HasAllPeaks.exists_peak (P := D) x
    ⟨fun _ => R, hU _ x fun _ => hR⟩

private theorem IsStrategyProof.isUnanimous_of_surjective [Finite ι]
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) : f.IsUnanimous := by
  intro Q x hpeaks
  obtain ⟨P, hP⟩ := hsurj x
  apply hf.eq_of_update_comparisons hP
  intro i _ y _ hy
  rw [← hpeaks i] at hy ⊢
  exact (Q i).eq_peak_of_atLeast_peak hy

/-- **Lemma 10.1** ([SchummerVohra2007], §10.2, pp. 245–246): for a strategy-proof rule on a
finite electorate over any peaked domain realizing all peaks, surjectivity is equivalent to
unanimity. -/
theorem IsStrategyProof.surjective_iff_isUnanimous [Finite ι] [HasAllPeaks D]
    (hf : f.IsStrategyProof) :
    Function.Surjective f ↔ f.IsUnanimous :=
  ⟨hf.isUnanimous_of_surjective, IsUnanimous.surjective⟩

/-- Half-space separation criterion for membership in a single-agent option set: given a set `C_L`
and preferences `R_L, R_R` peaking at `z` such that `R_L` preserves membership in `C_L`, moving all
agents with peaks in `C_L` to `R_L` forces the outcome to `z`, and any `f (update P i R_R) ≠ z` is
blocked from moving by some `R'_R` peaking at `z`, we have `z ∈ f.optionSet P i`. -/
theorem IsStrategyProof.mem_optionSet_of_split [Finite ι] [DecidableEq ι]
    (hf : f.IsStrategyProof) (P : PeakedProfile ι D) (i : ι) (z : α)
    (C_L : Set α) (R_L R_R : PeakedPreference D)
    (hRR_peak : R_R.peak = z)
    (hRL_closed : ∀ {x y : α}, y ∈ C_L → R_L.AtLeast x y → x ∈ C_L)
    (hfPL : f (Function.update P i R_L) ∈ C_L)
    (hQL_eq : ∀ Q_L : PeakedProfile ι D,
      (∀ j, (j = i ∨ (P j).peak ∈ C_L → Q_L j = R_L) ∧
        (j ≠ i → (P j).peak ∉ C_L → Q_L j = P j)) →
      f Q_L ∈ C_L → f Q_L = z)
    (hblock : f (Function.update P i R_R) ≠ z →
      ∃ R'_R : PeakedPreference D, R'_R.peak = z ∧
        ∀ j, j ≠ i → (P j).peak ∈ C_L → ∀ y,
          (P j).AtLeast (f (Function.update P i R_R)) y →
          R'_R.AtLeast y (f (Function.update P i R_R)) →
          y = f (Function.update P i R_R)) :
    z ∈ f.optionSet P i := by
  classical
  let P_L := Function.update P i R_L
  let P_R := Function.update P i R_R
  by_cases hEq : f P_R = z
  · exact (f.mem_optionSet_iff_update P i z).mpr ⟨R_R, hEq⟩
  exfalso
  obtain ⟨R'_R, hR'_peak, hblk⟩ := hblock hEq
  let Q_L : PeakedProfile ι D := fun j => if j = i ∨ (P j).peak ∈ C_L then R_L else P j
  let Q_R : PeakedProfile ι D :=
    fun j => if j = i then R_R else if (P j).peak ∈ C_L then R'_R else P j
  have hfQL_CL : f Q_L ∈ C_L := update_induction (x := P_L) (y := Q_L)
    (P := fun R => f R ∈ C_L) hfPL fun R _ hR j hjP hjne => by
    have hj_cond : j = i ∨ (P j).peak ∈ C_L := by_contra fun hnot => hjne <| by
      rw [hjP]
      dsimp only [P_L, Q_L]
      rw [Function.update_of_ne fun h => hnot (.inl h), ite_eq_right hnot]
    have hQLj : Q_L j = R_L := ite_eq_left hj_cond
    exact hRL_closed hR (hQLj ▸ hf.atLeast_update_rev R j (Q_L j))
  have hfQL_eq : f Q_L = z := hQL_eq Q_L
    (fun j => ⟨fun hc => ite_eq_left hc, fun hji hnot => ite_eq_right (not_or.mpr ⟨hji, hnot⟩)⟩)
    hfQL_CL
  have hfQR_eq_z : f Q_R = z := hf.eq_of_update_comparisons hfQL_eq fun j hjne y _ h => by
    have hpeak : (Q_R j).peak = z := by
      dsimp only [Q_L, Q_R] at hjne ⊢
      by_cases hji : j = i
      · simp [hji, hRR_peak]
      · by_cases hCL : (P j).peak ∈ C_L
        · simp [hji, hCL, hR'_peak]
        · exact absurd (by simp [hji, hCL]) hjne
    exact ((Q_R j).eq_peak_of_atLeast_peak (hpeak.symm ▸ h)).trans hpeak
  have hfQR_eq_xR : f Q_R = f P_R := hf.eq_of_update_comparisons (P := P_R) (Q := Q_R) rfl
    fun j hjne y hsp1 hsp2 => by
      have hji : j ≠ i := fun h => hjne <| by subst h; simp [P_R, Q_R]
      have hCL : (P j).peak ∈ C_L := by_contra fun hnot => hjne <| by
        dsimp only [P_R, Q_R]
        rw [Function.update_of_ne hji, ite_eq_right hji, ite_eq_right hnot]
      rw [show P_R j = P j from Function.update_of_ne hji _ _] at hsp1
      rw [show Q_R j = R'_R from by
        dsimp only [Q_R]; rw [ite_eq_right hji, ite_eq_left hCL]] at hsp2
      exact hblk j hji hCL y hsp1 hsp2
  exact hEq (hfQR_eq_xR.symm.trans hfQR_eq_z)

/-- If every unilateral deviation preserving agent `i`'s peak leaves `f` unchanged, then on a
finite electorate `f` is peaks-only. -/
theorem isPeaksOnly_of_update_eq [Finite ι]
    (h : ∀ [DecidableEq ι] (P : PeakedProfile ι D) (i : ι) (R' : PeakedPreference D),
      R'.peak = (P i).peak → f (Function.update P i R') = f P) :
    f.IsPeaksOnly := by
  classical
  intro P Q hpeaks
  symm
  refine update_induction (x := P) (y := Q) (P := fun R => f R = f P) rfl
    fun R _ hR i hRi _ => ?_
  exact (h R i (Q i) ((hpeaks i).symm.trans (congrArg (fun S => S.peak) hRi.symm))).trans hR

/-- A peaks-only rule coincides with its composition along any peak-preserving section `embed`. -/
theorem IsPeaksOnly.eq_comp_embed (hpo : f.IsPeaksOnly)
    (embed : α → PeakedPreference D) (hembed : ∀ x, (embed x).peak = x)
    (P : PeakedProfile ι D) :
    f P = f (fun i => embed (P i).peak) :=
  hpo P (fun i => embed (P i).peak) fun i => (hembed (P i).peak).symm

/-- The restriction of a peaks-only surjective rule along any peak-preserving section is
surjective. -/
theorem IsPeaksOnly.surjective_comp_embed (hpo : f.IsPeaksOnly)
    (hsurj : Function.Surjective f)
    (embed : α → PeakedPreference D) (hembed : ∀ x, (embed x).peak = x) :
    Function.Surjective (fun x : ι → α => f (fun i => embed (x i))) := fun y =>
  let ⟨P, hP⟩ := hsurj y
  ⟨fun i => (P i).peak, (hpo.eq_comp_embed embed hembed P).symm.trans hP⟩

/-- Strategy-proofness restricts along any embedding `embed : α → PeakedPreference D`. -/
theorem IsStrategyProof.atLeast_comp_embed [DecidableEq ι] (hf : f.IsStrategyProof)
    (embed : α → PeakedPreference D) (x : ι → α) (i : ι) (z : α) :
    (embed (x i)).AtLeast (f (fun j => embed (x j)))
      (f (fun j => embed (Function.update x i z j))) := by
  have hsp := hf.atLeast_update (fun j => embed (x j)) i (embed z)
  rwa [show Function.update (fun j => embed (x j)) i (embed z) =
      fun j => embed (Function.update x i z j) from
    funext fun j => (Function.apply_update (fun _ => embed) x i z j).symm] at hsp

end PeakedRule

end Cslib.GameTheory.SocialChoice.SinglePeaked
