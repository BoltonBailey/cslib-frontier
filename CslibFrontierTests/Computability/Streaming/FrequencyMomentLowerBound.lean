/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.InformationDisjointness
import CslibFrontier.Computability.Streaming.FrequencyMomentLowerBound

set_option linter.privateModule false

open Cslib.Communication Cslib.Streaming
open scoped ENNReal

/-!
# Boundary witnesses for `NIH.UniqueDisjointDomain`, `disjStream`, and BJKS/Jayram lower bounds

Exercises included (disjoint and uniquely intersecting) and excluded (multi-intersection and
partial-overlap) inputs of `NIH.UniqueDisjointDomain 3 4`, concrete `disjStream` length and
`freqMoment 3` separation witnesses, negative-error vacuity boundaries (`ε < 0`, `δ < 0`), and
admissible-regime witnesses (`0 ≤ ε`, `0 ≤ δ`) for the communication and streaming lower bounds.
-/

private def xDisj : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (j.val = i.val)

private def xInter : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (i.val = 0 ∨ j.val = i.val)

private def xTwoCols : Fin 3 → Cslib.BitString 4 :=
  fun _ i => decide (i.val < 2)

private def xPartial : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (i.val = 0 ∧ j.val < 2)

example : xDisj ∈ NIH.UniqueDisjointDomain 3 4 := by
  refine ⟨fun i => Or.inl fun j₁ j₂ h₁ h₂ => ?_, fun i _ h => ?_⟩
  · simp only [xDisj, decide_eq_true_eq] at h₁ h₂
    exact Fin.ext (h₁.trans h₂.symm)
  · have h0 := h 0
    have h1 := h 1
    simp only [xDisj, decide_eq_true_eq] at h0 h1
    omega

example : NIH.disjointness 3 4 xDisj = true := by decide

example : (disjStream xDisj).length = 3 := by decide

example : freqMoment 3 (disjStream xDisj) = 3 := by decide

example : xInter ∈ NIH.UniqueDisjointDomain 3 4 := by
  refine ⟨fun i => ?_, fun i₁ i₂ h₁ h₂ => ?_⟩
  · by_cases hi : i.val = 0
    · exact Or.inr fun j => by simp [xInter, hi]
    · refine Or.inl fun j₁ j₂ h₁ h₂ => ?_
      simp only [xInter, hi, false_or, decide_eq_true_eq] at h₁ h₂
      exact Fin.ext (h₁.trans h₂.symm)
  · have h10 := h₁ 0
    have h11 := h₁ 1
    have h20 := h₂ 0
    have h21 := h₂ 1
    simp only [xInter, decide_eq_true_eq] at h10 h11 h20 h21
    exact Fin.ext (by omega)

example : NIH.disjointness 3 4 xInter = false := by decide

example : (disjStream xInter).length = 5 := by decide

example : freqMoment 3 (disjStream xInter) = 29 := by decide

example : xTwoCols ∉ NIH.UniqueDisjointDomain 3 4 := by
  intro hx
  have heq : (0 : Fin 4) = 1 :=
    hx.2 0 1 (by decide) (by decide)
  exact absurd heq (by decide)

example : xPartial ∉ NIH.UniqueDisjointDomain 3 4 := by
  intro hx
  rcases hx.1 0 with huniq | hall
  · exact absurd (huniq 0 1 (by decide) (by decide)) (by decide)
  · exact absurd (hall 2) (by decide)

/-! ### Domain-guard boundary and admissible-regime witnesses -/

/-- At `ε = -1`, no two-party protocol solves `disjointness`, so `ecomplexityFun (-1)` collapses
to `⊤` (explaining why `0 ≤ ε` is required on `disjointness_ecomplexityFun_ge`). -/
example : PublicCoin.ecomplexityFun (-1 : ℝ) (disjointness (ι := Fin 1)) = ⊤ := by
  rw [eq_top_iff]
  refine PublicCoin.le_ecomplexity_iff.mpr fun π hsolves => ?_
  have herr := hsolves (fun _ => false) trivial (fun _ => false) trivial
  have hnn : (0 : ℝ) ≤ π.errorProb (fun x y b => disjointness x y = b)
      (fun _ => false) (fun _ => false) :=
    PublicCoin.errorProb_nonneg
  linarith

/-- At `ε = -1`, no `t`-party NIH protocol solves unique disjointness, so `ecomplexity (-1)`
collapses to `⊤` (explaining why `0 ≤ ε` is required on `NIH.uniqueDisjoint_ecomplexity_ge`). -/
example : ViewProtocol.PublicCoin.ecomplexity NIH.view (-1 : ℝ)
    (fun x b => NIH.disjointness 2 1 x = b) (NIH.UniqueDisjointDomain 2 1) = ⊤ := by
  rw [eq_top_iff]
  refine ViewProtocol.PublicCoin.le_ecomplexity_iff.mpr fun π hsolves => ?_
  have hzero : (fun (_ : Fin 2) (_ : Fin 1) => false) ∈ NIH.UniqueDisjointDomain 2 1 :=
    ⟨fun _ => Or.inl fun _ _ h => (Bool.false_ne_true h).elim,
      fun _ _ h => (Bool.false_ne_true (h 0)).elim⟩
  have herr := (ViewProtocol.PublicCoin.solves_iff.mp hsolves) _ hzero
  have hnn : (0 : ℝ) ≤ π.errorProb NIH.view (fun x b => NIH.disjointness 2 1 x = b)
      (fun _ _ => false) :=
    ViewProtocol.PublicCoin.errorProb_nonneg
  linarith

/-- At `n = 0`, `ε = -1`, `δ = 0`, a constant-`0` streaming algorithm satisfies `Solves` because the
only stream over `Fin 0` is `[]` with `freqMoment 3 [] = 0`, showing `0 ≤ ε` is not implied by
`hSolves` at `n = 0`. -/
example :
    let A : MultiPass Unit (Fin 0) ℝ :=
      { init := (), update := fun _ _ => (), endPass := fun _ => (), output := fun _ => 0 }
    let μ : MultiPass.Randomized Unit (Fin 0) ℝ := PMF.pure A
    μ.Solves 1 (0 : ℝ)
      (fun s y => |y - freqMoment 3 s| ≤ (-1 : ℝ) * freqMoment 3 s) 2 := by
  intro A μ s _
  have hs : s = [] := by
    cases s with
    | nil => rfl
    | cons x _ => exact x.elim0
  subst hs
  have hrun : A.run 1 [] = 0 := rfl
  have hprob : μ.errorProb 1
      (fun s y => |y - freqMoment 3 s| ≤ (-1 : ℝ) * freqMoment 3 s) [] = 0 := by
    simp [MultiPass.Randomized.errorProb, μ, PMF.toOuterMeasure_pure_apply, hrun]
  linarith

/-- At `δ = -1`, no randomized multi-pass streaming algorithm can satisfy `Solves`. -/
example {σ : Type*} (μ : MultiPass.Randomized σ (Fin 1) ℝ) :
    ¬ μ.Solves 1 (-1 : ℝ) (fun _ _ => True) 0 := by
  intro hsol
  have herr := hsol [] (by simp)
  have hnn : (0 : ℝ) ≤ μ.errorProb 1 (fun _ _ => True) [] := ENNReal.toReal_nonneg
  linarith

/-- Concrete admissible-regime (`ε = 0`) witness for two-party `disjointness_infoComplexity_ge` and
`disjointness_ecomplexityFun_ge`. -/
example :
    ENNReal.ofReal 1 ≤ PublicCoin.infoComplexity (0 : ℝ)
        (fun (x y : Cslib.BitString 4) b => disjointness x y = b)
        Set.univ Set.univ (collapsingInputDist 4) ∧
    ENNReal.ofReal 1 ≤ PublicCoin.ecomplexityFun (0 : ℝ) (disjointness (ι := Fin 4)) := by
  have h1 := disjointness_infoComplexity_ge 4 (ε := 0) le_rfl (by norm_num)
  have h2 := disjointness_ecomplexityFun_ge 4 (ε := 0) le_rfl (by norm_num)
  have hlhs : ((4 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / 4) = 1 := by norm_num
  rw [hlhs] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete admissible-regime (`ε = 0`) witness for multiparty NIH `uniqueDisjoint_ecomplexity_ge`
and `NIH.disjointness_ecomplexityFun_ge`. -/
example :
    ENNReal.ofReal 1 ≤ (ViewProtocol.PublicCoin.ecomplexity NIH.view (0 : ℝ)
        (fun x b => NIH.disjointness 2 8 x = b) (NIH.UniqueDisjointDomain 2 8) : ℝ≥0∞) ∧
    ENNReal.ofReal 1 ≤
      (ViewProtocol.PublicCoin.ecomplexityFun NIH.view (0 : ℝ) (NIH.disjointness 2 8) : ℝ≥0∞) := by
  have h1 := NIH.uniqueDisjoint_ecomplexity_ge (t := 2) le_rfl 8 (ε := 0) le_rfl (by norm_num)
  have h2 := NIH.disjointness_ecomplexityFun_ge (t := 2) le_rfl 8 (ε := 0) le_rfl (by norm_num)
  have hlhs : ((8 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (2 : ℕ))) = 1 := by
    norm_num
  rw [hlhs] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete admissible-regime (`ε = 0`, `δ = 0` and `δ = 1 / 3`) witness for
`freqMoment_multiPass_space_lower_bound` and `freqMoment_onePass_rpow_lower_bound`. -/
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 8) ℝ) (b : ℕ),
      μ.SpaceLE 16 b ∧
      μ.Solves (1 / 3) (fun s y => |y - freqMoment 3 s| ≤ (0 : ℝ) * freqMoment 3 s) 16 ∧
      (8 : ℝ) ^ (1 - 2 / (3 : ℝ)) ≤ 864 * ((b + 1 : ℕ) : ℝ) ∧
      (2 / 3 : ℝ) ≤ ((1 * 3 - 1) * b + 1 : ℕ) := by
  let A : Algorithm (List (Fin 8)) (Fin 8) ℝ :=
    { init := [], update := fun q a => q ++ [a], output := fun s => (freqMoment 3 s : ℝ) }
  have hstate (s : List (Fin 8)) : A.state s = s := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s a ih =>
      rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil, ih]
  have hrun (s : List (Fin 8)) : A.run s = (freqMoment 3 s : ℝ) := by
    rw [Algorithm.run, hstate]
  have hsp : A.SpaceLE 16 (4 * 16) := by
    have hcard :
        Fintype.card (Fin 16 → Option (Fin 8)) ≤ Fintype.card (Cslib.BitString (4 * 16)) := by
      simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
      norm_num
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun s => e (fun i : Fin 16 => s[i.val]?), ?_⟩
    rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ h
    rw [hstate, hstate] at h ⊢
    have heq := e.injective h
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < 16
    · exact congrFun heq ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  let μ : Randomized (List (Fin 8)) (Fin 8) ℝ := PMF.pure A
  have hsol0 : μ.Solves (0 : ℝ) (fun s y => |y - freqMoment 3 s| ≤ (0 : ℝ) * freqMoment 3 s) 16 :=
    Randomized.solves_pure A fun s _ => by rw [hrun]; simp
  have hsol : μ.Solves (1 / 3) (fun s y => |y - freqMoment 3 s| ≤ (0 : ℝ) * freqMoment 3 s) 16 :=
    hsol0.mono (by norm_num) le_rfl
  have hspR : μ.SpaceLE 16 (4 * 16) := Randomized.spaceLE_pure hsp
  have h1 := freqMoment_onePass_rpow_lower_bound (n := 8) (k := 3) (b := 4 * 16)
    le_rfl (by omega) le_rfl (by norm_num) μ hspR hsol
  have h2 := freqMoment_multiPass_space_lower_bound (n := 8) (k := 3) (p := 1) (t := 3) (m := 16)
    (b := 4 * 16) (by omega) one_pos (by omega) (by omega) (by omega)
    (ε := 0) (δ := 0) le_rfl (by norm_num) le_rfl (by norm_num)
    (μ.map Algorithm.toMultiPass) (MultiPass.Randomized.spaceLE_map_toMultiPass hspR)
    (MultiPass.Randomized.solves_map_toMultiPass hsol0)
  have hlhs : ((8 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (3 : ℕ))) = 2 / 3 := by
    norm_num
  rw [hlhs] at h2
  exact ⟨List (Fin 8), μ, 4 * 16, hspR, hsol, h1, h2⟩
