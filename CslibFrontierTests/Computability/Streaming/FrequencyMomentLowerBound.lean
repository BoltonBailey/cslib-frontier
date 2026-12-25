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

/-! ### Total-domain vs. unique-intersection promise witnesses for `NIH.disjointness` -/

/-- Concrete strictly multiparty (`t = 4`, `n = 16`, `ε = 0`) positive witness for
`NIH.uniqueDisjoint_ecomplexity_ge` and `NIH.disjointness_ecomplexityFun_ge`. -/
example :
    ENNReal.ofReal 1 ≤ (ViewProtocol.PublicCoin.ecomplexity NIH.view (0 : ℝ)
        (fun x b => NIH.disjointness 4 16 x = b) (NIH.UniqueDisjointDomain 4 16) : ℝ≥0∞) ∧
    ENNReal.ofReal 1 ≤
      (ViewProtocol.PublicCoin.ecomplexityFun NIH.view (0 : ℝ) (NIH.disjointness 4 16) : ℝ≥0∞) := by
  have h1 := NIH.uniqueDisjoint_ecomplexity_ge (t := 4) (by omega) 16 (ε := 0) le_rfl (by norm_num)
  have h2 := NIH.disjointness_ecomplexityFun_ge (t := 4) (by omega) 16 (ε := 0) le_rfl (by norm_num)
  have hlhs : ((16 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (4 : ℕ))) = 1 := by
    norm_num
  rw [hlhs] at h1 h2
  exact ⟨h1, h2⟩

/-- On `NIH.UniqueDisjointDomain 8 1`, a 2-bit deterministic NIH protocol (players `0` and `1` send
their single bit) solves `NIH.disjointness 8 1` with zero error, witnessing that the promise
complexity does not grow with `t`. -/
example :
    ViewProtocol.PublicCoin.ecomplexity NIH.view (0 : ℝ)
      (fun x b => NIH.disjointness 8 1 x = b) (NIH.UniqueDisjointDomain 8 1) ≤ 2 := by
  let p : ViewProtocol (fun _ : Fin 8 => Cslib.BitString 1) Bool :=
    .speak 0 (fun v => v 0) (.output true)
      (.speak 1 (fun v => v 0) (.output true) (.output false))
  have hdet : p.Solves NIH.view (fun x b => NIH.disjointness 8 1 x = b)
      (NIH.UniqueDisjointDomain 8 1) := by
    intro x hx
    cases h0 : x 0 0
    · simp only [p, ViewProtocol.run_speak, NIH.view_apply, h0, Bool.cond_false,
        ViewProtocol.run_output, NIH.disjointness, decide_eq_true_eq]
      intro i
      rw [Fin.eq_zero i]
      exact ⟨0, h0⟩
    · cases h1 : x 1 0
      · simp only [p, ViewProtocol.run_speak, NIH.view_apply, h0, h1, Bool.cond_true,
          Bool.cond_false, ViewProtocol.run_output, NIH.disjointness, decide_eq_true_eq]
        intro i
        rw [Fin.eq_zero i]
        exact ⟨1, h1⟩
      · simp only [p, ViewProtocol.run_speak, NIH.view_apply, h0, h1, Bool.cond_true,
          ViewProtocol.run_output, NIH.disjointness, decide_eq_false_iff_not, not_forall]
        rcases hx.1 0 with huniq | hall
        · exact absurd (huniq 0 1 h0 h1) (by decide)
        · exact ⟨0, fun ⟨j, hj⟩ => Bool.false_ne_true (hj.symm.trans (hall j))⟩
  exact (ViewProtocol.PublicCoin.ecomplexity_le_depth
    (ViewProtocol.PublicCoin.solves_pure hdet le_rfl)).trans_eq
    (by rw [ViewProtocol.PublicCoin.depth_pure]; rfl)

/-- Embed a `2`-party input into `t ≥ 2` players by fixing players `j ≥ 2` to `fun _ => true`. -/
private def embedTwo {t n : ℕ} (x : Fin 2 → Cslib.BitString n) : Fin t → Cslib.BitString n :=
  fun j => if h : j.val < 2 then x ⟨j.val, h⟩ else fun _ => true

/-- Short-circuit every node spoken by player `j ≥ 2` using the fixed input `fun _ => true`. -/
private def restrictToTwo {t n : ℕ} :
    ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool →
      ViewProtocol (fun _ : Fin 2 => Cslib.BitString n) Bool
  | .output z => .output z
  | .speak j send p₀ p₁ =>
      if h : j.val < 2 then
        .speak ⟨j.val, h⟩ send (restrictToTwo p₀) (restrictToTwo p₁)
      else
        cond (send (fun _ => true)) (restrictToTwo p₁) (restrictToTwo p₀)

private theorem depth_restrictToTwo_le {t n : ℕ}
    (p : ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool) :
    (restrictToTwo p).depth ≤ p.depth := by
  induction p with
  | output _ => exact le_rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
      simp only [restrictToTwo]
      split_ifs with h
      · simp only [ViewProtocol.depth_speak]; omega
      · cases send (fun _ => true) <;> simp only [Bool.cond_false, Bool.cond_true,
          ViewProtocol.depth_speak] <;> omega

private theorem run_restrictToTwo {t n : ℕ}
    (p : ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool)
    (x : Fin 2 → Cslib.BitString n) :
    (restrictToTwo p).run NIH.view x = p.run NIH.view (embedTwo x) := by
  induction p with
  | output _ => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
      simp only [restrictToTwo, ViewProtocol.run_speak, NIH.view_apply, embedTwo]
      split_ifs with h
      · simp only [ViewProtocol.run_speak, NIH.view_apply]
        cases send (x ⟨j.val, h⟩) <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]
      · cases send (fun _ => true) <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]

private theorem disjointness_embedTwo {t n : ℕ} (ht : 2 ≤ t) (x : Fin 2 → Cslib.BitString n) :
    NIH.disjointness t n (embedTwo x) = NIH.disjointness 2 n x := by
  simp only [NIH.disjointness, decide_eq_decide]
  refine forall_congr' fun i => ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · by_cases h : j.val < 2
    · exact ⟨⟨j.val, h⟩, by simpa only [embedTwo, dite_eq_left h] using hj⟩
    · simp only [embedTwo, dite_eq_right h] at hj
      exact Bool.noConfusion hj
  · exact ⟨⟨j.val, by omega⟩, by simpa only [embedTwo, dite_eq_left j.isLt] using hj⟩

private theorem solves_map_restrictToTwo {t n : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    {π : ViewProtocol.PublicCoin (fun _ : Fin t => Cslib.BitString n) Bool}
    (hsol : π.Solves NIH.view ε (fun x b => NIH.disjointness t n x = b) Set.univ) :
    ViewProtocol.PublicCoin.Solves NIH.view (π.map restrictToTwo) ε
      (fun x b => NIH.disjointness 2 n x = b) (NIH.UniqueDisjointDomain 2 n) :=
  ViewProtocol.PublicCoin.solves_iff.mpr fun x _ => by
    have h := ViewProtocol.PublicCoin.solves_iff.mp hsol (embedTwo x) trivial
    rw [ViewProtocol.PublicCoin.errorProb_eq, Cslib.Probability.PMF.errorProb_map]
    rw [ViewProtocol.PublicCoin.errorProb_eq] at h
    simpa only [Cslib.Probability.PMF.errorProb, run_restrictToTwo,
      ← disjointness_embedTwo ht x] using h

private theorem depth_map_restrictToTwo_le {t n : ℕ}
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => Cslib.BitString n) Bool) :
    ViewProtocol.PublicCoin.depth (π.map restrictToTwo) ≤ π.depth :=
  ViewProtocol.PublicCoin.depth_le_iff.mpr fun q hq => by
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    exact (Nat.cast_le.mpr (depth_restrictToTwo_le p)).trans
      (ViewProtocol.PublicCoin.depth_le_depth hp)

/-- Negative witness for the factor-of-`t` optimality gap of `NIH.disjointness_ecomplexityFun_ge`
on total `Set.univ` at `t = n = 16`, `ε = 0` and at `t = n = 1440`, `ε = 1 / 3`: fixing players
`j ≥ 2` to `fun _ => true` forces total complexity `≥ 2` (at `n = 16, ε = 0`) and `≥ 10` (at
`n = 1440, ε = 1 / 3`), while `NIH.disjointness_ecomplexityFun_ge` yields only `1 / 4` (at `ε = 0`)
and `< 1 / 4` (at `ε = 1 / 3`). -/
example :
    ENNReal.ofReal 2 ≤
      (ViewProtocol.PublicCoin.ecomplexityFun NIH.view (0 : ℝ) (NIH.disjointness 16 16) : ℝ≥0∞) ∧
    ((16 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (16 : ℕ))) = 1 / 4 ∧
    (10 : ENat) ≤
      ViewProtocol.PublicCoin.ecomplexityFun NIH.view (1 / 3 : ℝ) (NIH.disjointness 1440 1440) ∧
    ((1440 : ℕ) : ℝ) *
      ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / (4 * (1440 : ℕ))) < 1 / 4 := by
  have h16 : ENNReal.ofReal 2 ≤
      (ViewProtocol.PublicCoin.ecomplexityFun NIH.view (0 : ℝ)
        (NIH.disjointness 16 16) : ℝ≥0∞) := by
    have h2 := NIH.uniqueDisjoint_ecomplexity_ge (t := 2) le_rfl 16 (ε := 0) le_rfl (by norm_num)
    have hlhs : ((16 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (2 : ℕ))) = 2 := by
      norm_num
    rw [hlhs] at h2
    refine h2.trans ?_
    exact_mod_cast ViewProtocol.PublicCoin.le_ecomplexity_iff.mpr fun π hsol =>
      (ViewProtocol.PublicCoin.ecomplexity_le_depth
        (solves_map_restrictToTwo (by omega) hsol)).trans (depth_map_restrictToTwo_le π)
  have h1440 : (10 : ENat) ≤
      ViewProtocol.PublicCoin.ecomplexityFun NIH.view (1 / 3 : ℝ) (NIH.disjointness 1440 1440) := by
    rw [ViewProtocol.PublicCoin.ecomplexityFun, ViewProtocol.PublicCoin.le_ecomplexity_iff]
    intro π hsol
    cases hc : π.depth with
    | top => exact le_top
    | coe c =>
      have hdepth' : ViewProtocol.PublicCoin.depth (π.map restrictToTwo) ≤ c :=
        (depth_map_restrictToTwo_le π).trans_eq hc
      have hle := NIH.le_depth_of_solves_uniqueDisjoint_one_third (t := 2) (n := 1440) le_rfl
        (π.map restrictToTwo) (solves_map_restrictToTwo (by omega) hsol) hdepth'
      exact_mod_cast (by omega : 10 ≤ c)
  have hweak : ((1440 : ℕ) : ℝ) *
      ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / (4 * (1440 : ℕ))) < 1 / 4 := by
    have hsq : (Real.sqrt (1 - 1 / 3 : ℝ) - Real.sqrt (1 / 3)) ^ 2 < 1 := by
      have hpos : (0 : ℝ) < Real.sqrt (1 - 1 / 3) * Real.sqrt (1 / 3) := by positivity
      rw [sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      linarith
    have hsimp : ((1440 : ℕ) : ℝ) *
        ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / (4 * (1440 : ℕ))) =
        (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4 := by
      ring
    linarith
  exact ⟨h16, by norm_num, h1440, hweak⟩

/-- Players who speak along the execution path of `p` on input `x`. -/
private def spokenOn {t n : ℕ} :
    ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool →
      (Fin t → Cslib.BitString n) → Finset (Fin t)
  | .output _, _ => ∅
  | .speak j send p₀ p₁, x => insert j (cond (send (x j)) (spokenOn p₁ x) (spokenOn p₀ x))

private theorem card_spokenOn_le_depth {t n : ℕ}
    (p : ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool)
    (x : Fin t → Cslib.BitString n) :
    (spokenOn p x).card ≤ p.depth := by
  induction p with
  | output _ => simp only [spokenOn, Finset.card_empty, ViewProtocol.depth_output, le_rfl]
  | speak j send p₀ p₁ ih₀ ih₁ =>
      simp only [spokenOn, ViewProtocol.depth_speak]
      refine (Finset.card_insert_le _ _).trans ?_
      cases send (x j) <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

private theorem run_update_of_notMem_spokenOn {t n : ℕ}
    (p : ViewProtocol (fun _ : Fin t => Cslib.BitString n) Bool)
    (x : Fin t → Cslib.BitString n) {k : Fin t} (hk : k ∉ spokenOn p x) (y : Cslib.BitString n) :
    p.run NIH.view (Function.update x k y) = p.run NIH.view x := by
  induction p with
  | output _ => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
      simp only [spokenOn, Finset.mem_insert, not_or] at hk
      have hj : Function.update x k y j = x j := Function.update_of_ne (Ne.symm hk.1) y x
      simp only [ViewProtocol.run_speak, NIH.view_apply, hj]
      cases hbit : send (x j)
      · simp only [hbit, Bool.cond_false] at hk ⊢
        exact ih₀ hk.2
      · simp only [hbit, Bool.cond_true] at hk ⊢
        exact ih₁ hk.2

/-- Negative witness for the `t`-gap at `n = 1`, `t = 8`, `ε = 0`: total `NIH.disjointness 8 1`
(8-party NAND) requires depth at least `8`, whereas `NIH.UniqueDisjointDomain 8 1` has depth `≤ 2`
and `NIH.disjointness_ecomplexityFun_ge` yields only `1 / 32`. -/
example :
    (8 : ENat) ≤ ViewProtocol.PublicCoin.ecomplexityFun NIH.view (0 : ℝ) (NIH.disjointness 8 1) ∧
    ((1 : ℕ) : ℝ) * ((Real.sqrt (1 - 0) - Real.sqrt 0) ^ 2 / (4 * (8 : ℕ))) = 1 / 32 := by
  refine ⟨?_, by norm_num⟩
  rw [ViewProtocol.PublicCoin.ecomplexityFun, ViewProtocol.PublicCoin.le_ecomplexity_iff]
  intro π hsol
  obtain ⟨p, hp⟩ := π.support_nonempty
  have hrun (x : Fin 8 → Cslib.BitString 1) : p.run NIH.view x = NIH.disjointness 8 1 x := by
    by_contra hne
    have herr := ViewProtocol.PublicCoin.solves_iff.mp hsol x trivial
    rw [ViewProtocol.PublicCoin.errorProb_eq, Cslib.Probability.PMF.errorProb] at herr
    let S : Set (ViewProtocol (fun _ : Fin 8 => Cslib.BitString 1) Bool) :=
      {q | ¬NIH.disjointness 8 1 x = q.run NIH.view x}
    have hmem : p ∈ S := fun heq => hne heq.symm
    have hle : π p ≤ π.toOuterMeasure S := by
      rw [PMF.toOuterMeasure_apply, ← Set.indicator_of_mem hmem π]
      exact le_tsum (S.indicator π) p
    have htop : π.toOuterMeasure S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <| by
        rw [PMF.toOuterMeasure_apply, ← π.tsum_coe]
        exact tsum_le_tsum fun q => Set.indicator_le_self S π q
    have hpos : (0 : ℝ) < (π p).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp hp) (PMF.apply_ne_top _ _)
    have hto : (π p).toReal ≤ (π.toOuterMeasure S).toReal := ENNReal.toReal_mono htop hle
    linarith
  let allTrue : Fin 8 → Cslib.BitString 1 := fun _ _ => true
  have hall : ∀ k : Fin 8, k ∈ spokenOn p allTrue := fun k => by
    by_contra hk
    have h1 := hrun allTrue
    have h2 := hrun (Function.update allTrue k (fun _ => false))
    rw [run_update_of_notMem_spokenOn p allTrue hk] at h2
    have hdisj1 : NIH.disjointness 8 1 allTrue = false := by decide
    have hdisj2 : NIH.disjointness 8 1 (Function.update allTrue k (fun _ => false)) = true := by
      simp only [NIH.disjointness, decide_eq_true_eq]
      intro i
      exact ⟨k, by simp⟩
    exact Bool.false_ne_true (hdisj1.symm.trans (h1.symm.trans (h2.trans hdisj2)))
  have hcard : 8 ≤ (spokenOn p allTrue).card := by
    have hsub : (Finset.univ : Finset (Fin 8)) ⊆ spokenOn p allTrue := fun k _ => hall k
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr (hcard.trans (card_spokenOn_le_depth p allTrue))).trans
    (ViewProtocol.PublicCoin.depth_le_depth hp)

/-! ### Time-homogeneous `Streaming.Randomized` vs. online fresh-coin separation -/

/-- Model separation (`α = Unit`, `β = Bool`, `b = 1`): every 1-bit time-homogeneous
`Streaming.Randomized` distribution with `Pr[run [] = true] = 0` satisfies
`Pr[run (replicate 100 ()) = true] ≤ Pr[run [()] = true]`, whereas the 2-state online fresh-coin
Bernoulli(`1 / 100`) chain reaches absorbing state `true` with probability `0` on `[]`, `1 / 100`
on `[()]`, and `1 - (99 / 100) ^ 100 > 6 / 10 > 1 / 100` on `replicate 100 ()`. -/
example {σ : Type*} (μ : Randomized σ Unit Bool) (hSpace : μ.SpaceLE 100 1)
    (hNil : (μ.toOuterMeasure {A | A.run [] = true}).toReal = 0) :
    (μ.toOuterMeasure {A | A.run (List.replicate 100 ()) = true}).toReal ≤
      (μ.toOuterMeasure {A | A.run [()] = true}).toReal ∧
    (6 / 10 : ℝ) < 1 - (99 / 100 : ℝ) ^ 100 := by
  have hpow : ((99 / 100 : ℝ) ^ 10) ^ 10 < (91 / 100 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
  rw [← pow_mul] at hpow
  refine ⟨?_, by linarith [show (91 / 100 : ℝ) ^ 10 < 4 / 10 by norm_num]⟩
  have htop : ∀ S : Set (Algorithm σ Unit Bool), μ.toOuterMeasure S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
      exact tsum_le_tsum fun B => Set.indicator_le_self S μ B
  have hsub : {A : Algorithm σ Unit Bool | A.run (List.replicate 100 ()) = true} ∩ μ.support ⊆
      {A | A.run [()] = true} := by
    rintro A ⟨hA100, hAsupp⟩
    have hA0 : A.run [] = false := by
      cases h0 : A.run [] with
      | false => rfl
      | true =>
        let S : Set (Algorithm σ Unit Bool) := {B | B.run [] = true}
        have hpos : (0 : ℝ) < (μ A).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp hAsupp) (PMF.apply_ne_top _ _)
        have hle : μ A ≤ μ.toOuterMeasure S := by
          rw [PMF.toOuterMeasure_apply, ← Set.indicator_of_mem (show A ∈ S from h0) μ]
          exact le_tsum (S.indicator μ) A
        linarith [ENNReal.toReal_mono (htop S) hle]
    obtain ⟨enc, henc⟩ := hSpace A hAsupp
    have hne100 : A.state (List.replicate 100 ()) ≠ A.state [] := fun heq =>
      Bool.noConfusion ((hA100.symm.trans (congrArg A.output heq)).trans hA0)
    have hne1 : A.state [()] ≠ A.state [] := fun heq => by
      have hconst : ∀ k : ℕ, A.state (List.replicate k ()) = A.state [] := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ', Algorithm.state_append, ih, Algorithm.stateFrom_cons,
            Algorithm.stateFrom_nil]
          exact heq
      exact hne100 (hconst 100)
    have hr0 : A.state [] ∈ A.reachable 100 := A.state_mem_reachable (by simp)
    have hr1 : A.state [()] ∈ A.reachable 100 := A.state_mem_reachable (by simp)
    have hr100 : A.state (List.replicate 100 ()) ∈ A.reachable 100 :=
      A.state_mem_reachable (by simp)
    have heq_enc : enc (A.state (List.replicate 100 ())) = enc (A.state [()]) := by
      funext i
      rw [Fin.eq_zero i]
      have h01 : enc (A.state [()]) 0 ≠ enc (A.state []) 0 := fun h =>
        hne1 (henc hr1 hr0 (funext fun j => Fin.eq_zero j ▸ h))
      have h0100 : enc (A.state (List.replicate 100 ())) 0 ≠ enc (A.state []) 0 := fun h =>
        hne100 (henc hr100 hr0 (funext fun j => Fin.eq_zero j ▸ h))
      cases h0' : enc (A.state []) 0 <;> cases h1' : enc (A.state [()]) 0 <;>
        cases h100' : enc (A.state (List.replicate 100 ())) 0 <;> simp_all
    exact (congrArg A.output (henc hr100 hr1 heq_enc)).symm.trans hA100
  refine ENNReal.toReal_mono (htop _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun A => ?_
  by_cases hAsupp : A ∈ μ.support
  · by_cases hA : A.run (List.replicate 100 ()) = true
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hsub ⟨hA, hAsupp⟩)]
    · rw [Set.indicator_of_notMem hA]
      exact zero_le
  · have h0 : μ A = 0 := not_not.mp ((PMF.mem_support_iff ..).not.mp hAsupp)
    simp only [Set.indicator, h0, ite_self, le_refl]

/-- High-pass `F_k` boundary (`k = 3`, `n = 10 ^ 18`, `p = 100`, `m = 2 * n`):
`freqMoment_multiPass_rpow_lower_bound` forces `12 ≤ b` in `MultiPass.Randomized`, whereas storing
a `(pass, pos)` counter in `Fin p × Fin (m + 1)` requires `68` bits
(`2 ^ 67 < p * (m + 1) < 2 ^ 68`), making the deduced bound `b + 68 ≥ 12` vacuous for online
fresh-coin algorithms. -/
example {σ : Type*} {b : ℕ} (μ : MultiPass.Randomized σ (Fin (10 ^ 18)) ℝ)
    (hSpace : μ.SpaceLE 100 (2 * 10 ^ 18) b)
    (hSolves : μ.Solves 100 (1 / 3)
      (fun s y => |y - freqMoment 3 s| ≤ (0 : ℝ) * freqMoment 3 s) (2 * 10 ^ 18)) :
    12 ≤ b ∧ 2 ^ 67 < 100 * (2 * 10 ^ 18 + 1) ∧ 100 * (2 * 10 ^ 18 + 1) < 2 ^ 68 := by
  have hlb := freqMoment_multiPass_rpow_lower_bound (n := 10 ^ 18) (k := 3) (p := 100) (b := b)
    le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) μ hSpace hSolves
  have hlhs : ((10 ^ 18 : ℕ) : ℝ) ^ (1 - 2 / ((3 : ℕ) : ℝ)) = ((10 ^ 6 : ℕ) : ℝ) := by
    rw [show (1 - 2 / ((3 : ℕ) : ℝ)) = (1 / 3 : ℝ) by norm_num,
      show ((10 ^ 18 : ℕ) : ℝ) = ((10 ^ 6 : ℕ) : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hlhs] at hlb
  have hnat : 10 ^ 6 ≤ 864 * (100 * b + 1) := by exact_mod_cast hlb
  exact ⟨by omega, by norm_num, by norm_num⟩
