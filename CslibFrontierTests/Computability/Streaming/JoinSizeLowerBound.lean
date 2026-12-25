/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Streaming.JoinSizeLowerBound
import CslibFrontier.Computability.Streaming.JoinSize
import CslibFrontier.Computability.Streaming.MisraGries
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for AGMS join-size, heavy-hitter, and seed-charged `F₀`/`F_k` streaming lower bounds

Concrete, non-vacuous client instantiations of the headline streaming space lower bounds
(with exact-history `PMF.pure` solvers, a two-sided `joinSketchRandom` vs.
`joinSize_inv_sq_space_lower_bound` witness, boundary `ε = 0` and `n < k` checks, a multi-seed
`s = 1` witness, `MisraGries.spaceLE_misraGries` simultaneous and for-each union-bound witnesses,
and a `k = 1, n = 64, b = 2` negative witness separating for-each `1 / 3` from simultaneous
point-query lower bounds).
-/

public section

namespace CslibFrontierTests.Streaming.JoinSizeLowerBound

open Cslib.Streaming

private def exactAlg {α β : Type} (f : List α → β) : Algorithm (List α) α β :=
  { init := [], update := fun q a => q ++ [a], output := f }

private theorem exactAlg_state {α β : Type} (f : List α → β) (s : List α) :
    (exactAlg f).state s = s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil, ih]
    rfl

private theorem exactAlg_run {α β : Type} (f : List α → β) (s : List α) :
    (exactAlg f).run s = f s := by
  rw [Algorithm.run, exactAlg_state]
  rfl

private theorem exactAlg_spaceLE {α β : Type} [Fintype α] (f : List α → β) {m k : ℕ}
    (hk : Fintype.card α + 1 ≤ 2 ^ k) : (exactAlg f).SpaceLE m (k * m) := by
  have hcard : Fintype.card (Fin m → Option α) ≤ Fintype.card (Cslib.BitString (k * m)) := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    calc (Fintype.card α + 1) ^ m ≤ (2 ^ k) ^ m := Nat.pow_le_pow_left hk m
      _ = 2 ^ (k * m) := (pow_mul 2 k m).symm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun s => e (fun i : Fin m => s[i.val]?), ?_⟩
  rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ h
  rw [exactAlg_state, exactAlg_state] at h ⊢
  have heq : (fun i : Fin m => t₁[i.val]?) = (fun i : Fin m => t₂[i.val]?) := e.injective h
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < m
  · exact congrFun heq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Concrete exact-history witness for `joinSize_sanity_space_lower_bound` above `B = M`, with
`M = 2 ^ 14` tuples per relation and sanity bound `B = 4 * M = 2 ^ 16`: the bound is
`M ^ 2 / (4 * B) = 1024 ≤ 50 * b + 132`, while a bound of order `M / √B = 64` would say nothing. -/
theorem witness_joinSize_sanity :
    ∃ (σ : Type) (μ : Randomized σ (Fin 4096 ⊕ Fin 4096) ℝ),
      μ.Solves (1 / 3) (fun s ans =>
        2 ^ 16 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
          |ans - joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?)| ≤
            (1 / 100 : ℝ) * joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?))
        (2 * 2 ^ 14) ∧
      μ.SpaceLE (2 ^ 14) (14 * 2 ^ 14) ∧
      ∀ b, μ.SpaceLE (2 ^ 14) b → 18 ≤ b := by
  let A := exactAlg fun s : List (Fin 4096 ⊕ Fin 4096) =>
    (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)
  let μ : Randomized (List (Fin 4096 ⊕ Fin 4096)) (Fin 4096 ⊕ Fin 4096) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      2 ^ 16 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
        |ans - joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?)| ≤
          (1 / 100 : ℝ) * joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?))
      (2 * 2 ^ 14) := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run, sub_self, abs_zero]
    exact fun _ => by positivity
  have hsp : μ.SpaceLE (2 ^ 14) (14 * 2 ^ 14) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num))
  refine ⟨List (Fin 4096 ⊕ Fin 4096), μ, hsol, hsp, fun b hb => ?_⟩
  have h := joinSize_sanity_space_lower_bound (by norm_num) μ hsol hb
  rw [Fintype.card_fin] at h
  norm_num at h
  omega

-- Two-signature specialization of the asymptotic step `joinSize_sanity_signature_lower_bound`: a
-- fixed signature `Φ` for both relations, a randomized pairing function `D`, relative error `1%`
-- with probability `99%` (still yielding only `n ^ 2 / (4 * B) ≤ 50 * b + 132`, not Theorem 4.3's
-- finite `(n - √B)² / B` bound).
example {α : Type} [Fintype α] [DecidableEq α] {n B b : ℕ} (hB : n ≤ B)
    (hα : n ^ 2 / (4 * B) ≤ Fintype.card α) (Φ : List α → Cslib.BitString b)
    (D : PMF (Cslib.BitString b → Cslib.BitString b → ℝ))
    (hD : ∀ F G : List α, F.length = n → G.length = n → B ≤ joinSize F G →
      (D.toOuterMeasure {d | ¬ |d (Φ F) (Φ G) - joinSize F G| ≤ 1 / 100 * joinSize F G}).toReal ≤
        1 / 100) :
    n ^ 2 / (4 * B) ≤ 50 * b + 132 := by
  have h := joinSize_sanity_signature_lower_bound (M := n) (B := B) (ε := 1 / 100) (by norm_num)
    (D.map fun d => (Φ, fun m G => d m (Φ G))) fun F G hF hG hJ => by
      rw [PMF.toOuterMeasure_map_apply]
      exact (hD F G hF hG hJ).trans (by norm_num)
  rwa [max_eq_left hB, min_eq_right hα] at h

-- Concrete exact-history witness for `joinSize_multiplicative_space_lower_bound`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 800 ⊕ Fin 800) ℝ),
      μ.Solves (1 / 3) (fun s ans =>
        (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) / 2 ≤ ans ∧
        ans ≤ 2 * (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)) 1600 ∧
      μ.SpaceLE 800 (11 * 800) ∧
      ∀ b, μ.SpaceLE 800 b → 14 ≤ b := by
  let A := exactAlg fun s : List (Fin 800 ⊕ Fin 800) =>
    (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)
  let μ : Randomized (List (Fin 800 ⊕ Fin 800)) (Fin 800 ⊕ Fin 800) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) / 2 ≤ ans ∧
      ans ≤ 2 * (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)) 1600 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run]
    have hnn : (0 : ℝ) ≤ (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) :=
      Nat.cast_nonneg _
    constructor <;> linarith
  have hsp : μ.SpaceLE 800 (11 * 800) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num))
  refine ⟨List (Fin 800 ⊕ Fin 800), μ, hsol, hsp, fun b hb => ?_⟩
  have h := joinSize_multiplicative_space_lower_bound (α := Fin 800) (C := 2) (by norm_num) μ
    (by simpa [Fintype.card_fin] using hsol) (by simpa [Fintype.card_fin] using hb)
  rw [Fintype.card_fin] at h
  omega

-- Concrete exact-history witness for `joinSize_approx_space_lower_bound` (including `ε = 0`).
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 60000 ⊕ Fin 60000) ℝ),
      μ.Solves (1 / 3) (fun s ans =>
        |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
          (0 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) 60000 ∧
      μ.SpaceLE 30000 (17 * 30000) ∧
      ∀ b, μ.SpaceLE 30000 b → 2 ≤ b := by
  let A := exactAlg fun s : List (Fin 60000 ⊕ Fin 60000) =>
    (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)
  let μ : Randomized (List (Fin 60000 ⊕ Fin 60000)) (Fin 60000 ⊕ Fin 60000) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        (0 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) 60000 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run, sub_self, abs_zero]
    simp
  have hsp : μ.SpaceLE 30000 (17 * 30000) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num))
  refine ⟨List (Fin 60000 ⊕ Fin 60000), μ, hsol, hsp, fun b hb => ?_⟩
  have h := joinSize_approx_space_lower_bound (M := 60000) (N := 30000) (ε := 0)
    (by norm_num) (by norm_num) μ hsol hb
  omega

-- Concrete exact-history witness for `joinSize_inv_sq_space_lower_bound`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 80000 ⊕ Fin 80000) ℝ),
      μ.Solves (1 / 3) (fun s ans =>
        |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
          (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) 80000 ∧
      μ.SpaceLE 40000 (18 * 40000) ∧
      ∀ b, μ.SpaceLE 40000 b → 3 ≤ b := by
  let A := exactAlg fun s : List (Fin 80000 ⊕ Fin 80000) =>
    (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)
  let μ : Randomized (List (Fin 80000 ⊕ Fin 80000)) (Fin 80000 ⊕ Fin 80000) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) 80000 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run, sub_self, abs_zero]
    positivity
  have hsp : μ.SpaceLE 40000 (18 * 40000) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num))
  refine ⟨List (Fin 80000 ⊕ Fin 80000), μ, hsol, hsp, fun b hb => ?_⟩
  have h := joinSize_inv_sq_space_lower_bound (α := Fin 80000) (ε := 1 / 600) (by norm_num)
    (by
      simp only [Fintype.card_fin]
      norm_num) μ
    (by simpa only [Fintype.card_fin] using hsol) (by simpa only [Fintype.card_fin] using hb)
  have hgt : (2 : ℝ) < (b : ℝ) := by
    norm_num at h
    linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast hgt)

-- Concrete exact-history witnesses for seed-charged `F₂` and `F₀` lower bounds (`s = 0`).
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 256) ℝ),
      μ.Solves (1 / 3) (fun st ans =>
        |ans - (freqMoment 2 st : ℝ)| ≤ (1 / 10 : ℝ) * (freqMoment 2 st : ℝ)) 32 ∧
      μ.SpaceLE 16 (9 * 16) ∧
      (∃ S : Finset (Algorithm σ (Fin 256) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ 0) ∧
      ∀ b s, μ.SpaceLE 16 b →
        (∃ S : Finset (Algorithm σ (Fin 256) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ s) →
        4 ≤ b + s := by
  let A := exactAlg fun st : List (Fin 256) => (freqMoment 2 st : ℝ)
  let μ : Randomized (List (Fin 256)) (Fin 256) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun st ans =>
      |ans - (freqMoment 2 st : ℝ)| ≤ (1 / 10 : ℝ) * (freqMoment 2 st : ℝ)) 32 := by
    refine (Randomized.solves_pure A fun st _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run, sub_self, abs_zero]
    positivity
  have hsp : μ.SpaceLE 16 (9 * 16) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_fin]
      norm_num))
  have hseed0 : ∃ S : Finset (Algorithm (List (Fin 256)) (Fin 256) ℝ),
      μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ 0 := ⟨{A}, by simp [μ], by simp⟩
  refine ⟨List (Fin 256), μ, hsol, hsp, hseed0, fun b s hb hseed => ?_⟩
  have h := freqMoment_seedCharged_log_lower_bound (n := 256) (k := 2) (η := 1 / 10)
    (by decide) (by decide) (by norm_num) μ hsol hb hseed
  have h16 : ((256 / 16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  exact_mod_cast h

-- Two-sided candidate-set heavy-hitter witness pairing `misraGries 4` and
-- `MisraGries.spaceLE_misraGries` with `heavyHitters_randomized_space_lower_bound` on `Fin 64`
-- (`k = 2`), plus a boundary instantiation with `1 ≤ n < k`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 64) (Finset (Fin 64))),
      μ.Solves (1 / 3) (fun s T =>
        T.card ≤ 4 ∧ ∀ a : Fin 64, s.length < 4 * s.count a → a ∈ T) 2 ∧
      μ.SpaceLE 2 32 ∧
      ∀ b, μ.SpaceLE 2 b → 5 ≤ b := by
  let A : Algorithm (Multiset (Fin 64)) (Fin 64) (Finset (Fin 64)) :=
    (misraGries 4).reduce [] id fun f => Finset.univ.filter fun a => 0 < f a
  let μ : Randomized (Multiset (Fin 64)) (Fin 64) (Finset (Fin 64)) := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 4 ∧ ∀ a : Fin 64, s.length < 4 * s.count a → a ∈ T) 2 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    have heq : A.run s = ((misraGries 4).state s).toFinset := by
      ext a
      dsimp only [A]
      rw [Algorithm.run_reduce, List.nil_append, List.map_id]
      simp [Algorithm.run, misraGries, Multiset.count_pos]
    rw [heq]
    refine ⟨MisraGries.card_toFinset_state_le s, fun a ha => ?_⟩
    exact Multiset.mem_toFinset.mpr (MisraGries.mem_state_of_length_lt_mul_count (by omega))
  have hsp : μ.SpaceLE 2 32 := Randomized.spaceLE_pure (Algorithm.SpaceLE.reduce []
    (MisraGries.spaceLE_misraGries (by
      simp only [Fintype.card_fin]
      norm_num)) id _)
  refine ⟨Multiset (Fin 64), μ, hsol, hsp, fun b hb => ?_⟩
  have h := heavyHitters_randomized_space_lower_bound (n := 64) (k := 2) (by decide) (by decide)
    μ hsol hb
  rw [show ((64 : ℕ) : ℝ) / (4 * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  push_cast at h
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by linarith
  exact_mod_cast hb5

-- Boundary check: `heavyHitters_randomized_space_lower_bound` applies for `1 ≤ n < k`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 2) (Finset (Fin 2))),
      μ.Solves (1 / 3) (fun s T =>
        T.card ≤ 6 ∧ ∀ a : Fin 2, s.length < 6 * s.count a → a ∈ T) 3 ∧
      (3 : ℝ) * Real.logb 2 ((2 : ℝ) / (4 * (3 : ℝ))) - 1 ≤ (0 : ℝ) := by
  let A : Algorithm Unit (Fin 2) (Finset (Fin 2)) :=
    { init := (), update := fun _ _ => (), output := fun _ => Finset.univ }
  let μ : Randomized Unit (Fin 2) (Finset (Fin 2)) := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 6 ∧ ∀ a : Fin 2, s.length < 6 * s.count a → a ∈ T) 3 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    exact ⟨by simp [A, Algorithm.run], fun a _ => Finset.mem_univ a⟩
  have hsp : μ.SpaceLE 3 0 :=
    Randomized.spaceLE_pure ⟨fun _ => Fin.elim0, fun _ _ _ _ _ => rfl⟩
  exact ⟨Unit, μ, hsol, by
    simpa using heavyHitters_randomized_space_lower_bound (n := 2) (k := 3)
      (by decide) (by decide) μ hsol hsp⟩

-- Two-sided additive point-query heavy-hitter witness pairing `misraGries 4` and
-- `MisraGries.spaceLE_misraGries` with `heavyHitters_pointQuery_randomized_space_lower_bound` on
-- `Fin 64` (`k = 2`).
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 64) (Fin 64 → ℝ)),
      μ.Solves (1 / 3) (fun s est =>
        ∀ a : Fin 64, |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (2 : ℝ) + 1)) 2 ∧
      μ.SpaceLE 2 32 ∧
      ∀ b, μ.SpaceLE 2 b → 5 ≤ b := by
  let A : Algorithm (Multiset (Fin 64)) (Fin 64) (Fin 64 → ℝ) :=
    (misraGries 4).reduce [] id fun f a => (f a : ℝ)
  let μ : Randomized (Multiset (Fin 64)) (Fin 64) (Fin 64 → ℝ) := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s est =>
      ∀ a : Fin 64, |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (2 : ℝ) + 1)) 2 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    intro a
    simp only [A, Algorithm.run_reduce, List.nil_append, List.map_id]
    have hle : ((misraGries 4).run s a : ℝ) ≤ (s.count a : ℝ) := by
      exact_mod_cast MisraGries.run_le_count (k := 4) s a
    have hlo := MisraGries.count_sub_div_le_run (k := 4) s a
    rw [abs_of_nonpos (by linarith), neg_sub]
    norm_num at hlo ⊢
    linarith
  have hsp : μ.SpaceLE 2 32 := Randomized.spaceLE_pure (Algorithm.SpaceLE.reduce []
    (MisraGries.spaceLE_misraGries (by
      simp only [Fintype.card_fin]
      norm_num)) id _)
  refine ⟨Multiset (Fin 64), μ, hsol, hsp, fun b hb => ?_⟩
  have h := heavyHitters_pointQuery_randomized_space_lower_bound (n := 64) (k := 2)
    (by decide) (by decide) μ hsol hb
  rw [show ((64 : ℕ) : ℝ) / (4 * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  push_cast at h
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by linarith
  exact_mod_cast hb5

-- Positive witness for the union-bound corollary
-- `heavyHitters_pointQuery_forEach_randomized_space_lower_bound` on `Fin 64` (`k = 2`), and
-- negative/boundary witness (`k = 1`, `n = 64`, `b = 2`) showing that the weaker per-query
-- (for-each) `1 / 3` guarantee does NOT imply the `k * log₂ (n / (4 * k)) - 1 ≤ b` bound under
-- public-coin `Cslib.Streaming.Randomized`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 64) (Fin 64 → ℝ)),
      (∀ a : Fin 64, μ.Solves (1 / (3 * (64 : ℝ))) (fun s est =>
        |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (2 : ℝ) + 1)) 2) ∧
      μ.SpaceLE 2 32 ∧
      ∀ b, μ.SpaceLE 2 b → 5 ≤ b := by
  let A : Algorithm (Multiset (Fin 64)) (Fin 64) (Fin 64 → ℝ) :=
    (misraGries 4).reduce [] id fun f a => (f a : ℝ)
  let μ : Randomized (Multiset (Fin 64)) (Fin 64) (Fin 64 → ℝ) := PMF.pure A
  have hsol : ∀ a : Fin 64, μ.Solves (1 / (3 * (64 : ℝ))) (fun s est =>
      |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (2 : ℝ) + 1)) 2 := fun a => by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    simp only [A, Algorithm.run_reduce, List.nil_append, List.map_id]
    have hle : ((misraGries 4).run s a : ℝ) ≤ (s.count a : ℝ) := by
      exact_mod_cast MisraGries.run_le_count (k := 4) s a
    have hlo := MisraGries.count_sub_div_le_run (k := 4) s a
    rw [abs_of_nonpos (by linarith), neg_sub]
    norm_num at hlo ⊢
    linarith
  have hsp : μ.SpaceLE 2 32 := Randomized.spaceLE_pure (Algorithm.SpaceLE.reduce []
    (MisraGries.spaceLE_misraGries (by
      simp only [Fintype.card_fin]
      norm_num)) id _)
  refine ⟨Multiset (Fin 64), μ, hsol, hsp, fun b hb => ?_⟩
  have h := heavyHitters_pointQuery_forEach_randomized_space_lower_bound (n := 64) (k := 2)
    (by decide) (by decide) μ hsol hb
  rw [show ((64 : ℕ) : ℝ) / (4 * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  push_cast at h
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by linarith
  exact_mod_cast hb5

-- Negative/boundary witness (`k = 1`, `n = 64`, `b = 2`): uniform hashing into `Fin 3` gives a
-- public-coin `2`-bit streaming algorithm satisfying the per-query (for-each) `1 / 3` additive
-- point-query guarantee on streams of length at most `1`, while the simultaneous lower bound
-- `1 * log₂ (64 / 4) - 1 = 3 > 2` fails.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 64) (Fin 64 → ℝ)),
      (∀ a : Fin 64, μ.Solves (1 / 3) (fun s est =>
        |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (1 : ℝ) + 1)) 1) ∧
      μ.SpaceLE 1 2 ∧
      ¬ ((1 : ℝ) * Real.logb 2 ((64 : ℝ) / (4 * (1 : ℝ))) - 1 ≤ (2 : ℝ)) := by
  classical
  let alg (ω : Fin 64 → Fin 3) : Algorithm (Option (Fin 3)) (Fin 64) (Fin 64 → ℝ) :=
    { init := none, update := fun _ x => some (ω x),
      output := fun st a => match st with | none => 0 | some c => if ω a = c then 1 else 0 }
  let μ : Randomized (Option (Fin 3)) (Fin 64) (Fin 64 → ℝ) :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin 64 → Fin 3)).map alg
  refine ⟨Option (Fin 3), μ, ?_, ?_, ?_⟩
  · intro a s hs
    rw [Randomized.errorProb_map_uniformOfFintype]
    rcases s with _ | ⟨x, _ | ⟨_, _⟩⟩
    · rw [Finset.filter_eq_empty_iff.mpr fun ω _ => not_not.mpr (by
          simp only [alg, Algorithm.run, Algorithm.state, Algorithm.stateFrom_nil, List.count_nil,
            List.length_nil, Nat.cast_zero, sub_self, abs_zero, zero_div, le_refl]),
        Finset.dens_empty]
      norm_num
    · by_cases hax : a = x
      · subst hax
        rw [Finset.filter_eq_empty_iff.mpr fun ω _ => not_not.mpr (by
            simp only [alg, Algorithm.run, Algorithm.state, Algorithm.stateFrom_cons,
              Algorithm.stateFrom_nil, ↓reduceIte, List.count_cons_self, List.count_nil,
              List.length_singleton, Nat.cast_one]
            norm_num), Finset.dens_empty]
        norm_num
      · have hxa : x ≠ a := Ne.symm hax
        let g : ({b : Fin 64 // b ≠ a} → Fin 3) → (Fin 64 → Fin 3) :=
          fun f b => if h : b = a then f ⟨x, hxa⟩ else f ⟨b, h⟩
        have himg : Finset.univ.image g = Finset.univ.filter (fun ω : Fin 64 → Fin 3 =>
            ¬ |(alg ω).run [x] a - (([x].count a : ℕ) : ℝ)| ≤
              (([x].length : ℕ) : ℝ) / (2 * (1 : ℝ) + 1)) := by
          ext ω
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, alg,
            Algorithm.run, Algorithm.state, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil,
            List.count_cons, beq_iff_eq, hxa, ↓reduceIte, List.count_nil, add_zero,
            List.length_singleton, Nat.cast_zero, Nat.cast_one, sub_zero]
          refine ⟨fun ⟨f, hf⟩ => hf ▸ by
              simp only [g, dite_eq_left rfl, dite_eq_right hxa, ↓reduceIte]
              norm_num,
            fun hω => ⟨fun b => ω b.val, funext fun b => ?_⟩⟩
          by_cases hb : b = a
          · simp only [g, dite_eq_left hb]
            by_contra hne
            simp only [hb ▸ Ne.symm hne, ↓reduceIte] at hω
            exact hω (by norm_num)
          · simp only [g, dite_eq_right hb]
        rw [← himg, Finset.nnratCast_dens, Finset.card_image_of_injective _ (fun _ _ h =>
            funext fun ⟨b, hb⟩ => by simpa only [g, dite_eq_right hb] using congrFun h b),
          Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
        norm_num
    · simp only [List.length_cons] at hs
      omega
  · intro A hA
    rcases (PMF.support_map .. ▸ hA) with ⟨ω, _, rfl⟩
    let e := Fintype.equivOfCardEq (show Fintype.card (Option (Fin 3)) =
      Fintype.card (Cslib.BitString 2) by simp [Fintype.card_fin, Fintype.card_bool])
    exact ⟨e, fun _ _ _ _ h => e.injective h⟩
  · rw [show (64 : ℝ) / (4 * (1 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num

private def taggedDistinctAlg (flag : Bool) : Algorithm (Bool × List (Fin 256)) (Fin 256) ℝ :=
  { init := (flag, [])
    update := fun q a => (q.1, q.2 ++ [a])
    output := fun q => (q.2.toFinset.card : ℝ) }

private theorem taggedDistinctAlg_state (flag : Bool) (st : List (Fin 256)) :
    (taggedDistinctAlg flag).state st = (flag, st) := by
  induction st using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil, ih]
    rfl

private theorem taggedDistinctAlg_spaceLE (flag : Bool) :
    (taggedDistinctAlg flag).SpaceLE 16 (9 * 16) := by
  have hcard :
      Fintype.card (Fin 16 → Option (Fin 256)) ≤ Fintype.card (Cslib.BitString (9 * 16)) := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    calc (256 + 1) ^ 16 ≤ (2 ^ 9) ^ 16 := Nat.pow_le_pow_left (by norm_num) 16
      _ = 2 ^ (9 * 16) := (pow_mul 2 9 16).symm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun q => e (fun i : Fin 16 => q.2[i.val]?), ?_⟩
  rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ h
  rw [taggedDistinctAlg_state, taggedDistinctAlg_state] at h ⊢
  have heq : (fun i : Fin 16 => t₁[i.val]?) = (fun i : Fin 16 => t₂[i.val]?) := e.injective h
  refine Prod.ext rfl (List.ext_getElem? fun i => ?_)
  by_cases hi : i < 16
  · exact congrFun heq ⟨i, hi⟩
  · have h1 : (flag, t₁).2.length ≤ i := Nat.le_trans ht₁ (Nat.le_of_not_lt hi)
    have h2 : (flag, t₂).2.length ≤ i := Nat.le_trans ht₂ (Nat.le_of_not_lt hi)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

-- Multi-seed (`s = 1`, uniform over `Bool`) witness for
-- `distinctElements_seedCharged_log_lower_bound` on `Fin 256`: `2 ^ 1` supported deterministic
-- algorithms give `log₂ 16 = 4 ≤ b + 1`, so `3 ≤ b`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 256) ℝ),
      μ.Solves (1 / 3) (fun st ans =>
        |ans - (st.toFinset.card : ℝ)| ≤ (1 / 10 : ℝ) * (st.toFinset.card : ℝ)) 32 ∧
      μ.SpaceLE 16 (9 * 16) ∧
      (∃ S : Finset (Algorithm σ (Fin 256) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ 1) ∧
      ∀ b, μ.SpaceLE 16 b → 3 ≤ b := by
  classical
  let μ : Randomized (Bool × List (Fin 256)) (Fin 256) ℝ :=
    (Cslib.Probability.PMF.uniformOfFintype Bool).map taggedDistinctAlg
  have hsupp : ∀ A ∈ μ.support, A = taggedDistinctAlg false ∨ A = taggedDistinctAlg true := by
    intro A hA
    dsimp only [μ] at hA
    rw [PMF.support_map] at hA
    rcases hA with ⟨flag, _, rfl⟩
    cases flag <;> simp
  have hsol : μ.Solves (1 / 3) (fun st ans =>
      |ans - (st.toFinset.card : ℝ)| ≤ (1 / 10 : ℝ) * (st.toFinset.card : ℝ)) 32 := by
    intro st _
    have hzero : μ.toOuterMeasure {A | ¬ |A.run st - (st.toFinset.card : ℝ)| ≤
        (1 / 10 : ℝ) * (st.toFinset.card : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro A hA hnot
      apply hnot
      rcases hsupp A hA with rfl | rfl <;>
      · rw [Algorithm.run, taggedDistinctAlg_state]
        dsimp only [taggedDistinctAlg]
        rw [sub_self, abs_zero]
        positivity
    rw [Randomized.errorProb, hzero, ENNReal.toReal_zero]
    norm_num
  have hsp : μ.SpaceLE 16 (9 * 16) := fun A hA => by
    rcases hsupp A hA with rfl | rfl
    · exact taggedDistinctAlg_spaceLE false
    · exact taggedDistinctAlg_spaceLE true
  have hseed1 : ∃ S₀ : Finset (Algorithm (Bool × List (Fin 256)) (Fin 256) ℝ),
      μ.support ⊆ (S₀ : Set _) ∧ S₀.card ≤ 2 ^ 1 :=
    ⟨{taggedDistinctAlg false, taggedDistinctAlg true},
      fun A hA => by rcases hsupp A hA with rfl | rfl <;> simp,
      (Finset.card_le_two).trans (by decide)⟩
  refine ⟨Bool × List (Fin 256), μ, hsol, hsp, hseed1, fun b hb => ?_⟩
  have h := distinctElements_seedCharged_log_lower_bound (n := 256) (η := 1 / 10)
    (by decide) (by norm_num) μ hsol hb hseed1
  have h16 : ((256 / 16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by
    norm_num at h
    linarith
  exact_mod_cast hb3

private theorem sum_paritySign_eq_zero {α : Type*} [Fintype α] {m : ℕ}
    (e : α ≃ Fin (2 * m)) :
    ∑ y : α, (if (e y).val % 2 = 0 then (1 : ℤ) else -1) = 0 := by
  let pair : Fin m × Bool ≃ Fin (2 * m) :=
    { toFun := fun ⟨q, flag⟩ => ⟨2 * q.val + bif flag then 1 else 0, by
        have hq := q.isLt
        cases flag
        · simp
        · simp
          omega⟩
      invFun := fun i =>
        (⟨i.val / 2, by
            have := i.isLt
            omega⟩, decide (i.val % 2 = 1))
      left_inv := fun ⟨q, flag⟩ => by
        ext
        · cases flag
          · simp
          · simp
            omega
        · cases flag <;> simp
      right_inv := fun i => by
        ext
        dsimp only
        cases h : decide ((i : ℕ) % 2 = 1)
        · simp_all
          omega
        · simp_all
          omega }
  have hre : (∑ y : α, (if (e y).val % 2 = 0 then (1 : ℤ) else -1)) =
      ∑ p : Fin m × Bool, if (pair p).val % 2 = 0 then (1 : ℤ) else -1 := by
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp (pair.trans e.symm) fun y => if (e y).val % 2 = 0 then (1 : ℤ) else -1).symm
  rw [hre, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Fintype.sum_bool]
  have h0 : (pair (q, false)).val % 2 = 0 := by simp [pair]
  have h1 : (pair (q, true)).val % 2 ≠ 0 := by simp [pair]
  simp [h0, h1]

-- Two-sided AGMS witness pairing `joinSketchRandom` (`solves_joinSketchRandom` and
-- `spaceLE_joinSketchRandom`) over `GaloisField 2 17` (`|α| = 2 ^ 17`) with
-- `joinSize_inv_sq_space_lower_bound` at `ε = 1 / 600`.
example :
    ∃ (σ α : Type) (_ : Fintype α) (_ : DecidableEq α) (μ : Randomized σ (α ⊕ α) ℝ),
      1 / (5 * (1 / 600 : ℝ) ^ 2) ≤ (Fintype.card α : ℝ) ∧
      μ.Solves (1 / 3) (fun s ans =>
        |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
          (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (Fintype.card α) ∧
      μ.SpaceLE (Fintype.card α / 2) (18 * (4 * 10 * 2160000)) ∧
      ∀ b, μ.SpaceLE (Fintype.card α / 2) b → 3 ≤ b := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 17
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hcard : Fintype.card F = 2 ^ 17 := by
    change Fintype.card (GaloisField 2 17) = 2 ^ 17
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 17 (by decide)]
  let e : F ≃ Fin (2 * 2 ^ 16) := Fintype.equivFinOfCardEq (by simpa using hcard)
  let sgn : F → ℤ := fun y => if (e y).val % 2 = 0 then 1 else -1
  have hsq : ∀ y : F, sgn y ^ 2 = 1 := fun y => by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsum : ∑ y : F, sgn y = 0 := sum_paritySign_eq_zero e
  let μ := joinSketchRandom (α := F) (Cslib.Probability.polynomialHash : (Fin 4 → F) → F → F)
    sgn 10 2160000
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (Fintype.card F) :=
    solves_joinSketchRandom (r := 10) (k := 2160000)
      (Cslib.Probability.isKWiseIndependentHash_polynomialHash 4)
      hsq hsum (η := 1 / 600) (δ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) _
  have hpow : ∀ E : ℕ, (2 * (2 ^ 17 / 2) + 1) ^ E ≤ 2 ^ (18 * E) := fun E =>
    calc (2 * (2 ^ 17 / 2) + 1) ^ E ≤ (2 ^ 18) ^ E := Nat.pow_le_pow_left (by norm_num) E
      _ = 2 ^ (18 * E) := (pow_mul 2 18 E).symm
  have hsp : μ.SpaceLE (Fintype.card F / 2) (18 * (4 * 10 * 2160000)) := by
    refine spaceLE_joinSketchRandom (h := Cslib.Probability.polynomialHash)
      (fun y => by
        change |if (e y).val % 2 = 0 then (1 : ℤ) else -1| ≤ 1
        split_ifs <;> norm_num) ?_
    rw [hcard]
    exact hpow (4 * 10 * 2160000)
  refine ⟨JoinState (Fin 4 → F) 10 2160000, F, inferInstance, inferInstance, μ, ?_, hsol, hsp,
    fun b hb => ?_⟩
  · rw [hcard]
    norm_num
  · have h := joinSize_inv_sq_space_lower_bound (α := F) (ε := 1 / 600) (by norm_num)
      (by
        rw [hcard]
        norm_num) μ hsol hb
    have hgt : (2 : ℝ) < (b : ℝ) := by
      norm_num at h
      linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hgt)

end CslibFrontierTests.Streaming.JoinSizeLowerBound
