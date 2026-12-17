/-
Copyright (c) 2026 Samuel Schlesinger, Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank
import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRankCompleteness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for Chvátal rank and completeness (without Real/Complex) -/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

/-! ## Logics/Propositional/CuttingPlanes/ChvatalRankCompleteness.lean -/

section
namespace CslibFrontierTests.CuttingPlanesChvatalRankCompleteness

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes Finset

/-! ### 1. `forbidIneq`, BEHS completeness, and entailed-clause rank -/

example :
    ¬ (forbidIneq (univ : Finset (Fin 2)) (fun i => decide (i = 0))).Holds
        (fun i => decide (i = 0)) ∧
      (forbidIneq (univ : Finset (Fin 2)) (fun i => decide (i = 0))).Holds (fun _ => false) := by
  constructor
  · intro h
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h
    simp only [forbidIneq, Fin.sum_univ_two, add_apply, Finsupp.single_apply] at h
    have hcard : (univ.filter fun v : Fin 2 => v = 0).card = 1 := by decide
    simp only [decide_eq_true_eq, hcard] at h
    simp at h
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp only [forbidIneq, Fin.sum_univ_two, add_apply, Finsupp.single_apply]
    have hcard : (univ.filter fun v : Fin 2 => v = 0).card = 1 := by decide
    simp only [decide_eq_true_eq, hcard]
    simp

example :
    let E₁ : Ineq (Fin 2) := ⟨Finsupp.single 0 3 + Finsupp.single 1 2, 4⟩
    let E₂ : Ineq (Fin 2) := ⟨Finsupp.single 0 (-5) + Finsupp.single 1 (-5), -4⟩
    InCGRound ({E₁, E₂} : Set (Ineq (Fin 2))) 2 Ineq.contra := by
  intro E₁ E₂
  have hunsat : ¬ ∃ σ : Fin 2 → Bool, ∀ E ∈ ({E₁, E₂} : Set (Ineq (Fin 2))), E.Holds σ := by
    rintro ⟨σ, hσ⟩
    have h1 := hσ E₁ (by simp)
    have h2 := hσ E₂ (by simp)
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h1 h2
    simp only [E₁, E₂, add_apply, Finsupp.single_apply] at h1 h2
    cases h0 : σ 0 <;> cases h1' : σ 1 <;> simp [h0, h1'] at h1 h2
  simpa only [Fintype.card_fin] using InCGRound.contra_of_unsat hunsat

example :
    (¬ ∃ σ : Fin 3 → Bool, ∀ E ∈ (halfCubeCornerSys 3 : Set (Ineq (Fin 3))), E.Holds σ) ∧
      InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 3 Ineq.contra ∧
      ¬ InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 2 Ineq.contra := by
  obtain ⟨hup, hunsat, hlb⟩ := extremal_unsat_cgRank_eq 3
  exact ⟨hunsat, hup _ hunsat, hlb 2 (by decide)⟩

example :
    let E : Ineq (Fin 3) := ⟨Finsupp.single 0 2 + Finsupp.single 1 1, 2⟩
    let c : Clause (Fin 3) := [(0, true), (1, true)]
    InCGRound ({E} : Set (Ineq (Fin 3))) 2 c.toIneq := by
  intro E c
  have hc : ∀ σ : Fin 3 → Bool, (∀ I ∈ ({E} : Set (Ineq (Fin 3))), I.Holds σ) →
      c.eval σ = true := by
    intro σ hσ
    have hE := hσ E rfl
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_three] at hE
    simp only [E, add_apply, Finsupp.single_apply] at hE
    rw [Clause.eval_eq_true_iff]
    cases h0 : σ 0
    · cases h1 : σ 1 <;> simp [h0, h1] at hE
    · exact ⟨(0, true), by simp [c], by simp [h0]⟩
  have hwid : c.width = 2 := by
    simp [Clause.width, c]
  have hder := InCGRound.clause_of_forall_holds hc
  simpa [Fintype.card_fin, hwid] using hder

/-! ### 2. `InCGRound.relabel`, Chvátal `K_n` clique rank, `PHP^5_4`, Blossom, and `Count₂` -/

example :
    InCGRound (edgeCliqueSys 0) 0 (cliqueIneq 0) :=
  inCGRound_cliqueIneq_iff.2 (by decide)

example :
    InCGRound (Ineq.relabel (fun i : Fin 3 => (i, (0 : Fin 2))) '' edgeCliqueSys 3) 1
      ((cliqueIneq 3).relabel fun i : Fin 3 => (i, (0 : Fin 2))) := by
  have h3 : InCGRound (edgeCliqueSys 3) 1 (cliqueIneq 3) :=
    inCGRound_cliqueIneq_iff.2 (by decide)
  exact h3.relabel fun i : Fin 3 => (i, (0 : Fin 2))

example :
    InCGRound (edgeCliqueSys 0) 0 (cliqueIneq 0) ∧
      InCGRound (edgeCliqueSys 5) 2 (cliqueIneq 5) ∧
      ¬ InCGRound (edgeCliqueSys 5) 1 (cliqueIneq 5) ∧
      InCGRound (edgeCliqueSys 6) 3 (cliqueIneq 6) ∧
      ¬ InCGRound (edgeCliqueSys 6) 2 (cliqueIneq 6) := by
  have h0u := (inCGRound_cliqueIneq_clog (n := 0)).1
  obtain ⟨h5u, h5l⟩ := inCGRound_cliqueIneq_clog (n := 5)
  obtain ⟨h6u, h6l⟩ := inCGRound_cliqueIneq_clog (n := 6)
  have hc0 : Nat.clog 2 (0 - 1) = 0 := by decide
  have hc5 : Nat.clog 2 (5 - 1) = 2 := by decide
  have hc6 : Nat.clog 2 (6 - 1) = 3 := by decide
  rw [hc0] at h0u
  rw [hc5] at h5u h5l
  rw [hc6] at h6u h6l
  exact ⟨h0u, h5u, h5l 1 (by decide), h6u, h6l 2 (by decide)⟩

example :
    InCGRound (CNF.pigeonhole 5 4).toIneqs 2 Ineq.contra ∧
      ¬ InCGRound (CNF.pigeonhole 5 4).toIneqs 0 Ineq.contra := by
  obtain ⟨hu, hl⟩ := inCGRound_pigeonhole_pincer (m := 5) (n := 4) (by decide)
  have hc : Nat.clog 2 (5 - 1) = 2 := by decide
  rw [hc] at hu
  exact ⟨hu, hl (by decide)⟩

example :
    InCGRound (degreeOneMatchingSys 3) 1 (blossomIneq 1) ∧
      ¬ InCGRound (degreeOneMatchingSys 3) 0 (blossomIneq 1) ∧
      InCGRound (degreeOneMatchingSys 5) 1 (blossomIneq 2) ∧
      ¬ InCGRound (degreeOneMatchingSys 5) 0 (blossomIneq 2) := by
  obtain ⟨h1u, h1l⟩ := edmonds_blossom_cgRank_exact_one (k := 1) (by decide)
  obtain ⟨h2u, h2l⟩ := edmonds_blossom_cgRank_exact_one (k := 2) (by decide)
  exact ⟨h1u, h1l, h2u, h2l⟩

example :
    RefutableInSize (CNF.countTwo 3).toIneqs 128 ∧
      InCGRound (CNF.countTwo 3).toIneqs 1 Ineq.contra ∧
      ¬ InCGRound (CNF.countTwo 3).toIneqs 0 Ineq.contra ∧
      RefutableInSize (CNF.countTwo 5).toIneqs 432 ∧
      InCGRound (CNF.countTwo 5).toIneqs 3 Ineq.contra ∧
      ¬ InCGRound (CNF.countTwo 5).toIneqs 0 Ineq.contra := by
  obtain ⟨hs1, hr1, hl1⟩ := refutableInSize_and_cgRank_countTwo 1
  obtain ⟨hs2, hr2, hl2⟩ := refutableInSize_and_cgRank_countTwo 2
  have hc1 : Nat.clog 2 (2 * 1 - 1) + 1 = 1 := by decide
  have hc2 : Nat.clog 2 (2 * 2 - 1) + 1 = 3 := by decide
  rw [hc1] at hr1
  rw [hc2] at hr2
  exact ⟨hs1, hr1, hl1 (by decide), hs2, hr2, hl2 (by decide)⟩

end CslibFrontierTests.CuttingPlanesChvatalRankCompleteness
end

/-! ## Logics/Propositional/CuttingPlanes/ChvatalRank.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.ChvatalRank

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Boundary case `n = 0`: `halfCubeCornerSys 0` has 1 inequality, is unsatisfiable, and derives
`Ineq.contra` already in round `0`. -/
example :
    (halfCubeCornerSys 0).card = 1 ∧
      (¬ ∃ σ : Fin 0 → Bool, ∀ I ∈ halfCubeCornerSys 0, I.Holds σ) ∧
      InCGRound (halfCubeCornerSys 0 : Set (Ineq (Fin 0))) 0 Ineq.contra := by
  obtain ⟨hunsat, h0, -⟩ := cch_cg_rank_exact_n 0
  exact ⟨by simpa using card_halfCubeCornerSys 0, hunsat, h0⟩

/-- Concrete `n = 3` exact CG-rank witness: `8` inequalities, unsatisfiable on `{0, 1}³`,
refutable in round `3` and not in round `2`. -/
example :
    (halfCubeCornerSys 3).card = 8 ∧
      (¬ ∃ σ : Fin 3 → Bool, ∀ I ∈ halfCubeCornerSys 3, I.Holds σ) ∧
      InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 3 Ineq.contra ∧
      ¬ InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 2 Ineq.contra := by
  obtain ⟨hunsat, h3, hlt⟩ := cch_cg_rank_exact_n 3
  exact ⟨by simpa using card_halfCubeCornerSys 3, hunsat, h3, hlt 2 (by decide)⟩

/-- Concrete `cornerIneq` API test on `Fin 2` at `a = ![true, false]`: cuts off `a` while holding on
`![false, false]`, `![true, true]`, and `![false, true]`. -/
example :
    let a : Fin 2 → Bool := ![true, false]
    (cornerIneq a).coeff 0 = -2 ∧
      (cornerIneq a).coeff 1 = 2 ∧
      (cornerIneq a).bound = -1 ∧
      ¬ (cornerIneq a).Holds a ∧
      (cornerIneq a).Holds ![false, false] ∧
      (cornerIneq a).Holds ![true, true] ∧
      (cornerIneq a).Holds ![false, true] := by
  intro a
  refine ⟨by simp [a], by simp [a], by simp [a, Fin.sum_univ_two], ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h
    simp [a, Fin.sum_univ_two] at h
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]

/-- Embedding a 2-line `CuttingPlanes.IsProof` (`2 x₀ ≥ 1 ⊢ x₀ ≥ 1` via `div 2`) into `InCGRound`
and checking `0-1` soundness via `InCGRound.holds`. -/
example :
    let I₀ : Ineq (Fin 1) := ⟨Finsupp.single 0 2, 1⟩
    let I₁ : Ineq (Fin 1) := ⟨Finsupp.single 0 1, 1⟩
    InCGRound ({I₀} : Set (Ineq (Fin 1))) 2 I₁ ∧
      ∀ σ : Fin 1 → Bool, I₀.Holds σ → I₁.Holds σ := by
  intro I₀ I₁
  have hdvd : ∀ v : Fin 1, (2 : ℤ) ∣ I₀.coeff v := by
    intro v
    fin_cases v
    simp [I₀]
  have hdiv : I₀.div 2 = I₁ := by
    refine Ineq.div_eq_of ?_ (by simp [I₀, I₁]) (by simp [I₀, I₁])
    refine Finsupp.ext fun v => ?_
    fin_cases v
    simp [I₀, I₁]
  have hpf : IsProof ({I₀} : Set (Ineq (Fin 1))) [I₀.div 2, I₀] :=
    (IsProof.nil.hyp rfl).div 2 (by decide) hdvd List.mem_cons_self
  have hcg : InCGRound ({I₀} : Set (Ineq (Fin 1))) 2 I₁ :=
    hdiv ▸ hpf.inCGRound (I₀.div 2) List.mem_cons_self
  refine ⟨hcg, fun σ hσ => hcg.holds fun E hE => ?_⟩
  rw [Set.mem_singleton_iff.1 hE]
  exact hσ

/-- Concrete exponential-weight round-1 vs round-0 separation at `k = 0` (`2 x₀ + x₁ ≥ 2`) and
`k = 3` (`2 ^ 3 + 1 = 9`). -/
example :
    ∃ I₀ I₁ : Ineq (Fin 2),
      I₀.coeff 0 = 9 ∧
      (∀ σ : Fin 2 → Bool, I₀.Holds σ → I₁.Holds σ) ∧
      InCGRound {I₀} 1 I₁ ∧
      ¬ InCGRound {I₀} 0 I₁ := by
  simpa using exists_ineq_semantic_not_inCGRound_zero 3

example :
    ∃ I₀ I₁ : Ineq (Fin 2),
      I₀.coeff 0 = 2 ∧
      (∀ σ : Fin 2 → Bool, I₀.Holds σ → I₁.Holds σ) ∧
      InCGRound {I₀} 1 I₁ ∧
      ¬ InCGRound {I₀} 0 I₁ := by
  simpa using exists_ineq_semantic_not_inCGRound_zero 0

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.ChvatalRank
end
