/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Complexity.Classes.PP.SumCheck
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests: Direct CNF Arithmetization and Fixed-Prime Sum-Check

Concrete `module` client exercising `SumCheck.primeList`, `card_prime_dvd_le_of_le_two_pow`,
`evalMod`, `lagrangeEvalMod`, `sumCheckVerify_complete`, `sumCheckVerify_sound`, and
`computableInPolyTime_sumCheckVerify` on zero-variable (`[]`, `[[]]`) and multi-variable
(`contraCNF`, `orTwoCNF`) CNF formulas.
-/

set_option linter.privateModule false

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.SumCheck

/-! ### 1. Concrete prime supply and divisibility bounds -/

example :
    7 ∈ SumCheck.primeList 5 3 ∧
    3 ≤ (SumCheck.primeList 5 3).length ∧
    (SumCheck.primeList 5 3).Pairwise (· < ·) :=
  ⟨SumCheck.mem_primeList.2 ⟨by norm_num, by omega, by unfold SumCheck.primeSearchBound; omega⟩,
    SumCheck.le_length_primeList 5 3, SumCheck.pairwise_lt_primeList 5 3⟩

-- Divisibility bound holds for `k = 6 > [2, 3, 5, 7].length`, as out-of-range `0`s fail `∣ 6`.
example :
    (Finset.univ.filter fun i : Fin 6 => [2, 3, 5, 7].getD i.val 0 ∣ 6).card ≤ 3 :=
  SumCheck.card_prime_dvd_le_of_le_two_pow
    (by decide : [2, 3, 5, 7].Nodup)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
    (by omega : 0 < 6)
    (by decide : 6 ≤ 2 ^ 3)

/-! ### 2. Concrete CNF formulas, completeness, soundness, and polynomial-time verification -/

private def emptyCNF : CNF ℕ := []

private def falseCNF : CNF ℕ := [[]]

private def orTwoCNF : CNF ℕ := [[(0, true), (1, true)]]

private def contraCNF : CNF ℕ := [[(0, true)], [(0, false)]]

private theorem sharpSAT_emptyCNF : SharpSAT emptyCNF = 1 := by
  rw [SharpSAT]
  have hcount : emptyCNF.modelCount = (Finset.univ.filter fun _ : Fin 0 → Bool => True).card :=
    CNF.modelCount_eq_card_filter (fun _ => Fin.elim0) (fun _ => True)
      (fun _ _ _ _ => ⟨fun _ _ hv => by simp [emptyCNF, CNF.vars] at hv,
        fun _ => funext fun i => i.elim0⟩)
      (fun _ => ⟨fun _ => ⟨fun _ => false, rfl, funext fun i => i.elim0⟩, fun _ => trivial⟩)
  rw [hcount]
  decide

private theorem sharpSAT_falseCNF : SharpSAT falseCNF = 0 := by
  rw [SharpSAT]
  refine Nat.eq_zero_of_not_pos fun h => ?_
  obtain ⟨σ, hσ⟩ := CNF.modelCount_pos_iff.1 h
  simp [falseCNF, CNF.eval, Clause.eval] at hσ

private theorem sharpSAT_contraCNF : SharpSAT contraCNF = 0 := by
  rw [SharpSAT]
  refine Nat.eq_zero_of_not_pos fun h => ?_
  obtain ⟨σ, hσ⟩ := CNF.modelCount_pos_iff.1 h
  cases hv : σ 0 <;> simp [contraCNF, CNF.eval, Clause.eval, Literal.eval, hv] at hσ

private theorem sharpSAT_orTwoCNF : SharpSAT orTwoCNF = 3 := by
  rw [SharpSAT]
  have hvars : orTwoCNF.vars = [0, 1] := rfl
  have hcount : orTwoCNF.modelCount =
      (Finset.univ.filter fun b : Fin 2 → Bool => (b 0 || b 1) = true).card := by
    refine CNF.modelCount_eq_card_filter
      (fun σ (j : Fin 2) => σ j.val)
      (fun b => (b 0 || b 1) = true)
      (fun σ τ _ _ => by
        constructor
        · intro h v hv
          rw [hvars] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact congrFun h 0
          · exact congrFun h 1
        · intro h
          funext j
          fin_cases j
          · exact h 0 (by simp [hvars])
          · exact h 1 (by simp [hvars]))
      (fun b => by
        constructor
        · intro hb
          refine ⟨fun v => if h : v < 2 then b ⟨v, h⟩ else false, ?_, funext fun j => ?_⟩
          · simp [orTwoCNF, CNF.eval, Clause.eval, Literal.eval, hb]
          · fin_cases j <;> rfl
        · rintro ⟨σ, hσ, rfl⟩
          simpa [orTwoCNF, CNF.eval, Clause.eval, Literal.eval] using hσ)
  rw [hcount]
  decide

/-- Zero-variable boundary completeness on `[]` (count `1`) and `[[]]` (count `0`). -/
example :
    SumCheck.sumCheckVerify emptyCNF 7 1 (fun _ _ => 0) [] = true ∧
    SumCheck.sumCheckVerify falseCNF 7 0 (fun _ _ => 0) [] = true := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hnum0 : emptyCNF.numVars = 0 := by decide
  have hnumF : falseCNF.numVars = 0 := by decide
  refine ⟨?_, ?_⟩
  · exact SumCheck.sumCheckVerify_complete emptyCNF (by decide : emptyCNF.vars.length < 7) 1
      (by rw [sharpSAT_emptyCNF]) (fun _ _ => 0)
      (fun r hr => by omega) [] (by simp [hnum0])
  · exact SumCheck.sumCheckVerify_complete falseCNF (by decide : falseCNF.vars.length < 7) 0
      (by rw [sharpSAT_falseCNF]) (fun _ _ => 0)
      (fun r hr => by omega) [] (by simp [hnumF])

/-- Soundness on `contraCNF` (`1` variable, `0` models) modulo `p = 7` with false claim `c₀ = 1`. -/
example (oracle : List ℕ → ℕ → ℕ) :
    7 * (Finset.univ.filter fun v : Fin (contraCNF.numVars * 3) → Bool =>
      SumCheck.sumCheckVerify contraCNF 7 1 oracle
        ((BitString.listRows contraCNF.numVars 3 (List.ofFn v)).map fun row =>
          BitString.binaryValue row % 7) = true).card ≤
      2 * contraCNF.numVars * contraCNF.vars.length * 2 ^ (contraCNF.numVars * 3) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact SumCheck.sumCheckVerify_sound contraCNF (by decide : contraCNF.vars.length < 7)
    (by decide : 7 ≤ 2 ^ 3) 1 (by
      rw [sharpSAT_contraCNF]
      intro h
      have := (ZMod.natCast_eq_natCast_iff' 1 0 7).1 h
      omega) oracle

/-- Soundness on `orTwoCNF` (`2` variables, `3` models) modulo `p = 7` with false claim `c₀ = 2`. -/
example (oracle : List ℕ → ℕ → ℕ) :
    7 * (Finset.univ.filter fun v : Fin (orTwoCNF.numVars * 3) → Bool =>
      SumCheck.sumCheckVerify orTwoCNF 7 2 oracle
        ((BitString.listRows orTwoCNF.numVars 3 (List.ofFn v)).map fun row =>
          BitString.binaryValue row % 7) = true).card ≤
      2 * orTwoCNF.numVars * orTwoCNF.vars.length * 2 ^ (orTwoCNF.numVars * 3) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact SumCheck.sumCheckVerify_sound orTwoCNF (by decide : orTwoCNF.vars.length < 7)
    (by decide : 7 ≤ 2 ^ 3) 2 (by
      rw [sharpSAT_orTwoCNF]
      intro h
      have := (ZMod.natCast_eq_natCast_iff' 2 3 7).1 h
      omega) oracle

/-- Modular evaluation and Lagrange interpolation range bounds and kernel evaluation at `p = 7`. -/
example :
    SumCheck.evalMod 7 orTwoCNF [1, 0] < 7 ∧
    SumCheck.lagrangeEvalMod 7 2 3 [1, 2, 3] < 7 ∧
    SumCheck.evalMod 7 orTwoCNF [1, 0] = 1 ∧
    SumCheck.evalMod 7 orTwoCNF [0, 0] = 0 ∧
    SumCheck.sumCheckVerify emptyCNF 7 1 (fun _ _ => 0) [] = true :=
  ⟨SumCheck.evalMod_lt (by omega) orTwoCNF [1, 0],
    SumCheck.lagrangeEvalMod_lt (by omega) 2 3 [1, 2, 3],
    rfl, rfl, rfl⟩

/-- Challenge-length validation: truncated (`zs.length < φ.numVars`) and oversized
(`zs.length > φ.numVars`) challenge lists are rejected, while full `φ.numVars`-round honest
transcripts are accepted. -/
example :
    let impCNF : CNF ℕ := [[(0, false), (1, true)]]
    let impOracle : List ℕ → ℕ → ℕ := fun r u =>
      ∑ b : Fin (impCNF.numVars - (r ++ [u]).length) → Bool,
        SumCheck.evalMod 11 impCNF ((r ++ [u]) ++ (List.ofFn b).map Bool.toNat)
    SumCheck.sumCheckVerify impCNF 11 1 (fun _ _ => 0) [] = false ∧
    SumCheck.sumCheckVerify impCNF 11 3 impOracle [4] = false ∧
    SumCheck.sumCheckVerify impCNF 11 3 impOracle [4, 5, 6] = false ∧
    SumCheck.sumCheckVerify emptyCNF 7 1 (fun _ _ => 0) [0] = false ∧
    SumCheck.sumCheckVerify impCNF 11 3 impOracle [4, 5] = true := by
  decide

/-- Generic challenge-length rejection across arbitrary `FieldOps` and `sumCheckVerify`. -/
example {α : Type} [DecidableEq α] (ops : FieldOps α) (φ : CNF ℕ) (c₀ : α)
    (oracle : List α → ℕ → α) {zs : List α} (hzs : zs.length ≠ φ.numVars) :
    ops.verify φ c₀ oracle zs = false := by
  simp [FieldOps.verify, hzs]

/-- Polynomial-time certificate instantiation for `sumCheckVerify` with a constant zero oracle. -/
example :
    ComputableInPolyTime
      (fun x : (CNF ℕ × ℕ) × (ℕ × List ℕ) =>
        SumCheck.sumCheckVerify x.1.1 x.1.2 x.2.1 (fun _ _ => 0) x.2.2)
      (encProd (encProd encCNF encUnary) (encProd encUnary (encList encUnary))) encBool := by
  open ComputableInPolyTime in
  exact SumCheck.computableInPolyTime_sumCheckVerify
    (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' (snd _ _).snd' (const 0)

end CslibFrontierTests.Computability.Complexity.Classes.PP.SumCheck
