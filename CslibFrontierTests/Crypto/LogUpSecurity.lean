/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.LogUp.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases

/-!
# Explicit-input computational check and concrete boundary tests for grand products and LogUp

Exercises the explicit-input word-level algorithms, plain-model explicit-input check reductions,
word verifiers, `IP` membership, asymptotic `Negligible` soundness bounds, lazy-ROM Fiat-Shamir
identity-check bounds, concrete `Game.SuccWithin` and `< 1` regime bounds, adaptive multi-query
ROM grinding witnesses, and boundary counterexamples defined in
`CslibFrontier.Crypto.Computational.LogUp.Scheme`,
`CslibFrontier.Crypto.Computational.LogUp.Security`,
`CslibFrontier.Crypto.Computational.LogUp.Concrete`, and
`CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.LogUpSecurity

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Crypto.LogUp Cslib.Crypto.Protocols.LogUp
open Cslib.Interactive Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete word-level evaluation and validation -/

example : grandProdCheckWord 11 5 [1, 2, 3] [3, 1, 2] = true := by decide

example : grandProdCheckWord 11 2 [1, 2] [1, 3] = false := by decide

example : logUpMultsWord 11 [1, 2, 1] [3, 2, 1] = [0, 1, 2] := by decide

example : logUpMultsWord 3 [0, 3, 1] [0, 1, 2] = [2, 1, 0] := by decide

example : logUpFracCheckWord 11 5 [1, 2, 1] [3, 2, 1] [0, 1, 2] = true := by
  have hp : Nat.Prime 11 := by decide
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have h7 : (7 : ZMod 11)⁻¹ = 8 := ZMod.inv_eq_of_mul_eq_one 11 7 8 (by decide)
  have hne1 : (5 : ZMod 11) + (1 : ℕ) ≠ 0 := by decide
  have hne2 : (5 : ZMod 11) + (2 : ℕ) ≠ 0 := by decide
  have hne3 : (5 : ZMod 11) + (3 : ℕ) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  refine (logUpFracCheckWord_iff hp (by decide : [0, 1, 2].length = [3, 2, 1].length)).mpr
    ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hne1
    · exact hne2
    · exact hne1
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hne3
    · exact hne2
    · exact hne1
  · have hl : logUpWitnessEval ([1, 2, 1].map (Nat.cast : ℕ → ZMod 11)) 5 = 1 := by
      simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.cast_one, Nat.cast_ofNat]
      rw [show (5 : ZMod 11) + 1 = 6 by rfl, show (5 : ZMod 11) + 2 = 7 by rfl, h6, h7]
      rfl
    have hr : logUpTableEval ([3, 2, 1].map (Nat.cast : ℕ → ZMod 11))
        (fun j => [0, 1, 2].getD j.val 0) 5 = 1 := by
      change (∑ j : Fin 3, _) = 1
      rw [Fin.sum_univ_three]
      change (0 : ZMod 11) * _ + 1 * (5 + 2)⁻¹ + 2 * (5 + 1)⁻¹ = 1
      rw [zero_mul, zero_add, one_mul, show (5 : ZMod 11) + 2 = 7 by rfl,
        show (5 : ZMod 11) + 1 = 6 by rfl, h7, h6]
      rfl
    exact hl.trans hr.symm

example : logUpFracCheckWord 11 10 [1, 2] [1, 3] [1, 0] = false := by decide

example : logUpFracCheckWord 11 5 [1, 2, 9] [1, 2, 3] [1, 1, 0] = false := by
  have hp : Nat.Prime 11 := by decide
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have h7 : (7 : ZMod 11)⁻¹ = 8 := ZMod.inv_eq_of_mul_eq_one 11 7 8 (by decide)
  have h3 : (3 : ZMod 11)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one 11 3 4 (by decide)
  have hne310 : (3 : ZMod 11) ≠ 10 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  refine Bool.eq_false_iff.mpr fun h => ?_
  have heq := (logUpFracCheckWord_iff hp (by decide : [1, 1, 0].length = [1, 2, 3].length)).mp
    h |>.2.2
  rw [show ((5 : ℕ) : ZMod 11) = 5 from rfl] at heq
  have hl : logUpWitnessEval ([1, 2, 9].map (Nat.cast : ℕ → ZMod 11)) 5 = 3 := by
    simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_one, Nat.cast_ofNat]
    rw [show (5 : ZMod 11) + 1 = 6 by rfl, show (5 : ZMod 11) + 2 = 7 by rfl,
      show (5 : ZMod 11) + 9 = 3 by rfl, h6, h7, h3]
    rfl
  have hr : logUpTableEval ([1, 2, 3].map (Nat.cast : ℕ → ZMod 11))
      (fun j => [1, 1, 0].getD j.val 0) 5 = 10 := by
    change (∑ j : Fin 3, _) = 10
    rw [Fin.sum_univ_three]
    change (1 : ZMod 11) * (5 + 1)⁻¹ + 1 * (5 + 2)⁻¹ + 0 * _ = 10
    rw [one_mul, zero_mul, add_zero, show (5 : ZMod 11) + 1 = 6 by rfl,
      show (5 : ZMod 11) + 2 = 7 by rfl, h6, h7]
    rfl
  rw [hl, hr] at heq
  exact hne310 heq

example : logUpWellFormedWord ⟨11, [1, 2, 1], [3, 2, 1]⟩ = true := by decide

example : logUpWellFormedWord ⟨11, [1, 2], [3, 3]⟩ = false := by decide

example : logUpWellFormedWord ⟨3, [1, 2, 0], [0, 1, 2]⟩ = false := by decide

/-! ### Asymptotic `Negligible` soundness on Bertrand primes -/

private theorem exists_bertrand_prime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bPrime (n : ℕ) : ℕ :=
  (exists_bertrand_prime (n + 1)).choose

private theorem bPrime_prime (n : ℕ) : (bPrime n).Prime :=
  (exists_bertrand_prime (n + 1)).choose_spec.1

private theorem bPrime_gt (n : ℕ) : 2 ^ (n + 1) < bPrime n :=
  (exists_bertrand_prime (n + 1)).choose_spec.2.1

private theorem bPrime_le (n : ℕ) : bPrime n ≤ 2 * 2 ^ (n + 1) :=
  (exists_bertrand_prime (n + 1)).choose_spec.2.2

private theorem two_lt_bPrime (n : ℕ) : 2 < bPrime n := by
  have h1 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
  exact lt_of_le_of_lt h1 (bPrime_gt n)

private theorem inv_bPrime_negligible : Negligible fun n => (1 / (bPrime n : ℝ≥0)) := by
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  have hle_pow : 2 ^ n ≤ bPrime n :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans (bPrime_gt n).le
  have hgt : (2 ^ n : ℝ≥0) ≤ bPrime n := by exact_mod_cast hle_pow
  exact one_div_le_one_div_of_le (pow_pos (by norm_num) n) hgt

private theorem bPrime_div_width_negligible :
    Negligible fun n => (bPrime n : ℝ≥0) / 2 ^ (2 * n + 4) := by
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  have hmul : (bPrime n : ℝ≥0) * 2 ^ n ≤ 2 ^ (2 * n + 4) := by
    have hnat : bPrime n * 2 ^ n ≤ 2 ^ (2 * n + 4) := by
      have h1 := Nat.mul_le_mul_right (2 ^ n) (bPrime_le n)
      calc bPrime n * 2 ^ n
        _ ≤ 2 * 2 ^ (n + 1) * 2 ^ n := h1
        _ = 2 ^ (2 * n + 2) := by
            rw [pow_succ, show 2 * n + 2 = (n + 2) + n by omega, pow_add]
            ring
        _ ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hpos : (0 : ℝ≥0) < 2 ^ (2 * n + 4) := pow_pos (by norm_num) _
  exact (div_le_div_iff₀ hpos (pow_pos (by norm_num) n)).mpr (by simpa [one_mul] using hmul)

private theorem two_ne_zero_zmod_bPrime (n : ℕ) : (2 : ZMod (bPrime n)) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod (bPrime n)) = 0 := by simpa using h
  have : NeZero (bPrime n) := ⟨(bPrime_prime n).ne_zero⟩
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (two_lt_bPrime n), ZMod.val_zero] at hv
  omega

private theorem two_ne_one_zmod_bPrime (n : ℕ) : (2 : ZMod (bPrime n)) ≠ 1 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod (bPrime n)) = ((1 : ℕ) : ZMod (bPrime n)) := by simpa using h
  have : NeZero (bPrime n) := ⟨(bPrime_prime n).ne_zero⟩
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (two_lt_bPrime n),
    ZMod.val_natCast_of_lt (by have := two_lt_bPrime n; omega)] at hv
  omega

example (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb
        (grandProdExplicitWordVerifier (2 * n + 4) ⟨bPrime n, [0, 1], [0, 2]⟩)
        (P n)).toNNReal := by
  refine grandProdExplicitWordVerifier_negligible_sound (coinWidth := fun n => 2 * n + 4)
    (inst := fun n => ⟨bPrime n, [0, 1], [0, 2]⟩) bPrime_prime (fun n h => ?_)
    (by dsimp; exact PolynomiallyBounded.const 2) (by dsimp; exact PolynomiallyBounded.const 2)
    inv_bPrime_negligible bPrime_div_width_negligible P
  rcases h with ⟨_, hmult⟩
  have hmem : (2 : ZMod (bPrime n)) ∈
      Multiset.ofList ([0, 2].map (Nat.cast : ℕ → ZMod (bPrime n))) := by
    simp
  rw [← hmult] at hmem
  simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, Multiset.mem_coe,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h20 | h21
  · exact two_ne_zero_zmod_bPrime n h20
  · exact two_ne_one_zmod_bPrime n h21

example (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb
        (logUpExplicitWordVerifier (2 * n + 4) ⟨bPrime n, List.replicate (n + 1) 2, [0, 1]⟩)
        (P n)).toNNReal := by
  refine logUpExplicitWordVerifier_negligible_sound (coinWidth := fun n => 2 * n + 4)
    (inst := fun n => ⟨bPrime n, List.replicate (n + 1) 2, [0, 1]⟩) bPrime_prime
    (fun n h => ?_) ?_ inv_bPrime_negligible bPrime_div_width_negligible P
  · rcases h with ⟨_, hsub⟩
    have h2 := hsub 2 (List.mem_replicate.mpr ⟨Nat.succ_ne_zero n, rfl⟩)
    simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with h20 | h21
    · exact two_ne_zero_zmod_bPrime n (by simpa using h20)
    · exact two_ne_one_zmod_bPrime n (by simpa using h21)
  · simpa [List.length_replicate] using
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 3))

/-! ### Explicit-input plain-model reduction positive and negative/boundary witnesses -/

section ExplicitCheckReductionWitnesses

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- Positive witness: `grandProdExplicitCheckReduction` has 0 rejection error on equal multisets,
-- `grandProdExplicitWordVerifier` accepts with exact probability 1 against any prover (0 queries),
-- and `logUpExplicitCheckReduction` has rejection error at most `3 / 11 < 1` on a valid lookup.
example (P : Complexity.Prover Unit) :
    (World.plain.eval ((grandProdExplicitCheckReduction (ZMod 11)).run
        ([(1 : ZMod 11), 2, 3], [3, 1, 2]) ())).toOuterMeasure {r | ¬ r.output.isSome} = 0 ∧
      Complexity.acceptProb (grandProdExplicitWordVerifier 8 ⟨11, [1, 2, 3], [3, 1, 2]⟩) P = 1 ∧
      (World.plain.eval ((logUpExplicitCheckReduction 11).run
        ([(1 : ZMod 11), 2, 1], [3, 2, 1]) ())).toOuterMeasure {r | ¬ r.output.isSome} ≤
        (3 : ℝ≥0∞) / 11 ∧
      ((3 : ℝ≥0∞) / 11 < 1) := by
  have hgp :
      (World.plain.eval ((grandProdExplicitCheckReduction (ZMod 11)).run
        ([(1 : ZMod 11), 2, 3], [3, 1, 2]) ())).toOuterMeasure {r | ¬ r.output.isSome} = 0 := by
    have hc := grandProdExplicitCheckReduction_complete (ZMod 11) ([(1 : ZMod 11), 2, 3], [3, 1, 2])
      () (by decide)
    exact le_antisymm ((MeasureTheory.OuterMeasure.mono _ fun r hr => by
      cases h : r.output with
      | none => simp [h, Accept]
      | some _ => exact absurd (by simp [h]) hr).trans hc) zero_le
  have hlu := logUpExplicitCheckReduction_complete 11 (f := [(1 : ZMod 11), 2, 1])
    (t := [3, 2, 1]) (by decide) (by decide) (by decide)
  have hcard : [(3 : ZMod 11), 2, 1].toFinset.card = 3 := by decide
  rw [hcard] at hlu
  refine ⟨hgp, grandProdExplicitWordVerifier_complete 8 ⟨11, [1, 2, 3], [3, 1, 2]⟩
    ⟨by decide, by decide⟩ P, by simpa only [Nat.cast_ofNat] using hlu, ?_⟩
  exact ENNReal.div_lt_of_lt_mul (by norm_num)

-- Negative/boundary witness: distinct multisets over `ZMod 11` accept with probability `≤ 2 / 11`,
-- an out-of-table witness over `ZMod 11` accepts with probability `≤ 3 / 11`, `q = 1` rejects with
-- probability `0`, and a non-`Nodup` table rejects with probability `0` for every word prover.
example {α : Type}
    (Pgp : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (grandProdExplicitCheckSpec (ZMod 11)) α))
    (Plu : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (logUpExplicitCheckSpec 11) α))
    (Pw : Complexity.Prover Unit) :
    (World.plain.eval ((grandProdExplicitCheckReduction (ZMod 11)).verifier.execute
        ([(1 : ZMod 11), 2], [1, 3]) Pgp)).toOuterMeasure {r | r.output.isSome} ≤
        (2 : ℝ≥0∞) / 11 ∧
      (World.plain.eval ((logUpExplicitCheckReduction 11).verifier.execute
        ([(1 : ZMod 11), 2, 9], [1, 2, 3]) Plu)).toOuterMeasure {r | r.output.isSome} ≤
        (3 : ℝ≥0∞) / 11 ∧
      Complexity.acceptProb (grandProdExplicitWordVerifier 8 ⟨1, [0], [0]⟩) Pw = 0 ∧
      Complexity.acceptProb (logUpExplicitWordVerifier 8 ⟨11, [1], [1, 1]⟩) Pw = 0 := by
  have hgp := grandProdExplicitCheckReduction_sound_of_ne (ZMod 11)
    (ab := ([(1 : ZMod 11), 2], [1, 3])) (by decide) Pgp
  have hlu := logUpExplicitCheckReduction_sound_of_invalid 11
    (f := [(1 : ZMod 11), 2, 9]) (t := [1, 2, 3]) (fun h => by
      have h9 := h.2.2 9 (by simp)
      revert h9
      decide) Plu
  have h4 : ([(1 : ZMod 11), 2, 9].toFinset ∪ [1, 2, 3].toFinset).card = 4 := by decide
  rw [h4] at hlu
  have h41 : (4 : ℝ≥0∞) - 1 = 3 := by
    have hsub := ENNReal.add_sub_cancel_right (a := (3 : ℝ≥0∞)) (b := (1 : ℝ≥0∞)) (by norm_num)
    simpa only [show (3 : ℝ≥0∞) + 1 = 4 by norm_num] using hsub
  have hwf : logUpWellFormedWord ⟨11, [1], [1, 1]⟩ = false := by decide
  refine ⟨by simpa [ZMod.card] using hgp, by simpa only [Nat.cast_ofNat, h41] using hlu,
    grandProdExplicitWordVerifier_le_one_rejects 8 ⟨1, [0], [0]⟩ (by decide) Pw, ?_⟩
  simp [logUpExplicitWordVerifier, hwf, acceptProb, Prover.run_pure]

end ExplicitCheckReductionWitnesses

/-! ### Non-interactive Fiat-Shamir explicit-check ROM adaptive soundness -/

private noncomputable def adaptiveFSGrandProdAdv :
    ProbOracleComp (fun _ : FSGrandProdExplicitQuery 101 => ZMod 101)
      (FSGrandProdExplicitQuery 101) := do
  let r ← ProbOracleComp.query ([(0 : ZMod 101)], [(1 : ZMod 101)])
  let _ ← ProbOracleComp.query ([r, 0], [r, 1])
  return ([r, 0], [r, 1])

private theorem adaptiveFSGrandProdAdv_bounded : adaptiveFSGrandProdAdv.IsQueryBounded 2 :=
  ((OracleComp.IsCostBounded.query (spec := _)
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (.inr ([(0 : ZMod 101)], [(1 : ZMod 101)]))).bind_on_support fun r _ =>
      (OracleComp.IsCostBounded.query (spec := _)
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (.inr ([r, 0], [r, 1]))).bind fun _ => .pure _ 0).mono (by simp)

example :
    (ProbOracleComp.runWith
      (memoize fun _ : FSGrandProdExplicitQuery 101 => PMF.uniformOfFintype (ZMod 101))
      (fsGrandProdExplicitCheckGame 101 2 adaptiveFSGrandProdAdv) []).toOuterMeasure
        {r | r.1 = true} ≤
      (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 101) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  simpa only [Nat.cast_ofNat, show ((2 : ℝ≥0∞) + 1) = 3 by norm_num] using
    fsGrandProdExplicitCheck_sound_rom_le 101 2 adaptiveFSGrandProdAdv_bounded

section Prime101

private theorem nat_prime_101 : Nat.Prime 101 := by decide

local instance : Fact (Nat.Prime 101) := ⟨nat_prime_101⟩

private noncomputable def adaptiveFSLogUpAdv :
    ProbOracleComp (fun _ : FSLogUpExplicitQuery 101 => ZMod 101) (FSLogUpExplicitQuery 101) := do
  let _ ← ProbOracleComp.query (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1])
  return (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1])

private theorem adaptiveFSLogUpAdv_bounded : adaptiveFSLogUpAdv.IsQueryBounded 1 :=
  ((OracleComp.IsCostBounded.query (spec := _)
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (.inr (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1]))).bind
      fun _ => .pure _ 0).mono (by simp)

example :
    (ProbOracleComp.runWith
      (memoize fun _ : FSLogUpExplicitQuery 101 => PMF.uniformOfFintype (ZMod 101))
      (fsLogUpExplicitCheckGame 101 3 adaptiveFSLogUpAdv) []).toOuterMeasure {r | r.1 = true} ≤
      (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 101) := by
  have hs := fsLogUpExplicitCheck_sound_rom_le 101 3 adaptiveFSLogUpAdv_bounded
  have h3 : (3 : ℝ≥0∞) - 1 = 2 := by
    have hsub := ENNReal.add_sub_cancel_right (a := (2 : ℝ≥0∞)) (b := (1 : ℝ≥0∞)) (by norm_num)
    simpa only [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using hsub
  simpa only [Nat.cast_one, Nat.cast_ofNat, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h3] using hs

end Prime101

/-! ### Boundary counterexamples -/

/-- Distinct multisets `[0, 1]` and `[0, 2]` modulo `3` collide at `γ = 0`, illustrating that
statistical soundness allows per-challenge root collisions even on distinct multisets. -/
theorem grandProdCheckWord_collision_witness :
    grandProdCheckWord 3 0 [0, 1] [0, 2] = true ∧
      ¬ GrandProdInstance.Valid ⟨3, [0, 1], [0, 2]⟩ := by
  refine ⟨by decide, ?_⟩
  intro ⟨_, hmult⟩
  have hmem : (1 : ZMod 3) ∈ Multiset.ofList ([0, 1].map (Nat.cast : ℕ → ZMod 3)) := by decide
  rw [hmult] at hmem
  revert hmem
  decide

/-- Without `f.length < q`, characteristic-`3` wraparound `1 + 1 + 1 = 0` allows a witness
`[1, 1, 1]` outside well-formedness to satisfy the algebraic fractional identity against
`t = [1]`, `m = [0]`. -/
theorem logUp_wraparound_boundary :
    logUpFracCheckWord 3 1 [1, 1, 1] [1] [0] = true ∧
      logUpWellFormedWord ⟨3, [1, 1, 1], [1]⟩ = false := by
  have hp : Nat.Prime 3 := by decide
  have hcast : (1 : ZMod 3) + 1 = 2 := by decide
  have h2 : (2 : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
  have h2ne : (1 : ZMod 3) + (1 : ℕ) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have hev : logUpWitnessEval ([1, 1, 1].map (Nat.cast : ℕ → ZMod 3)) 1 =
      logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3)) (fun j => [0].getD j.val 0) 1 := by
    have hl : logUpWitnessEval ([1, 1, 1].map (Nat.cast : ℕ → ZMod 3)) 1 = 0 := by
      simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.cast_one, hcast, h2]
      rfl
    have hr : logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3))
        (fun j => [0].getD j.val 0) 1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with ⟨_ | k, _⟩ <;> simp
    exact hl.trans hr.symm
  refine ⟨(logUpFracCheckWord_iff hp (by decide : [0].length = [1].length)).mpr
    ⟨?_, ?_, hev⟩, by decide⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact h2ne
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact h2ne

/-- Without pole avoidance (`(β + x) % q ≠ 0`), Lean's `0⁻¹ = 0` convention lets `f = [1, 2]`
agree algebraically with `t = [1]`, `m = [1]` at `β = 1` over `ZMod 3`, whereas `logUpFracCheckWord`
correctly rejects the pole. -/
theorem logUp_pole_collision_boundary :
    logUpWitnessEval ([1, 2].map (Nat.cast : ℕ → ZMod 3)) 1 =
        logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3)) (fun _ => 1) 1 ∧
      logUpFracCheckWord 3 1 [1, 2] [1] [1] = false := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · simp only [logUpWitnessEval, logUpTableEval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.cast_one, one_mul]
    have hpole : (1 : ZMod 3) + 2 = 0 := rfl
    simp [hpole]
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have hbad := (logUpFracCheckWord_iff hp rfl).mp h |>.1 2 (by simp)
    exact absurd (rfl : ((1 : ZMod 3) + (2 : ℕ) = 0)) hbad

/-! ### Concrete `< 1` regimes, adaptive ROM sharpness, and necessity witnesses -/

example : (4 : ℝ≥0) / 101 + (101 : ℝ≥0) / 2 ^ defaultCoinWidth 101 < 1 :=
  wordError_defaultCoinWidth_lt_one (by decide)

example :
    Game.IndistinguishableWithin (grandProdExplicitWordGame (fun _ => defaultCoinWidth 11)
        (fun _ => ⟨11, [1, 2], [2, 1]⟩)) (fun _ _ => _root_.PMF.pure true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_grandProdExplicitWordGame_valid _ _ _ fun _ => ⟨by decide, by decide⟩

example :
    Game.IndistinguishableWithin (logUpExplicitWordGame (fun _ => 8)
        (fun _ => ⟨11, [1, 2, 1], [3, 2, 1]⟩))
      (fun _ _ => _root_.PMF.pure true)
      (fun n (_ : Unit) P => P n = logUpExplicitHonestWordProver ⟨11, [1, 2, 1], [3, 2, 1]⟩)
      (fun _ _ =>
        ((([3, 2, 1].map (Nat.cast : ℕ → ZMod 11)).toFinset.card : ℝ≥0) / 11) + 11 / 2 ^ 8) ∧
    (4 : ℝ≥0) / 11 + 11 / 2 ^ 8 < 1 := by
  refine ⟨indistinguishableWithin_logUpExplicitWordGame_honest _ _ _ (fun _ => by decide)
      (fun _ => ⟨⟨by decide, by decide, by decide⟩, fun x hx => ?_⟩) (fun _ _ _ h => h),
    wordError_lt_one (by decide) (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

example :
    Game.SuccWithin (grandProdExplicitWordGame (fun _ => defaultCoinWidth 11)
        (fun _ => ⟨11, [1, 2], [1, 3]⟩)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (max 2 2 : ℝ≥0) / 11 + 11 / 2 ^ defaultCoinWidth 11) := by
  refine succWithin_grandProdExplicitWordGame _ _ _ (fun _ => by decide) (fun _ h => ?_)
  have hne : (2 : ZMod 11) ∈ Multiset.ofList ([1, 2].map (Nat.cast : ℕ → ZMod 11)) := by decide
  rw [h.2] at hne
  revert hne
  decide

example :
    Game.SuccWithin (logUpExplicitWordGame (fun _ => defaultCoinWidth 11)
        (fun _ => ⟨11, [1, 2, 9], [1, 2, 3]⟩)) (fun _ (_ : Unit) _ => True)
      (fun _ _ =>
        (((([1, 2, 9].map (Nat.cast : ℕ → ZMod 11)).toFinset ∪
          ([1, 2, 3].map (Nat.cast : ℕ → ZMod 11)).toFinset).card - 1 : ℕ) : ℝ≥0) / 11 +
          11 / 2 ^ defaultCoinWidth 11) := by
  refine succWithin_logUpExplicitWordGame _ _ _ (fun _ => by decide) (fun _ h => ?_)
  have h9 := h.2 9 (by simp)
  revert h9
  decide

section BPrimeROM

local instance (n : ℕ) : Fact (Nat.Prime (bPrime n)) := ⟨bPrime_prime n⟩

example :
    Game.Indistinguishable (fsGrandProdExplicitROMGame bPrime (fun _ => 2))
      (fun _ _ => PMF.pure false)
      (fun P => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (P n).IsQueryBounded (Q n)) := by
  refine indistinguishable_fsGrandProdExplicitROMGame bPrime (fun _ => 2) ?_
  have hneg : Negligible fun n => (2 : ℝ≥0) * (1 / (bPrime n : ℝ≥0)) :=
    inv_bPrime_negligible.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  simpa only [mul_one_div, Nat.cast_ofNat] using hneg

example :
    Game.Indistinguishable (fsLogUpExplicitROMGame bPrime (fun _ => 3)) (fun _ _ => PMF.pure false)
      (fun P => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (P n).IsQueryBounded (Q n)) := by
  refine indistinguishable_fsLogUpExplicitROMGame bPrime (fun _ => 3) ?_
  have hneg : Negligible fun n => (2 : ℝ≥0) * (1 / (bPrime n : ℝ≥0)) :=
    inv_bPrime_negligible.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  simpa only [mul_one_div, show (3 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat] using hneg

end BPrimeROM

section Prime101Concrete

local instance : Fact (Nat.Prime 101) := ⟨nat_prime_101⟩

example :
    Game.SuccWithin (fsGrandProdExplicitROMGame (fun _ => 101) (fun _ => 2))
      (fun n K P => (P n).IsQueryBounded K)
      (fun _ Q => ((Q + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) / 101)) ∧
    ((1 + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) / 101) < 1 :=
  ⟨succWithin_fsGrandProdExplicitROMGame (fun _ => 101) (fun _ => 2), by norm_num⟩

example :
    Game.SuccWithin (fsLogUpExplicitROMGame (fun _ => 101) (fun _ => 3))
      (fun n K P => (P n).IsQueryBounded K)
      (fun _ Q => ((Q + 1 : ℕ) : ℝ≥0) * (((3 - 1 : ℕ) : ℝ≥0) / 101)) ∧
    ((1 + 1 : ℕ) : ℝ≥0) * (((3 - 1 : ℕ) : ℝ≥0) / 101) < 1 :=
  ⟨succWithin_fsLogUpExplicitROMGame (fun _ => 101) (fun _ => 3), by norm_num⟩

example :
    Game.succProbability (fsGrandProdExplicitROMGame (fun _ => 101) (fun _ => 1)
        (fun _ => fsGrandProdExplicitGrindAdv 101 0) 0) = 1 / (101 : ℝ≥0) := by
  have h := succProbability_fsGrandProdExplicitROMGame_grind 101 1 0 (by decide) (by decide)
  rw [h, pow_one]
  exact tsub_tsub_cancel_of_le (div_le_self zero_le (by norm_num))

example :
    ¬ Game.SuccWithin (fsGrandProdExplicitROMGame (fun _ => 101) (fun _ => 2))
        (fun n K P => (P n).IsQueryBounded K) (fun _ _ => 1 / (101 : ℝ≥0)) := by
  refine not_succWithin_fsGrandProdExplicitROMGame_of_lt (q := fun _ => 101) (D := fun _ => 2)
    (n₀ := 0) (Q := 3) _ (by decide) (by decide) ?_
  have hlt : (1 : ℝ) / 101 < 1 - (1 - 1 / 101) ^ 4 := by norm_num
  have h1 : (1 : ℝ≥0) / (101 : ℕ) ≤ 1 := div_le_self zero_le (by norm_num)
  have h4 : (1 - (1 : ℝ≥0) / (101 : ℕ)) ^ (3 + 1) ≤ 1 := pow_le_one₀ (by positivity) tsub_le_self
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub h4, NNReal.coe_pow, NNReal.coe_sub h1]
  simpa using hlt

example :
    Game.succProbability (fsLogUpExplicitROMGame (fun _ => 101) (fun _ => 2)
        (fun _ => fsLogUpExplicitGrindAdv 101 0) 0) = 1 / (101 : ℝ≥0) := by
  have h := succProbability_fsLogUpExplicitROMGame_grind 101 2 0 (by decide) (by decide) (by decide)
  rw [h, pow_one]
  exact tsub_tsub_cancel_of_le (div_le_self zero_le (by norm_num))

example :
    ¬ Game.SuccWithin (fsLogUpExplicitROMGame (fun _ => 101) (fun _ => 2))
        (fun n K P => (P n).IsQueryBounded K) (fun _ _ => 1 / (101 : ℝ≥0)) := by
  refine not_succWithin_fsLogUpExplicitROMGame_of_lt (q := fun _ => 101) (S := fun _ => 2)
    (n₀ := 0) (Q := 3) _ (by decide) (by decide) (by decide) ?_
  have hlt : (1 : ℝ) / 101 < 1 - (1 - 1 / 101) ^ 4 := by norm_num
  have h1 : (1 : ℝ≥0) / (101 : ℕ) ≤ 1 := div_le_self zero_le (by norm_num)
  have h4 : (1 - (1 : ℝ≥0) / (101 : ℕ)) ^ (3 + 1) ≤ 1 := pow_le_one₀ (by positivity) tsub_le_self
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub h4, NNReal.coe_pow, NNReal.coe_sub h1]
  simpa using hlt

end Prime101Concrete

example :
    ¬ Game.SuccWithin (grandProdExplicitWordGame (fun _ => 6) (fun _ => ⟨8, [0, 4], [0, 0]⟩))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0) / 8 + 8 / 2 ^ 6) := by
  refine Game.SuccWithin.not_of_lt 0 () (fun _ => Complexity.Prover.const []) trivial ?_
  simpa [succProbability_grandProdExplicitWordGame] using
    (grandProdExplicitWordVerifier_composite_exceeds_prime_bound (coinWidth := 6) (by decide)).2

example :
    ¬ Game.SuccWithin (logUpExplicitWordGame (fun _ => 5) (fun _ => ⟨8, [0, 0, 4, 4], [0]⟩))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (((2 - 1 : ℕ) : ℝ≥0) / 8 + (8 : ℝ≥0) / 2 ^ 5)) := by
  refine Game.SuccWithin.not_of_lt 0 () (fun _ => Complexity.Prover.const (encNatList [4]))
      trivial ?_
  simpa [succProbability_logUpExplicitWordGame] using
    (logUpExplicitWordVerifier_composite_exceeds_prime_bound (coinWidth := 5) (by decide)).2

/-! ### Multi-column batched LogUp, subtable-decomposed LogUp, and forged multiplicities -/

section BatchedAndSubtableWitnesses

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete `M = 3`-column Batched LogUp valid (`Game.advantage = 0`) and invalid (`≤ 4/17 < 1`
and `≤ 9/17 < 1`) witnesses plus characteristic-wraparound and guard-safe duplicate-table
forged-multiplicity witnesses (`Game.advantage = 1`) over `ZMod 17`. -/
example :
    let t : List (ZMod 17) := [1, 2, 5, 9]
    let fGood : Fin 3 → List (ZMod 17) := ![[1, 5], [2, 1], [9, 5]]
    let mGood : Fin t.length → ℕ := ![2, 1, 2, 1]
    let fBad : Fin 3 → List (ZMod 17) := ![[1, 7], [2, 1], [9, 5]]
    Game.advantage (batchLogUpEvalGame 17 fGood t mGood) (PMF.pure true) = 0 ∧
      Game.advantage (batchLogUpGame 17 fBad t mGood) (PMF.pure false) ≤ (4 : ℝ≥0) / 17 ∧
      Game.advantage (batchLogUpEvalGame 17 fBad t mGood) (PMF.pure false) ≤ (9 : ℝ≥0) / 17 ∧
      ((9 : ℝ≥0) / 17 < 1) ∧
      (∃ mWrap : Fin t.length → ℕ,
        mWrap ⟨0, by decide⟩ ≠ (∑ i : Fin 3, (fGood i).count (t[0]'(by decide))) ∧
        Game.advantage (batchLogUpEvalGame 17 fGood t mWrap) (PMF.pure false) = 1) ∧
      (∃ fOut : Fin 3 → List (ZMod 17),
        (∃ i, ∃ y ∈ fOut i, y ∉ ([] : List (ZMod 17))) ∧
        Game.advantage (batchLogUpEvalGame 17 fOut [] Fin.elim0) (PMF.pure false) = 1) ∧
      (let fDup : Fin 1 → List (ZMod 17) := fun _ => [1]
       let tDup : List (ZMod 17) := [1, 1]
       let mDup : Fin tDup.length → ℕ := fun j => if j.val = 0 then 0 else 1
       Game.advantage (batchLogUpEvalGame 17 fDup tDup mDup) (PMF.pure false) = 1) := by
  intro t fGood mGood fBad
  have ht : t.Nodup := by decide
  have hmemGood : ∀ i : Fin 3, ∀ x ∈ fGood i, x ∈ t := by decide
  have hmGood : ∀ j : Fin t.length, mGood j = ∑ i : Fin 3, (fGood i).count t[j] := by
    intro j
    fin_cases j <;> decide
  have hcomp := batchLogUpEvalGame_complete_advantage_eq_zero (q := 17) ht hmemGood hmGood
  have hlenBad : (∑ i : Fin 3, (fBad i).length) < 17 := by decide
  have hmLt : ∀ j : Fin t.length, mGood j < 17 := by
    intro j
    fin_cases j <;> decide
  have hinvBad : (∃ i : Fin 3, ∃ x ∈ fBad i, x ∉ t) ∨
      (∃ j : Fin t.length, mGood j ≠ ∑ i : Fin 3, (fBad i).count t[j]) :=
    Or.inl ⟨0, 7, by decide, by decide⟩
  have hs1 := batchLogUpGame_sound_advantage_le (q := 17) ht hlenBad hmLt hinvBad
  have hs2 := batchLogUpEvalGame_sound_advantage_le (q := 17) ht hlenBad hmLt hinvBad
  have hcard :
      (Finset.univ.biUnion (fun i : Fin 3 => (fBad i).toFinset) ∪ t.toFinset).card = 5 := by
    decide
  rw [hcard] at hs1 hs2
  have hwrap := batchLogUp_forgedMult_wraparound_advantage_eq_one (q := 17) ht hmemGood hmGood
    ⟨0, by decide⟩
  have hout := batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one (q := 17) (M := 3)
    (7 : ZMod 17)
  have hdup := batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one (q := 17) (1 : ZMod 17)
  refine ⟨hcomp, by simpa using hs1, by simpa using hs2, by norm_num,
    ⟨_, hwrap.1, hwrap.2.2⟩, ⟨_, hout.1, hout.2.2⟩, hdup.2.2.2.2⟩

/-- Concrete base-4 subtable-decomposed LogUp table (`N = 16`, `c = 2`, subtables `[0, 1, 2, 3]`)
over `ZMod 17`: valid witness completeness (`≤ 4 / 17 < 1`) and invalid witness (`16 ∉ {0..15}`)
soundness (`≤ 4 / 17 < 1`). -/
example :
    let spec : SubtableDecompSpec 17 2 16 := {
      virtualTable := fun x => (x.val : ZMod 17)
      subtables := fun _ => [0, 1, 2, 3]
      combine := fun u => u 0 + 4 * u 1
      subtables_nodup := fun k => by fin_cases k <;> decide
      soundDecomp := by
        intro u hu
        have h0 : u 0 ∈ ([0, 1, 2, 3] : List (ZMod 17)) := hu 0
        have h1 : u 1 ∈ ([0, 1, 2, 3] : List (ZMod 17)) := hu 1
        have hdec : ∀ a b : ZMod 17, a ∈ ([0, 1, 2, 3] : List (ZMod 17)) →
            b ∈ ([0, 1, 2, 3] : List (ZMod 17)) →
            ∃ x : Fin 16, (x.val : ZMod 17) = a + 4 * b := by decide
        exact hdec (u 0) (u 1) h0 h1
    }
    let wGood : Fin 4 → ZMod 17 := ![0, 5, 11, 15]
    let subGood : Fin 2 → Fin 4 → ZMod 17 := ![![0, 1, 3, 3], ![0, 1, 2, 3]]
    let wBad : Fin 4 → ZMod 17 := ![0, 5, 16, 15]
    let subBad : Fin 2 → Fin 4 → ZMod 17 := ![![0, 1, 0, 3], ![0, 1, 4, 3]]
    let multsBad : ∀ k : Fin 2, Fin (spec.subtables k).length → ℕ := fun _ _ => 1
    Game.advantage (subtableLogUpGame spec wGood subGood
        (fun k j => (List.ofFn (subGood k)).count (spec.subtables k)[j])) (PMF.pure true) ≤
        (4 : ℝ≥0) / 17 ∧
      Game.advantage (subtableLogUpGame spec wBad subBad multsBad) (PMF.pure false) ≤
        (4 : ℝ≥0) / 17 ∧
      ((4 : ℝ≥0) / 17 < 1) := by
  intro spec wGood subGood wBad subBad multsBad
  have hcombGood : ∀ r : Fin 4, wGood r = spec.combine (fun k => subGood k r) := by
    intro r
    fin_cases r <;> decide
  have hmemGood : ∀ k : Fin 2, ∀ r : Fin 4, subGood k r ∈ spec.subtables k := by
    intro k r
    fin_cases k <;> fin_cases r <;> decide
  have hcomp := subtableLogUpGame_complete_advantage_le spec wGood subGood hcombGood hmemGood
  have hcardGood : (Finset.univ.biUnion fun k : Fin 2 => (spec.subtables k).toFinset).card = 4 := by
    decide
  rw [hcardGood] at hcomp
  have hinvBad : ∃ r : Fin 4, wBad r ∉ Set.range spec.virtualTable := by
    refine ⟨2, ?_⟩
    rintro ⟨x, hx⟩
    revert x hx
    decide
  have hmBad : ∀ k : Fin 2, ∀ j : Fin (spec.subtables k).length, multsBad k j < 17 := by
    intro k j
    simp [multsBad]
  have hsound := subtableLogUpGame_sound_advantage_le spec wBad subBad multsBad (by decide) hmBad
    hinvBad
  have hsupBad : (Finset.univ.sup fun k : Fin 2 =>
      ((List.ofFn (subBad k)).toFinset ∪ (spec.subtables k).toFinset).card) = 5 := by
    decide
  rw [hsupBad] at hsound
  refine ⟨by simpa using hcomp, by simpa using hsound, by norm_num⟩

end BatchedAndSubtableWitnesses

end CslibFrontierTests.Crypto.LogUpSecurity
