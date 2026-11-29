/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-! Seed preparation, amplification, and composition for verifiers returning binary naturals. -/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

private theorem seededNatSolver {ε : ℝ} (hε : 0 ≤ ε) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ComputesWithErrorInPowerExpTime (fun _ : Bool => (7 : ℕ))
      encBool encNat ε (fun _ => 0) q := by
  have hV : ComputableInPolyTime (fun _ : Bool × List Bool => (7 : ℕ))
      (encPair encBool encBits) encNat := ComputableInPolyTime.const 7
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hV
  have hvPower : ComputableInPowerExpTime (fun _ : Bool × List Bool => (7 : ℕ))
      (encPair encBool encBits) encNat (fun _ => 0) 0 :=
    ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩
  obtain ⟨q, _, hq, hq', hsolver⟩ := ComputesWithErrorInPowerExpTime.of_seededVerifier
    (f := fun _ : Bool => (7 : ℕ)) (ε := ε) (ComputableInPolyTime.const 0)
    zero_lt_one hvPower 0 0 (fun a n _ => by
      have hzero : acceptCount (fun _ : Bool × List Bool => (7 : ℕ) != 7) a n = 0 := by
        simp [acceptCount]
      simpa only [hzero, Nat.cast_zero] using mul_nonneg hε (by positivity : 0 ≤ (2 : ℝ) ^ n))
  exact ⟨q, hq, hq', hsolver⟩

-- The schedule asks for error at most one sixth on true and one third on false.
example : ∃ (q : ℝ) (width : Bool → ℕ) (verify : Bool × List Bool → ℕ),
    0 < q ∧ q < 1 ∧
    ComputableInPowerExpTime width encBool encUnary (fun _ => 0) q ∧
    ComputableInPowerExpTime verify (encPair encBool encBits) encNat (fun _ => 0) q ∧
    (acceptCount (fun x => verify x != 7) true (width true) : ℝ) ≤
      (1 / 6 : ℝ) * 2 ^ width true ∧
    (acceptCount (fun x => verify x != 7) false (width false) : ℝ) ≤
      (1 / 3 : ℝ) * 2 ^ width false := by
  obtain ⟨q, hq, hq', h⟩ := seededNatSolver (ε := 1 / 3) (by norm_num)
  have ht : ComputableInPolyTime Bool.toNat encBool encUnary := .of_finite _
  obtain ⟨width, verify, hw, hv, herr⟩ := h.exists_amplifiedVerifier ht
  refine ⟨q, width, verify, hq, hq', hw, hv, ?_, ?_⟩
  · convert herr true using 1
    norm_num [Bool.toNat]
  · simpa only [Bool.toNat_false, pow_zero, div_one] using herr false

-- Projection changes the input encoding while preserving the solver's error and exponent power.
example : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ComputesWithErrorInPowerExpTime (fun _ : Bool × Bool => (7 : ℕ))
      (encPair encBool encBool) encNat (1 / 3) (fun _ => 0) q := by
  obtain ⟨q, hq, hq', h⟩ := seededNatSolver (ε := 1 / 3) (by norm_num)
  have hproj : ComputableInPolyTime (Prod.fst : Bool × Bool → Bool)
      (encPair encBool encBool) encBool := ComputableInPolyTime.fst _ _
  refine ⟨q, hq, hq', ?_⟩
  simpa only [one_mul, Function.comp_def] using
    h.of_polyTime_reduction (μ := fun _ : Bool × Bool => 0) (b := 1) (K := 0)
      hproj (fun _ => by norm_num) zero_le_one hq.le

-- Two exact binary answers are paired at the original exponent power.
example : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ComputesWithErrorInPowerExpTime (fun _ : Bool => (7, 7))
      encBool (encPair encNat encNat) (1 / 3) (fun _ => 0) q := by
  obtain ⟨q, hq, hq', h⟩ := seededNatSolver (ε := 1 / 3) (by norm_num)
  let encOutput := encPair encNat encNat
  have hid : ComputableInPolyTime (id : ℕ × ℕ → ℕ × ℕ) encOutput encOutput :=
    ComputableInPolyTime.id'
  have hpair := h.combine_polyTime hq.le h hid
  exact ⟨q, hq, hq', hpair⟩
