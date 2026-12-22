/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusion
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonest

/-!
# External-`module` tests for general `n`-party `authGMWProtocol`

Exercises the public surface of `AuthGMWMultiParty/` from an external `module` client without
`import all`:
* End-to-end `UC.exec` honest completeness (`eval_exec_authGMW3HonestEnv`) on all four Boolean
  input pairs `(a, b)` for `C = ∅` (committing inputs, evaluating `and 0 1`, running all `κ + 1`
  sacrifice rounds, finalizing, and opening `a && b` to party `0`).
* End-to-end `UC.exec` collusion-catching regression (`eval_exec_authGMW3CollusionEnv`) for
  `C = {1, 2}` where parties `1` and `2` flip `cross_{1, 2}` and `share_1`, showing exact slip
  probability `(2⁻¹ : ℝ≥0∞) ^ (κ + 1)` (`2⁻¹` at `κ = 0`, `4⁻¹` at `κ = 1`, across arbitrary
  `cCorrupt : ℕ → Bool`).
* Full-parameter slot/mul-ID injectivity (`mpGMWMultiSlot_inj`, `mpGMWPairSlot_inj`,
  `mpGMWMulId_inj`), call-budget bounds including boundary `n = 0, 1, 2, 3`, and closed
  single-step laws under static corruption `C = {0, 2}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAuthGMWMultiParty

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal

/-- End-to-end honest `UC.exec` witness (`C = ∅`) across all four input pairs at `cap := 3` and
`κ = 0, 1`, verifying that party `0` opens `a && b` with probability `1`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 3
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv false false) 0 []).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv false true) 0 [true]).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv true false) 1 []).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv true true) 1 [false]).eval true = 1 :=
  ⟨eval_exec_authGMW3HonestEnv _ 0 (by decide) false false [],
    eval_exec_authGMW3HonestEnv _ 0 (by decide) false true [true],
    eval_exec_authGMW3HonestEnv _ 1 (by decide) true false [],
    eval_exec_authGMW3HonestEnv _ 1 (by decide) true true [false]⟩

/-- End-to-end `C = {1, 2}` collusion-catching regression witness: flipping `cross_{1, 2}` and
`share_1` slips past honest party `0` with probability `2⁻¹` at `κ = 0` and `(2⁻¹) ^ 2` at `κ = 1`
(regardless of `a, b` and `cCorrupt`). -/
private example (a b : Bool) (cCorrupt : ℕ → Bool) :
    let cap : ℕ → ℕ := fun _ => 3
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) 0 []).eval true = 2⁻¹ ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) 1 []).eval true = (2⁻¹ : ℝ≥0∞) ^ 2 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv false false cCorrupt) 2 []).eval true = (2⁻¹ : ℝ≥0∞) ^ 3 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv false false cCorrupt) 0 []).eval true ≠ 1 := by
  intro cap
  have h0 := eval_exec_authGMW3CollusionEnv cap 0 (by decide) a b cCorrupt []
  have h0ff := eval_exec_authGMW3CollusionEnv cap 0 (by decide) false false cCorrupt []
  refine ⟨by simpa using h0, eval_exec_authGMW3CollusionEnv cap 1 (by decide) a b cCorrupt [],
    eval_exec_authGMW3CollusionEnv cap 2 (by decide) false false cCorrupt [], ?_⟩
  rw [h0ff, pow_one, ne_eq, ENNReal.inv_eq_one]
  simp

/-- Non-vacuous slot/mul-ID injectivity, disjointness, capacity bounds, and call-budget bounds
(including degenerate `n = 0, 1` and `cap = fun _ => 0`) from an external `module`. -/
private example (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) (κ w₁ w₂ t : ℕ) (ht : t < κ + 1) :
    PolynomiallyBounded (authGMWMultiCap 3 cap) ∧
    PolynomiallyBounded (authGMWPairCap cap) ∧
    mpGMWMultiSlot 3 κ 0 .share ≠ mpGMWMultiSlot 3 κ 0 .locAnd ∧
    mpGMWPairSlot κ 0 .share ≠ mpGMWPairSlot κ 0 .cross ∧
    mpGMWMulId κ 0 (.sacAY t) ≠ mpGMWMulId κ 0 (.sacYA t) ∧
    (mpGMWMultiSlot 3 κ w₁ (.sacMask t) = mpGMWMultiSlot 3 κ w₂ (.sacProd t) → False) ∧
    (mpGMWMulId κ w₁ .ab = mpGMWMulId κ w₂ .ba → False) ∧
    (∀ n, ∀ j, (authGMWSubFamily n cap j).PolyBounded 1) ∧
    (∀ n, (authGMWHybrid n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n))) ∧
    (∀ n, (authGMWProtocol n cap).PolyBounded (Polynomial.C (authGMWProtocolBudget n))) ∧
    (authGMWProtocol 0 (fun _ => 0)).PolyBounded (Polynomial.C (authGMWProtocolBudget 0)) := by
  refine ⟨authGMWMultiCap_polynomiallyBounded 3 hcap, authGMWPairCap_polynomiallyBounded hcap,
    ?_, ?_, ?_, ?_, ?_,
    fun n j => authGMWSubFamily_polyBounded n cap j,
    fun n => authGMWHybrid_polyBounded n cap,
    fun n => authGMWProtocol_polyBounded n cap,
    authGMWProtocol_polyBounded 0 (fun _ => 0)⟩
  · intro h
    cases (mpGMWMultiSlot_inj (n := 3) (s₁ := .share) (s₂ := .locAnd) trivial trivial h).2
  · intro h
    cases (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .cross) trivial trivial h).2
  · intro h
    cases (mpGMWMulId_inj (m₁ := .sacAY t) (m₂ := .sacYA t) ht ht h).2
  · intro h
    cases (mpGMWMultiSlot_inj (n := 3) (s₁ := .sacMask t) (s₂ := .sacProd t) ht ht h).2
  · intro h
    cases (mpGMWMulId_inj (m₁ := .ab) (m₂ := .ba) trivial trivial h).2

/-- Sacrifice-check soundness (`sacrifice_soundness_pmf`) plus closed single-step laws under static
corruption `C = {0, 2}`. -/
private example (cap : ℕ → ℕ) (κ m : ℕ) (Δc : Fin m → Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ({0, 2} : Finset (Fin 3))) :
    ((PMF.uniformOfFintype (Fin m → Bool)).map fun e =>
      decide (∀ t : Fin m, (Δc t ^^ (e t && true)) = false)) true = (2⁻¹ : ℝ≥0∞) ^ m ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inl (0, .commitInput 0 0 true))).run
      (st, sub)) = PMF.pure (none, (st, sub)) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inr (.inl (1, .queryWire 0)))).run
      (st, sub)) = PMF.pure (.inl none, (st, sub)) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inr (.inr (.outer .abort)))).run
      (st, sub)) = PMF.pure (.inr (.inl .ack),
        ({ st with party := fun i =>
            if i ∈ ({0, 2} : Finset (Fin 3)) then st.party i
            else { st.party i with aborted := true } }, sub)) := by
  refine ⟨sacrifice_soundness_pmf m Δc rfl, ?_,
    closeEval_authGMWReal_routedParty 3 cap κ {0, 2} 1 (.queryWire 0) st sub,
    closeEval_authGMWReal_net_abort 3 cap κ {0, 2} st sub⟩
  have h := closeEval_authGMWReal_party 3 cap κ {0, 2} 0 (.commitInput 0 0 true) st sub
  rw [ite_eq_left (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))] at h
  exact h

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty
