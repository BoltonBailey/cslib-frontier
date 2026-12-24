/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusion
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval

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
* Simulator call-budget bounds (`authGMWSim_polyBounded`, `authGMWSimBudget`) across
  `n = 0, 1, 2, 3`.
* Concrete witness of the documented `#1212` barriers: `AuthGMWNetQ.sendOpen` is a no-op when
  another honest party has not yet executed `startOpen` for `(w, r)`, `authGMWAllOpenStarted` flips
  to `true` once all honest parties have (positive), and on the exact same `st`, changing `C` from
  `{2}` to `{1, 2}` flips `authGMWAllOpenStarted` from `false` to `true` while
  `authGMWPartyCanFinalize` returns `pure true` for `i ∈ C` and `pure false` for unready `i ∉ C`
  (negative boundary).
* All-corrupt exact simulation (`eval_exec_authGMW_allCorrupt`) for `n = 0` (`C = ∅`) and
  `n = 3, C = Finset.univ`, against arbitrary environments.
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

/-- Simulator call-budget bounds across `n = 0, 1, 2, 3` and arbitrary `cap`. -/
private example (cap : ℕ → ℕ) :
    authGMWSimBudget 0 = 2 ∧
    authGMWSimBudget 3 = 5 ∧
    (authGMWSim 0 cap).PolyBounded (Polynomial.C (authGMWSimBudget 0)) ∧
    (authGMWSim 1 cap).PolyBounded (Polynomial.C (authGMWSimBudget 1)) ∧
    (authGMWSim 2 cap).PolyBounded (Polynomial.C (authGMWSimBudget 2)) ∧
    (authGMWSim 3 cap).PolyBounded (Polynomial.C (authGMWSimBudget 3)) :=
  ⟨rfl, rfl, authGMWSim_polyBounded 0 cap, authGMWSim_polyBounded 1 cap,
    authGMWSim_polyBounded 2 cap, authGMWSim_polyBounded 3 cap⟩

/-- Concrete `sendOpen` barrier witness (`n = 3`, `C = {2}`): when honest party `0` has started
opening `(0, 2)` and honest party `1` has not, `authGMWAllOpenStarted` is `false` and `sendOpen`
from party `0` returns `(.ack, st)` unchanged (and `closeEval` of the composed real machine is a
no-op); once honest party `1` also starts opening `(0, 2)`, `authGMWAllOpenStarted` becomes `true`
even though corrupted party `2` has `openStarted (0, 2) = false`. -/
private example (κ : ℕ)
    (sub : AuthGMWSubState 3 (fun _ => 2) κ ({2} : Finset (Fin 3))) :
    let C : Finset (Fin 3) := {2}
    let p0 : AuthGMWPartyState 3 :=
      { openStarted := fun wr => decide (wr = (0, 2)) }
    let st : AuthGMWHybridState 3 := ({} : AuthGMWHybridState 3).updParty 0 p0
    let st' : AuthGMWHybridState 3 := st.updParty 1 p0
    authGMWAllOpenStarted C st 0 2 = false ∧
    authGMWAllOpenStarted C st' 0 2 = true ∧
    Machine.closeEval (((corruptRouter C (authGMWProtocol 3 (fun _ => 2) κ C)).handle
        (.inr (.inr (.outer (.sendOpen 0 0 2))))).run (st, sub)) =
      PMF.pure (.inr (.inl .ack), (st, sub)) := by
  intro C p0 st st'
  have hf : authGMWAllOpenStarted C st 0 2 = false := by decide
  have ht : authGMWAllOpenStarted C st' 0 2 = true := by decide
  refine ⟨hf, ht, ?_⟩
  refine (closeEval_authGMWReal_net_eq 3 (fun _ => 2) κ C (.sendOpen 0 0 2) st sub).trans ?_
  have hnet : authGMWNetHandle κ 2 C (.sendOpen 0 0 2) st = pure (.ack, st) := by
    simp [authGMWNetHandle, C, hf]
  have hlp : liftHetMultiParty (authGMWNetHandle κ 2 C (.sendOpen 0 0 2) st) =
      (pure (.ack, st) : ProbOracleComp
        (hetSessionSpec 3 (AuthGMWSubIn 3) (AuthGMWSubOut 3)
          (fun j => RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWSubBackQ 3 j))
          (fun j => RoutedNetR (AuthGMWSubOut 3 j) (AuthGMWSubBackR 3 j))) _) := by
    rw [hnet]
    exact OracleComp.interpret_pure _ _
  let M := hetSessionRouter C fun j => authGMWSubFamily 3 (fun _ => 2) j κ C
  let subM : M.State := sub
  have hce : Machine.closeEval
      (M.runFrom (liftHetMultiParty (authGMWNetHandle κ 2 C (.sendOpen 0 0 2) st)) subM) =
      PMF.pure ((.ack, st), subM) :=
    (congrArg (fun p => Machine.closeEval (M.runFrom p subM)) hlp).trans
      ((congrArg Machine.closeEval (Machine.runFrom_pure M _ subM)).trans
        (Machine.closeEval_pure _))
  exact (congrArg (PMF.map _) hce).trans (PMF.pure_map _ _)

/-- All-corrupt exact simulation witness for `n = 0` (`C = ∅`) and `n = 3, C = Finset.univ`: the
dummy-adversary execution of `authGMWProtocol n cap` and the execution of `fAuthGMW n cap` with
simulator `authGMWSim n cap` have equal output distributions for every environment. -/
private example (cap : ℕ → ℕ) (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0))
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3)) :
    (exec (authGMWProtocol 0 cap) (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
      (exec (fAuthGMW 0 cap).toProtocol (authGMWSim 0 cap) ∅ Z₀ κ z).eval ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) Finset.univ Z₃ κ z).eval =
      (exec (fAuthGMW 3 cap).toProtocol (authGMWSim 3 cap) Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_authGMW_allCorrupt cap κ (fun i => i.elim0) Z₀ z,
    eval_exec_authGMW_allCorrupt cap κ (fun i => Finset.mem_univ i) Z₃ z⟩

/-- Negative boundary witness for the documented `#1212` `C`-branching barriers: on the exact same
hybrid state `st` (where party `0` has `openStarted (0, 2) = true` and party `1` has
`openStarted (0, 2) = false`), `authGMWAllOpenStarted` is `false` under `C = {2}` and `true` under
`C = {1, 2}`; and `authGMWPartyCanFinalize` returns `pure true` for corrupt `2 ∈ {2}` while
returning `pure false` for unready honest `0 ∉ {2}`. -/
private example (κ : ℕ) :
    let p0 : AuthGMWPartyState 3 :=
      { openStarted := fun wr => decide (wr = (0, 2)) }
    let st : AuthGMWHybridState 3 := ({} : AuthGMWHybridState 3).updParty 0 p0
    authGMWAllOpenStarted ({2} : Finset (Fin 3)) st 0 2 = false ∧
    authGMWAllOpenStarted ({1, 2} : Finset (Fin 3)) st 0 2 = true ∧
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 2 {} 0 (.input 0) = pure true ∧
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 0 {} 0 (.input 0) = pure false := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [authGMWPartyCanFinalize]
  · simp [authGMWPartyCanFinalize]

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty
