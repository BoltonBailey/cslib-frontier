/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusion
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.NetPPT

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
* Concrete witnesses for `C.Nonempty`-gated `.abort` (positive at `C = {0, 2}`, negative no-op at
  `C = ∅` for both `n = 1` and `n = 3`), `C`-independent `openReady` / `authGMWAllOpenStarted`
  barriers (including `C = {2}` disjoint from recipient `r = 1`, negative `C = ∅` / unlatched peer
  no-ops, `C = {2}` vs `C = {1, 2}` agreement, and positive `sendOpen` execution once corrupt party
  `2` latches `openReady` and the pad share is delivered), and `authGMWPartyCanFinalize`'s
  documented `#1212` `i ∈ C` boundary.
* All-corrupt exact simulation (`eval_exec_authGMW_allCorrupt`) for `n = 0` (`C = ∅`) and
  `n = 3, C = Finset.univ`, against arbitrary environments.
* Association-list word-state execution equivalence (`eval_exec_fAuthGMWWord_eq`,
  `eval_exec_authGMWWordProtocol_eq`) across `n = 0, 1, 2, 3` and empty, partial, and full
  corruption sets, plus concrete `C = ∅` `.abort` no-op and `openReady` latch checks.
* Strict-PPT certificates at `n = 1, 2, 3` (total party word ports need `n ≥ 1`):
  `fAuthGMWWord_isPPT`, `authGMWSubFamilyWord_isPPT`, `authGMWHybridWord_isPPT`,
  `authGMWWordProtocol_isPPT`, and its `corruptRouter` lift onto `authGMWRealNetPort`.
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
    closeEval_authGMWReal_routedParty 3 cap κ {0, 2} 1 (.queryWire 0) st sub, ?_⟩
  · have h := closeEval_authGMWReal_party 3 cap κ {0, 2} 0 (.commitInput 0 0 true) st sub
    rw [ite_eq_left (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))] at h
    exact h
  · refine (closeEval_authGMWReal_net_abort 3 cap κ {0, 2} st sub).trans ?_
    rw [authGMWSetAbort, ite_eq_left (by decide : ({0, 2} : Finset (Fin 3)).Nonempty)]
    rfl

/-- Positive (`C = {0, 2}`) vs negative (`C = ∅`, for `n = 1` with zero peers and `n = 3`)
witnesses for `C.Nonempty`-gated `AuthGMWNetQ.abort`: at `C = ∅`, `.outer .abort` is a no-op
(`authGMWSetAbort_empty`), leaving `queryWire 0 = none` and out-of-bounds `queryWire 99 = none`;
at `C = {0, 2}`, `.outer .abort` flips honest party `1` to `aborted = true` so `queryWire 0`
returns `some .aborted`. -/
private example (κ : ℕ)
    (sub1 : AuthGMWSubState 1 (fun _ => 3) κ ∅)
    (sub3 : AuthGMWSubState 3 (fun _ => 3) κ ∅) :
    let st1 : AuthGMWHybridState 1 := {}
    let st3 : AuthGMWHybridState 3 := {}
    let stCor : AuthGMWHybridState 3 := authGMWSetAbort ({0, 2} : Finset (Fin 3)) st3
    authGMWSetAbort ∅ st1 = st1 ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 1 (fun _ => 3) κ ∅)).handle
        (.inr (.inr (.outer .abort)))).run (st1, sub1)) =
      PMF.pure (.inr (.inl .ack), (st1, sub1)) ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 (fun _ => 3) κ ∅)).handle
        (.inr (.inr (.outer .abort)))).run (st3, sub3)) =
      PMF.pure (.inr (.inl .ack), (st3, sub3)) ∧
    ((st1.party 0).onInput 3 0 (.queryWire 0)).1 = none ∧
    ((st1.party 0).onInput 3 0 (.queryWire 99)).1 = none ∧
    ((stCor.party 1).onInput 3 1 (.queryWire 0)).1 = some .aborted := by
  intro st1 st3 stCor
  refine ⟨authGMWSetAbort_empty st1, ?_, ?_, rfl, rfl, by decide⟩
  · simpa only [authGMWSetAbort_empty] using
      closeEval_authGMWReal_net_abort 1 (fun _ => 3) κ ∅ st1 sub1
  · simpa only [authGMWSetAbort_empty] using
      closeEval_authGMWReal_net_abort 3 (fun _ => 3) κ ∅ st3 sub3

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

/-- `C`-independence and disjoint-recipient (`C = {2}`, `r = 1`, plus `r = 2` at `C = {2}` vs
`C = {1, 2}`) witnesses for `openReady` and `authGMWAllOpenStarted`:
1. When honest parties `0` and `1` have started opening `(0, 1)` and latched `openReady` while
   party `2` has not, `authGMWAllOpenStarted st.pub 0 1 = false` and `sendOpen 0 0 1` is a no-op
   under both `C = ∅` and `C = {2}`.
2. When only party `0` has latched `openReady (0, 0, 2)`, `sendOpen 0 0 2` behaves identically
   (no-op) at both `C = {2}` and `C = {1, 2}`. -/
private example (κ : ℕ)
    (subE : AuthGMWSubState 3 (fun _ => 2) κ ∅)
    (sub2 : AuthGMWSubState 3 (fun _ => 2) κ ({2} : Finset (Fin 3)))
    (sub12 : AuthGMWSubState 3 (fun _ => 2) κ ({1, 2} : Finset (Fin 3))) :
    let p01 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 1)) }
    let st01 : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady
        (authGMWUpdOpenReady ((({} : AuthGMWHybridState 3).updParty 0 p01).updParty 1 p01) 0 0 1)
        1 0 1
    let p02 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 2)) }
    let st02 : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady (({} : AuthGMWHybridState 3).updParty 0 p02) 0 0 2
    authGMWAllOpenStarted st01.pub 0 1 = false ∧
    authGMWAllOpenStarted (authGMWUpdOpenReady st01 2 0 1).pub 0 1 = true ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 (fun _ => 2) κ ∅)).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (st01, subE)) =
      PMF.pure (.inr (.inl .ack), (st01, subE)) ∧
    Machine.closeEval (((corruptRouter {2} (authGMWProtocol 3 (fun _ => 2) κ {2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (st01, sub2)) =
      PMF.pure (.inr (.inl .ack), (st01, sub2)) ∧
    Machine.closeEval (((corruptRouter {2} (authGMWProtocol 3 (fun _ => 2) κ {2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 2))))).run (st02, sub2)) =
      PMF.pure (.inr (.inl .ack), (st02, sub2)) ∧
    Machine.closeEval (((corruptRouter {1, 2} (authGMWProtocol 3 (fun _ => 2) κ {1, 2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 2))))).run (st02, sub12)) =
      PMF.pure (.inr (.inl .ack), (st02, sub12)) := by
  intro p01 st01 p02 st02
  have noop {C : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ C) (r : Fin 3) (hr : (0 : Fin 3) ≠ r)
      (st : AuthGMWHybridState 3) (hf : authGMWAllOpenStarted st.pub 0 r = false)
      (sub : AuthGMWSubState 3 (fun _ => 2) κ C) :
      Machine.closeEval (((corruptRouter C (authGMWProtocol 3 (fun _ => 2) κ C)).handle
          (.inr (.inr (.outer (.sendOpen 0 0 r))))).run (st, sub)) =
        PMF.pure (.inr (.inl .ack), (st, sub)) := by
    refine (closeEval_authGMWReal_net_eq 3 (fun _ => 2) κ C (.sendOpen 0 0 r) st sub).trans ?_
    have hnet : authGMWNetHandle κ 2 C (.sendOpen 0 0 r) st = pure (.ack, st) := by
      simp only [authGMWNetHandle, dite_eq_left hr, ite_eq_right h0, hf, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    let M := hetSessionRouter C fun j => authGMWSubFamily 3 (fun _ => 2) j κ C
    have hce : Machine.closeEval
        (M.runFrom (liftHetMultiParty (authGMWNetHandle κ 2 C (.sendOpen 0 0 r) st)) sub) =
        PMF.pure ((.ack, st), sub) := by
      rw [hnet]
      exact (congrArg (fun p => Machine.closeEval (M.runFrom p sub))
        (OracleComp.interpret_pure _ _)).trans
        ((congrArg Machine.closeEval (Machine.runFrom_pure M _ sub)).trans
          (Machine.closeEval_pure _))
    exact (congrArg (PMF.map _) hce).trans (PMF.pure_map _ _)
  exact ⟨by decide,
    (authGMWAllOpenStarted_eq_true_iff _ 0 1).mpr fun k => by fin_cases k <;> decide,
    noop (by decide) 1 (by decide) st01 (by decide) subE,
    noop (by decide) 1 (by decide) st01 (by decide) sub2,
    noop (by decide) 2 (by decide) st02 (by decide) sub2,
    noop (by decide) 2 (by decide) st02 (by decide) sub12⟩

/-- Positive `sendOpen` execution witness (`n = 3`, `C = {2}`, disjoint recipient `r = 1`): once
corrupt party `2 ∈ {2}` latches `openReady (2, 0, 1) = true` via `startOpen 2 0 1` (joining honest
parties `0` and `1`) and the `0 × 0` pad share is delivered on edge `{0, 1}`, `sendOpen 0 0 1`
opens the padded share `sh ^^ pad` on edge `{0, 1}` and sets `(st''.party 0).openSent (0, 1) =
true`. -/
private example (κ : ℕ) (sh pad : Bool)
    (sub : AuthGMWSubState 3 (fun _ => 2) κ ({2} : Finset (Fin 3)))
    (hwf : AuthGMWSubWF (fun _ => 2) κ ({2} : Finset (Fin 3)) sub)
    (hdel : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).mulSlots
      (mpGMWMulId κ 0 (.pad (pairRoleOf (1 : Fin 3) 0)))).delivered
        (pairRoleOf (0 : Fin 3) 1) = true)
    (hsh : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).mulSlots
      (mpGMWMulId κ 0 (.pad (pairRoleOf (1 : Fin 3) 0)))).shares = some (pad, pad))
    (hbitSh : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).hcomAnd.hcom.bank
      (pairRoleOf (0 : Fin 3) 1)).bits (mpGMWPairSlot κ 0 .share) = some sh)
    (hbitPad : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).hcomAnd.hcom.bank
      (pairRoleOf (0 : Fin 3) 1)).bits
        (mpGMWPairSlot κ 0 (.pad (pairRoleOf (1 : Fin 3) 0))) = some pad) :
    let C : Finset (Fin 3) := {2}
    let p0 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 1)) }
    let st : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady
        (authGMWUpdOpenReady ((({} : AuthGMWHybridState 3).updParty 0 p0).updParty 1 p0) 0 0 1)
        1 0 1
    let st' := authGMWUpdOpenReady st 2 0 1
    let e := findPair (0 : Fin 3) 1 (by decide)
    Machine.closeEval (((AuthGMWR3 (fun _ => 2) κ C).handle
        (.inr (.inr (.outer (.startOpen 2 0 1))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt st' sub) ∧
    Machine.closeEval (((AuthGMWR3 (fun _ => 2) κ C).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (authGMWMkSt st' sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st'.updParty 0 { st'.party 0 with
          openSent := Function.update (st'.party 0).openSent (0, 1) true })
        (Function.update sub e.succ (hmUpdBank (sub e.succ) (pairRoleOf (0 : Fin 3) 1) fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWPairLinOpen κ 0 (pairRoleOf (1 : Fin 3) 0)) (some (sh ^^ pad)) }))) := by
  intro C p0 st st' e
  refine ⟨?_, ?_⟩
  · refine closeEval_authGMWNet_pure ?_
    dsimp only [authGMWNetHandle]
    rw [ite_eq_left (by decide : (2 : Fin 3) ∈ C), ite_eq_left (by decide)]
    exact authGMWRunSub_pure _ _
  · simpa only [ite_self] using closeEval_sendOpen 0 1 (by decide) 0 pad pad sh hwf (by decide)
      (by decide) rfl rfl (fun k => by fin_cases k <;> decide) rfl hdel hsh hbitSh
      (by simpa only [ite_self] using hbitPad)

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

/-- Negative boundary witness for the documented `#1212` `C`-branching in `finalizeWire`:
`authGMWPartyCanFinalize` returns `pure true` for corrupt `2 ∈ {2}` while returning `pure false`
for unready honest `0 ∉ {2}`. -/
private example (κ : ℕ) :
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 2 {} 0 (.input 0) = pure true ∧
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 0 {} 0 (.input 0) = pure false := by
  refine ⟨?_, ?_⟩
  · simp [authGMWPartyCanFinalize]
  · simp [authGMWPartyCanFinalize]

/-- External-`module` witness for `fAuthGMWWord`, `authGMWWordProtocol`, and `authGMWRealNetPort`:
uniform strict PPT of `fAuthGMWWord 3 (fun _ => 4)`, unconditional `exec` equivalence with
`fAuthGMW` and `authGMWProtocol`, and `authGMWRealNetPort` decoding round-trip. -/
private example {AdvQ₁ AdvR₁ AdvQ₂ AdvR₂ : Type}
    (A₁ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      AdvQ₁ AdvR₁)
    (Z₁ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ₁ AdvR₁)
    (A₂ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      AdvQ₂ AdvR₂)
    (Z₂ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ₂ AdvR₂)
    (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    (fAuthGMWWord 3 (fun _ => 4)).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
      ((exec (fAuthGMWWord 3 (fun _ => 4)).toProtocol A₁ C Z₁ κ z).eval =
        (exec (fAuthGMW 3 (fun _ => 4)).toProtocol A₁ C Z₁ κ z).eval) ∧
      ((exec (authGMWWordProtocol 3 (fun _ => 4)) A₂ C Z₂ κ z).eval =
        (exec (authGMWProtocol 3 (fun _ => 4)) A₂ C Z₂ κ z).eval) ∧
      ((authGMWRealNetPort 3).queryDecoder.decode
          ((authGMWRealNetPort 3).query (.inr (.outer (.startOpen 2 0 1)))) =
        .inr (.outer (.startOpen 2 0 1))) :=
  ⟨fAuthGMWWord_isPPT 3 (Turing.MultiTapeTM.ComputableInPolyTime.const 4),
    eval_exec_fAuthGMWWord_eq 3 (fun _ => 4) A₁ C Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 3 (fun _ => 4) A₂ C Z₂ κ z,
    Turing.MultiTapeTM.Decoder.decode_enc _ _⟩

/-- Concrete word-state boundary witness matching `#22086`: `HybridState.setAbortAll ∅` leaves
state unchanged (whereas `{2}` aborts honest party `0`), `netStartOpen` on corrupt `2 ∈ {2}`
latches `pub.openReady` so `allOpenStarted` holds without touching `party 2`, and `netHandleWord`
simulates `authGMWNetHandle` along `HybridState.toHybridState`. -/
private example (κ : ℕ) :
    let st : AuthGMWWordState.HybridState 3 :=
      { pub := { openReady := [(0, 0, 1), (1, 0, 1)] } }
    let st' := st.updOpenReady 2 0 1
    st.setAbortAll ∅ = st ∧
      ((st.setAbortAll {2}).party 0).openSt.aborted = true ∧
      ((st.setAbortAll {2}).party 2).openSt.aborted = false ∧
      AuthGMWWordState.allOpenStarted st.pub 0 1 = false ∧
      AuthGMWWordState.allOpenStarted st'.pub 0 1 = true ∧
      (Prod.map id (AuthGMWWordState.HybridState.toHybridState 2) <$>
          AuthGMWWordState.netStartOpen κ 2 {2} 2 0 1 st =
        authGMWNetHandle κ 2 {2} (.startOpen 2 0 1) (st.toHybridState 2)) := by
  intro st st'
  refine ⟨ite_eq_right Finset.not_nonempty_empty, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact AuthGMWWordState.map_netHandleWord κ 2 {2} (.startOpen 2 0 1) st

/- Concrete `PartyState.stepInput` transition, capability bounds, and `wireCmdAt` cap check. -/
private example :
    let p0 : AuthGMWWordState.PartyState 2 := {}
    let r0 := p0.stepInput 3 0 (.commitInput 0 0 true)
    let r1 := r0.2.stepInput 3 0 (.commitInput 1 1 false)
    let r2 := r1.2.stepInput 3 0 (.gate 2 (.and 0 1))
    r0.1 = none ∧ r0.2.wireCmdAt 3 0 = some (.input 0) ∧
    r1.2.wire.inputVal = [(0, true)] ∧ r2.2.wireCmdAt 3 2 = some (.gate (.and 0 1)) ∧
    r2.2.wireCmdAt 1 2 = none ∧
    authGMWMultiCap 3 (fun _ => 2) 1 = 82 ∧ authGMWPairCap (fun _ => 2) 1 = 49 := by
  decide

/- External `module`-mode codec round-trip, `stepInput` computability, and `oppt_netHandleWord`
witnesses (`n = 2` and `n = 3`). -/
private example :
    (∀ st : AuthGMWWordState.HybridState 2,
      (AuthGMWWordState.hybridStateDecoder 2).decode
        (AuthGMWWordState.encHybridState 2 st) = st) ∧
    (∀ st : AuthGMWWordState.PartyState 3,
      (AuthGMWWordState.partyStateDecoder 3).decode
        (AuthGMWWordState.encPartyState 3 st) = st) ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (authGMWMultiCap 3 (fun _ => 2)) Turing.MultiTapeTM.encUnary Cslib.Encoding.encNat ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (authGMWPairCap (fun _ => 2)) Turing.MultiTapeTM.encUnary Cslib.Encoding.encNat ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × AuthGMWWordState.PartyState 2) × (Fin 2 × AuthGMWInput 2) =>
        AuthGMWWordState.PartyState.stepInput p.1.1 p.2.1 p.2.2 p.1.2)
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd Cslib.Encoding.encNat
        (AuthGMWWordState.encPartyState 2)) (authGMWPartyPort 2).query)
      (Cslib.Encoding.encProd (authGMWPartyPort 2).reply
        (AuthGMWWordState.encPartyState 2)) ∧
    (Cslib.Probability.IsOraclePPTOn
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd (encPPTParam 2)
        (AuthGMWWordState.encHybridState 2)) (authGMWNetPort 2).query)
      (Cslib.Encoding.encProd (authGMWNetPort 2).reply (AuthGMWWordState.encHybridState 2))
      fun x : (PPTParam 2 × AuthGMWWordState.HybridState 2) × AuthGMWNetQ 2 =>
        let (p, st) := x.1
        Cslib.ProbOracleComp.lowerWith (AuthGMWWordState.subIface 2) p.replyBound
          (AuthGMWWordState.netHandleWord p.secParam 4 p.corrupted x.2 st)) ∧
    (Cslib.Probability.IsOraclePPTOn
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd (encPPTParam 3)
        (AuthGMWWordState.encHybridState 3)) (authGMWNetPort 3).query)
      (Cslib.Encoding.encProd (authGMWNetPort 3).reply (AuthGMWWordState.encHybridState 3))
      fun x : (PPTParam 3 × AuthGMWWordState.HybridState 3) × AuthGMWNetQ 3 =>
        let (p, st) := x.1
        Cslib.ProbOracleComp.lowerWith (AuthGMWWordState.subIface 3) p.replyBound
          (AuthGMWWordState.netHandleWord p.secParam 2 p.corrupted x.2 st)) :=
  ⟨(AuthGMWWordState.hybridStateDecoder 2).decode_enc,
    (AuthGMWWordState.partyStateDecoder 3).decode_enc,
    AuthGMWWordState.computable_authGMWMultiCap 3 (.const 2),
    AuthGMWWordState.computable_authGMWPairCap (.const 2),
    AuthGMWWordState.computable_partyStepInput 2,
    AuthGMWWordState.oppt_netHandleWord 2 (.const 4),
    AuthGMWWordState.oppt_netHandleWord 3 (.const 2)⟩

/-- External-`module` witness for `authGMWSubFamilyWord_isPPT`, `authGMWHybridWord_isPPT`,
`authGMWWordProtocol_isPPT`, and its `corruptRouter` lift onto `authGMWRealNetPort` across
`n = 1` (`pairCount 1 = 0`, `cap = 0`), `n = 2` (`pairCount 2 = 1`, `cap = 4`), and `n = 3`
(`pairCount 3 = 3`, dynamic `cap = id`, testing every session `j : Fin 4`). -/
private example :
    (fAuthGMWWord 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWBackPort 1) ∧
    (authGMWSubFamilyWord 1 (fun _ => 0) 0).IsPPT
      (authGMWSubPartyPort 1 0) (authGMWSubBackPort 1 0) ∧
    (authGMWHybridWord 1 fun _ => 0).IsPPT
      (authGMWPartyPort 1) (authGMWNetPort 1) (authGMWSubPartyPort 1) ∧
    (authGMWWordProtocol 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWCompNetPort 1) ∧
    (∀ j : Fin (pairCount 2 + 1), (authGMWSubFamilyWord 2 (fun _ => 4) j).IsPPT
      (authGMWSubPartyPort 2 j) (authGMWSubBackPort 2 j)) ∧
    (authGMWHybridWord 2 fun _ => 4).IsPPT
      (authGMWPartyPort 2) (authGMWNetPort 2) (authGMWSubPartyPort 2) ∧
    (authGMWWordProtocol 2 fun _ => 4).IsPPT (authGMWPartyPort 2) (authGMWCompNetPort 2) ∧
    (∀ j : Fin (pairCount 3 + 1), (authGMWSubFamilyWord 3 id j).IsPPT
      (authGMWSubPartyPort 3 j) (authGMWSubBackPort 3 j)) ∧
    (authGMWHybridWord 3 id).IsPPT
      (authGMWPartyPort 3) (authGMWNetPort 3) (authGMWSubPartyPort 3) ∧
    (authGMWWordProtocol 3 id).IsPPT (authGMWPartyPort 3) (authGMWCompNetPort 3) ∧
    Protocol.IsPPT (fun κ C => corruptRouter C (authGMWWordProtocol 3 id κ C))
      (authGMWPartyPort 3) (authGMWRealNetPort 3) :=
  let hid := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
  ⟨fAuthGMWWord_isPPT 1 (.const 0),
    authGMWSubFamilyWord_isPPT 1 (.const 0) 0,
    authGMWHybridWord_isPPT 1 (.const 0),
    authGMWWordProtocol_isPPT 1 (.const 0),
    authGMWSubFamilyWord_isPPT 2 (.const 4),
    authGMWHybridWord_isPPT 2 (.const 4),
    authGMWWordProtocol_isPPT 2 (.const 4),
    authGMWSubFamilyWord_isPPT 3 hid,
    authGMWHybridWord_isPPT 3 hid,
    authGMWWordProtocol_isPPT 3 hid,
    (authGMWWordProtocol_isPPT 3 hid).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 3))⟩

/-- Boundary `n = 0, 1, 2, 3` execution-equivalence witnesses for `fAuthGMWWord` and
`authGMWWordProtocol` across empty (`∅`), partial (`{0}`, `{0, 2}`), and full (`Finset.univ`)
corruption sets. -/
private example {AdvQ AdvR : Type}
    (AI₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWBackQ 0) (AuthGMWBackR 0)
      AdvQ AdvR)
    (AR₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWCompNetQ 0) (AuthGMWCompNetR 0)
      AdvQ AdvR)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR)
    (AR₁ : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWCompNetQ 1) (AuthGMWCompNetR 1)
      AdvQ AdvR)
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput AdvQ AdvR)
    (AR₂ : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWCompNetQ 2) (AuthGMWCompNetR 2)
      AdvQ AdvR)
    (Z₂ : Environment 2 (AuthGMWInput 2) AuthGMWOutput AdvQ AdvR)
    (AR₃ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      AdvQ AdvR)
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol AI₀ ∅ Z₀ 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol AI₀ ∅ Z₀ 0 []).eval ∧
    (exec (authGMWWordProtocol 0 fun _ => 0) AR₀ ∅ Z₀ 0 []).eval =
      (exec (authGMWProtocol 0 fun _ => 0) AR₀ ∅ Z₀ 0 []).eval ∧
    (exec (authGMWWordProtocol 1 fun _ => 2) AR₁ ∅ Z₁ κ z).eval =
      (exec (authGMWProtocol 1 fun _ => 2) AR₁ ∅ Z₁ κ z).eval ∧
    (exec (authGMWWordProtocol 1 fun _ => 2) AR₁ Finset.univ Z₁ κ z).eval =
      (exec (authGMWProtocol 1 fun _ => 2) AR₁ Finset.univ Z₁ κ z).eval ∧
    (exec (authGMWWordProtocol 2 id) AR₂ {0} Z₂ κ z).eval =
      (exec (authGMWProtocol 2 id) AR₂ {0} Z₂ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ ∅ Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ ∅ Z₃ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ {0, 2} Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ {0, 2} Z₃ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ Finset.univ Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_fAuthGMWWord_eq 0 _ AI₀ ∅ Z₀ 0 [],
    eval_exec_authGMWWordProtocol_eq 0 _ AR₀ ∅ Z₀ 0 [],
    eval_exec_authGMWWordProtocol_eq 1 _ AR₁ ∅ Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 1 _ AR₁ Finset.univ Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 2 _ AR₂ {0} Z₂ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ ∅ Z₃ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ {0, 2} Z₃ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ Finset.univ Z₃ κ z⟩

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty
