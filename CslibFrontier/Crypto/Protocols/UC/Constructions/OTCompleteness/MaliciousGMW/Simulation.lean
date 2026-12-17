/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact Zero-Error Simulation and Call-Bounded UC Realization for `fAuthGMW`-Hybrid GMW

Proves exact zero-error execution equality (`exec_maliciousGMWAuth_eq`) and call-bounded UC
realization (`realizes_maliciousGMW_in_authGMW`) of `fsfe (MPC.circuitFunctionality n wIn wOut C)`
by the original `fAuthGMW`-hybrid construction `maliciousGMWAuthProtocol n wIn wOut C` with
straight-line simulator `maliciousGMWAuthSim n wIn wOut C`, for arbitrary `n wIn wOut : ℕ` and
Boolean circuit `C : Circuit Boolean.signature (n * wIn) (n * wOut)`.

The OT-hybrid realization of `fAuthGMW` and `κ`-indexed / growing-circuit-family uniformity remain
open under `#1212` (uniform strict-PPT word-port emulation for *fixed* `(n, wIn, wOut, C)` and
finite-state `Protocol.IsPPT` certificates for `maliciousGMWAuthBoundedProtocol` are established
in `MaliciousGMW.Certificates` and `MaliciousGMW.Realize`). Security here holds in this library's
static-corruption, call-bounded, pull-only UC execution model; no equivalence with polynomial-time
ITM UC ([Canetti2020]) is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_maliciousGMWAuth_eq`: exact `ProbComp Bool` execution equality
  for every static coalition `Cset`, environment `Z`, security parameter `κ`, and input `z`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW_in_authGMW`: exact zero-error call-bounded UC
  realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open scoped NNReal

/-! ### Synchronization invariant `AuthSyncEq` and coupling invariant `GMWInv` -/

private structure AuthSyncEq {n : ℕ} (Cset : Finset (Fin n)) (aR aS : AuthGMWState n) : Prop where
  cap_eq : aR.cap = aS.cap
  wireCmd_eq : aR.wireCmd = aS.wireCmd
  openVote_eq : aR.openVote = aS.openVote
  opened_eq : aR.opened = aS.opened
  aborted_eq : aR.aborted = aS.aborted
  wires_isSome : ∀ w, (aR.wires w).isSome = (aS.wires w).isSome
  inputVal_isSome : ∀ w j, (aR.inputVal w j).isSome = (aS.inputVal w j).isSome
  inputVal_corrupt : ∀ w, ∀ c ∈ Cset, aR.inputVal w c = aS.inputVal w c

private theorem AuthSyncEq.evalWireOp_isSome {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) (w : ℕ) (op : AuthGMWWireOp n) :
    (aR.evalWireOp w op).isSome = (aS.evalWireOp w op).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [aR.evalWireOp_isSome_iff_deps, aS.evalWireOp_isSome_iff_deps]
  cases op with
  | input owner => simp [h.inputVal_isSome]
  | gate _ => simp [h.wires_isSome]

private theorem AuthSyncEq.onInput_corrupt {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) {c : Fin n}
    (x : AuthGMWInput n) (hx : ∀ w, x ≠ .queryOpen w) :
    (aR.onInput c x).1 = (aS.onInput c x).1 ∧
      AuthSyncEq Cset (aR.onInput c x).2 (aS.onInput c x).2 := by
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ (aR.wireCmd w c).isNone = true) ↔
        (w < aS.cap ∧ (aS.wireCmd w c).isNone = true) := by simp [h.cap_eq, h.wireCmd_eq]
    by_cases hcnd : w < aR.cap ∧ (aR.wireCmd w c).isNone = true
    · rw [ite_eq_left hcnd, ite_eq_left (hiff.mp hcnd)]
      refine ⟨rfl, h.cap_eq, ?_, h.openVote_eq, h.opened_eq, h.aborted_eq, h.wires_isSome,
        fun w' j => ?_, fun w' c' hc' => ?_⟩
      · funext w' j
        by_cases hww : w' = w ∧ j = c <;> simp [hww, h.wireCmd_eq]
      · by_cases hco : c = owner
        · simp only [hco, ↓reduceIte]
          by_cases hww : w' = w ∧ j = owner <;> simp [hww, h.inputVal_isSome]
        · simp [hco, h.inputVal_isSome]
      · by_cases hco : c = owner
        · simp only [hco, ↓reduceIte]
          by_cases hww : w' = w ∧ c' = owner <;> simp [hww, h.inputVal_corrupt w' c' hc']
        · simp [hco, h.inputVal_corrupt w' c' hc']
    · rw [ite_eq_right hcnd, ite_eq_right (hiff.not.mp hcnd)]
      exact ⟨rfl, h⟩
  | gate w op =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ op.inBounds aR.cap = true ∧ (aR.wireCmd w c).isNone = true) ↔
        (w < aS.cap ∧ op.inBounds aS.cap = true ∧ (aS.wireCmd w c).isNone = true) := by
      simp [h.cap_eq, h.wireCmd_eq]
    by_cases hcnd : w < aR.cap ∧ op.inBounds aR.cap = true ∧ (aR.wireCmd w c).isNone = true
    · rw [ite_eq_left hcnd, ite_eq_left (hiff.mp hcnd)]
      refine ⟨rfl, h.cap_eq, ?_, h.openVote_eq, h.opened_eq, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' j
      by_cases hww : w' = w ∧ j = c <;> simp [hww, h.wireCmd_eq]
    · rw [ite_eq_right hcnd, ite_eq_right (hiff.not.mp hcnd)]
      exact ⟨rfl, h⟩
  | openTo w r =>
    dsimp only [AuthGMWState.onInput]
    by_cases hcnd : w < aR.cap
    · rw [ite_eq_left hcnd, ite_eq_left (h.cap_eq ▸ hcnd)]
      refine ⟨rfl, h.cap_eq, h.wireCmd_eq, ?_, h.opened_eq, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' r' j
      by_cases hww : w' = w ∧ r' = r ∧ j = c <;> simp [hww, h.openVote_eq]
    · rw [ite_eq_right hcnd, ite_eq_right (h.cap_eq ▸ hcnd)]
      exact ⟨rfl, h⟩
  | queryWire w =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ (aR.wires w).isSome = true) ↔
        (w < aS.cap ∧ (aS.wires w).isSome = true) := by simp [h.cap_eq, h.wires_isSome]
    by_cases h1 : w < aR.cap ∧ (aR.wires w).isSome = true
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right h1, ite_eq_right (hiff.not.mp h1), h.aborted_eq]
      split_ifs <;> exact ⟨rfl, h⟩
  | queryOpen w => exact absurd rfl (hx w)

private theorem AuthSyncEq.onBackdoor {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) (bq : AuthGMWBackQ n) :
    (aR.onBackdoor bq).1 = (aS.onBackdoor bq).1 ∧
      AuthSyncEq Cset (aR.onBackdoor bq).2 (aS.onBackdoor bq).2 := by
  cases bq with
  | queryWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    by_cases hw : w < aR.cap
    · rw [ite_eq_left hw, ite_eq_left (h.cap_eq ▸ hw)]
      exact ⟨by simp [h.cap_eq, h.wireCmd_eq, h.wires_isSome, h.aborted_eq], h⟩
    · rw [ite_eq_right hw, ite_eq_right (h.cap_eq ▸ hw)]
      exact ⟨by simp [h.aborted_eq], h⟩
  | queryOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    by_cases hw : w < aR.cap
    · rw [ite_eq_left hw, ite_eq_left (h.cap_eq ▸ hw)]
      exact ⟨by simp [h.openVote_eq, h.opened_eq, h.aborted_eq], h⟩
    · rw [ite_eq_right hw, ite_eq_right (h.cap_eq ▸ hw)]
      exact ⟨by simp [h.aborted_eq], h⟩
  | deliverWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    have hiff : (w < aR.cap ∧ op.inBounds aR.cap = true ∧ (!aR.aborted) = true ∧
        (aR.wires w).isNone = true ∧ ∀ i : Fin n, aR.wireCmd w i = some op) ↔
        (w < aS.cap ∧ op.inBounds aS.cap = true ∧ (!aS.aborted) = true ∧
        (aS.wires w).isNone = true ∧ ∀ i : Fin n, aS.wireCmd w i = some op) := by
      have hnone : (aR.wires w).isNone = (aS.wires w).isNone := by
        have := h.wires_isSome w
        cases hr : aR.wires w <;> cases hs : aS.wires w <;> simp_all
      simp [h.cap_eq, h.aborted_eq, hnone, h.wireCmd_eq]
    by_cases hc : w < aR.cap ∧ op.inBounds aR.cap = true ∧ (!aR.aborted) = true ∧
        (aR.wires w).isNone = true ∧ ∀ i : Fin n, aR.wireCmd w i = some op
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      have hev := h.evalWireOp_isSome w op
      cases hR : aR.evalWireOp w op <;> cases hS : aS.evalWireOp w op
      · exact ⟨rfl, h⟩
      · simp [hR, hS] at hev
      · simp [hR, hS] at hev
      · refine ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, h.opened_eq, h.aborted_eq,
          fun w' => by by_cases hww : w' = w <;> simp [hww, h.wires_isSome],
          h.inputVal_isSome, h.inputVal_corrupt⟩
    · rw [ite_eq_right hc, ite_eq_right (hiff.not.mp hc)]
      exact ⟨rfl, h⟩
  | deliverOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    have hiff : (w < aR.cap ∧ (!aR.aborted) = true ∧ (aR.wires w).isSome = true ∧
        ∀ i : Fin n, aR.openVote w r i = true) ↔
        (w < aS.cap ∧ (!aS.aborted) = true ∧ (aS.wires w).isSome = true ∧
        ∀ i : Fin n, aS.openVote w r i = true) := by
      simp [h.cap_eq, h.aborted_eq, h.wires_isSome, h.openVote_eq]
    by_cases hc : w < aR.cap ∧ (!aR.aborted) = true ∧ (aR.wires w).isSome = true ∧
        ∀ i : Fin n, aR.openVote w r i = true
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      refine ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, ?_, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' r'
      by_cases hwr : w' = w ∧ r' = r <;> simp [hwr, h.opened_eq]
    · rw [ite_eq_right hc, ite_eq_right (hiff.not.mp hc)]
      exact ⟨rfl, h⟩
  | abort =>
    exact ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, h.opened_eq, rfl,
      h.wires_isSome, h.inputVal_isSome, h.inputVal_corrupt⟩

private structure GMWInv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (rSt : (Fin n → Bool) × AuthGMWState n)
    (iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)) : Prop where
  inBoundsR : rSt.2.InBounds (gmwCapVal n wIn wOut C)
  submitted_eq : ∀ h ∉ Cset, rSt.1 h = (iSt.2.inputs h).isSome
  honest_unsub : ∀ h ∉ Cset, rSt.1 h = false →
    (∀ w, rSt.2.wireCmd w h = none) ∧ (∀ w, rSt.2.inputVal w h = none) ∧
    (∀ w r, rSt.2.openVote w r h = false)
  honest_sub : ∀ h ∉ Cset, rSt.1 h = true →
    (∀ w, rSt.2.wireCmd w h = gmwSpecOp n wIn wOut C w) ∧
    (∀ w r, rSt.2.openVote w r h = decide (w ∈ gmwPartyOpenWires n wIn wOut C r)) ∧
    (∀ xh, iSt.2.inputs h = some xh → ∀ k, rSt.2.inputVal (gmwInputWire n wIn h k) h = some (xh k))
  corrupt_inputs : ∀ c ∈ Cset, ∀ xc, iSt.2.inputs c = some xc →
    ∀ k, rSt.2.inputVal (gmwInputWire n wIn c k) c = some (xc k)
  sync : AuthSyncEq Cset rSt.2 (gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState)
  wire_deps : WireDeps n wIn wOut C rSt.2
  wires_val : ∀ x : Fin n → BitString wIn,
    (∀ i k b, rSt.2.inputVal (gmwInputWire n wIn i k) i = some b → x i k = b) →
    ∀ w b, rSt.2.wires w = some b → b = gmwExpectedVal n wIn wOut C x w
  opened_spec : ∀ w r, rSt.2.opened w r = true →
    w ∈ gmwPartyOpenWires n wIn wOut C r ∧ (rSt.2.wires w).isSome = true
  delivered_honest : ∀ h ∉ Cset,
    iSt.2.delivered h = decide (∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true)
  delivered_corrupt : ∀ c ∈ Cset, (∃ w, rSt.2.opened w c = true) → iSt.2.delivered c = true
  delivered_allSub : ∀ i, iSt.2.delivered i = true → iSt.2.allSubmitted = true
  aborted_eq : rSt.2.aborted = iSt.2.aborted
  inputVal_of_cmd_none : ∀ w j, rSt.2.wireCmd w j = none → rSt.2.inputVal w j = none

private theorem GMWInv.eval_wire_of_allSub {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true)
    {w : ℕ} {b : Bool} (hw : rSt.2.wires w = some b) :
    b = gmwExpectedVal n wIn wOut C (fun i => (iSt.2.inputs i).get (hall i)) w := by
  refine hI.wires_val _ (fun i k b' hval => ?_) w b hw
  obtain ⟨xi, hxi⟩ := Option.isSome_iff_exists.mp (hall i)
  have hget : (iSt.2.inputs i).get (hall i) = xi := by simp [hxi]
  rw [hget]
  by_cases hi : i ∈ Cset
  · exact Option.some.inj ((hI.corrupt_inputs i hi xi hxi k).symm.trans hval)
  · have hsub : rSt.1 i = true := (hI.submitted_eq i hi).trans (by simp [hxi])
    exact Option.some.inj (((hI.honest_sub i hi hsub).2.2 xi hxi k).symm.trans hval)

private theorem gmwSimSyncHonest_eq_self {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub : Fin n → Bool} {a : AuthGMWState n}
    (ha : ∀ h ∉ Cset, sub h = true →
      (∀ w, a.wireCmd w h = gmwSpecOp n wIn wOut C w) ∧
      (∀ w, a.inputVal w h = if hw : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, hw⟩).1 = h then some false else none else none) ∧
      (∀ w r, a.openVote w r h = decide (w ∈ gmwPartyOpenWires n wIn wOut C r))) :
    gmwSimSyncHonest C Cset sub a = a := by
  cases a with | mk cap wires inputVal wireCmd openVote opened aborted =>
    simp only [gmwSimSyncHonest, AuthGMWState.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · funext w j
      by_cases hj : j ∉ Cset ∧ sub j = true
      · rw [ite_eq_left hj]
        exact ((ha j hj.1 hj.2).2.1 w).symm
      · simp [hj]
    · funext w j
      by_cases hj : j ∉ Cset ∧ sub j = true
      · rw [ite_eq_left hj]
        exact ((ha j hj.1 hj.2).1 w).symm
      · simp [hj]
    · funext w r j
      by_cases hj : j ∉ Cset ∧ sub j = true
      · rw [ite_eq_left hj]
        exact ((ha j hj.1 hj.2).2.2 w r).symm
      · simp [hj]

private theorem gmwSimSyncHonest_ofAuthState_eq {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub sub' : Fin n → Bool} {a a' : AuthGMWState n}
    (hin : a'.InBounds (gmwCapVal n wIn wOut C))
    (hsub : ∀ h ∉ Cset, sub' h = sub h)
    (hcmd : ∀ h ∉ Cset, ∀ w, a'.wireCmd w h = (gmwSimSyncHonest C Cset sub a).wireCmd w h)
    (hinV : ∀ h ∉ Cset, ∀ w, a'.inputVal w h = (gmwSimSyncHonest C Cset sub a).inputVal w h)
    (hov : ∀ h ∉ Cset, ∀ w r, a'.openVote w r h = (gmwSimSyncHonest C Cset sub a).openVote w r h) :
    gmwSimSyncHonest C Cset sub'
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) a').toAuthState = a' := by
  rw [BoundedAuthState.toAuthState_ofAuthState hin]
  refine gmwSimSyncHonest_eq_self fun h hh hsh => ?_
  have hsh' : sub h = true := (hsub h hh).symm.trans hsh
  exact ⟨fun w => by simp [hcmd h hh w, gmwSimSyncHonest, hh, hsh'],
    fun w => by simp [hinV h hh w, gmwSimSyncHonest, hh, hsh'],
    fun w r => by simp [hov h hh w r, gmwSimSyncHonest, hh, hsh']⟩

private theorem gmwSimSyncHonest_ofAuthState_onBackdoor {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (Cset : Finset (Fin n))
    (sub sub' : Fin n → Bool) (b : BoundedAuthState n (gmwCapVal n wIn wOut C))
    (bq : AuthGMWBackQ n) (hsub : ∀ h ∉ Cset, sub' h = sub h) :
    gmwSimSyncHonest C Cset sub'
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
        ((gmwSimSyncHonest C Cset sub b.toAuthState).onBackdoor bq).2).toAuthState =
      ((gmwSimSyncHonest C Cset sub b.toAuthState).onBackdoor bq).2 := by
  obtain ⟨_, hf_cmd, hf_in, hf_ov⟩ :=
    AuthGMWState.onBackdoor_fields bq (gmwSimSyncHonest C Cset sub b.toAuthState)
  exact gmwSimSyncHonest_ofAuthState_eq
    ((gmwSimSyncHonest_inBounds b.toAuthState_inBounds).onBackdoor bq) hsub
    (fun _ _ _ => congrFun (congrFun hf_cmd _) _)
    (fun _ _ _ => congrFun (congrFun hf_in _) _)
    (fun _ _ _ _ => congrFun (congrFun (congrFun hf_ov _) _) _)

private theorem gmwInv_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n)) :
    GMWInv C Cset (fun _ => false, { cap := gmwCapVal n wIn wOut C }) ({}, {}) := by
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, (fun _ _ _ h => nomatch h),
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), ?_, ⟨fun _ h => nomatch h⟩,
    (fun _ _ _ _ h => nomatch h), (fun _ _ h => nomatch h), fun h _ => ?_,
    (fun _ _ ⟨_, h⟩ => nomatch h), (fun _ h => nomatch h), rfl, fun _ _ _ => rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_, rfl, fun _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · funext w j; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · funext w r j; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · funext w r; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
  · symm
    rw [decide_eq_false_iff_not]
    intro hall
    exact Bool.false_ne_true (hall _ (mem_gmwPartyOpenWires_iff.mpr (Or.inl rfl)))

private theorem GMWInv.of_honest_st_eq {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {st st' : Fin n → Bool} {a : AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset (st, a) iSt) (heq : ∀ h ∉ Cset, st' h = st h) :
    GMWInv C Cset (st', a) iSt :=
  ⟨hI.inBoundsR, fun h hh => (heq h hh).trans (hI.submitted_eq h hh),
    fun h hh hf => hI.honest_unsub h hh ((heq h hh).symm.trans hf),
    fun h hh ht => hI.honest_sub h hh ((heq h hh).symm.trans ht),
    hI.corrupt_inputs, hI.sync, hI.wire_deps, hI.wires_val, hI.opened_spec,
    hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub, hI.aborted_eq,
    hI.inputVal_of_cmd_none⟩

/-! ### Per-transition preservation lemmas for `GMWInv` -/

private theorem gmwStep_honest_input {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) (x : BitString wIn)
    {a' : AuthGMWState n}
    (ha_true : rSt.1 h = true → a' = rSt.2)
    (ha_false : rSt.1 h = false →
      a'.cap = rSt.2.cap ∧ a'.wires = rSt.2.wires ∧ a'.opened = rSt.2.opened ∧
      a'.aborted = rSt.2.aborted ∧
      (rSt.2.InBounds (gmwCapVal n wIn wOut C) → a'.InBounds (gmwCapVal n wIn wOut C)) ∧
      (∀ w j, a'.wireCmd w j = if j = h then gmwSpecOp n wIn wOut C w else rSt.2.wireCmd w j) ∧
      (∀ w j, a'.inputVal w j =
        if j = h then
          if hw : w < n * wIn then
            if (finProdFinEquiv.symm ⟨w, hw⟩).1 = h then some (x (finProdFinEquiv.symm ⟨w, hw⟩).2)
            else none
          else none
        else rSt.2.inputVal w j) ∧
      (∀ w r j, a'.openVote w r j =
        if j = h then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else rSt.2.openVote w r j)) :
    GMWInv C Cset (if rSt.1 h then rSt.1 else Function.update rSt.1 h true, a')
      (iSt.1, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) h (.input x) iSt.2).2) := by
  have hsub := hI.submitted_eq h hh
  by_cases hst : rSt.1 h = true
  · have hnone : (iSt.2.inputs h).isNone = false := by
      cases hi : iSt.2.inputs h <;> simp [hi] at hsub <;> simp [hst] at hsub ⊢
    simpa [hst, ha_true hst, SFEState.input, hnone] using hI
  · have hstf : rSt.1 h = false := Bool.eq_false_iff.mpr hst
    have hnone : (iSt.2.inputs h).isNone = true := by
      cases hi : iSt.2.inputs h <;> simp [hi, hstf] at hsub ⊢
    obtain ⟨hfree, hin0, _⟩ := hI.honest_unsub h hh hstf
    obtain ⟨hcap, hwires, hopen, hab, hinB, hcmd, hin, hov⟩ := ha_false hstf
    set sfe' : SFEState n (BitString wIn) :=
      { iSt.2 with inputs := Function.update iSt.2.inputs h (some x) }
    have hsub_ne : ∀ j ≠ h, sfe'.status.submitted j = iSt.2.status.submitted j := fun j hjh => by
      simp [sfe', SFEState.status, Function.update_of_ne hjh]
    simp only [hstf, Bool.false_eq_true, ↓reduceIte, SFEState.input, hnone]
    change GMWInv C Cset (Function.update rSt.1 h true, a') (iSt.1, sfe')
    refine ⟨hinB hI.inBoundsR,
      fun j hj => by by_cases hjh : j = h <;> simp [sfe', hjh, hI.submitted_eq j hj],
      ?_, ?_, ?_, ?_, ?_, ?_,
      fun w r hop => ⟨(hI.opened_spec w r (hopen ▸ hop)).1,
        hwires ▸ (hI.opened_spec w r (hopen ▸ hop)).2⟩,
      fun j hj => by simpa [sfe', hopen] using hI.delivered_honest j hj,
      fun c hc ⟨w, hw⟩ => hI.delivered_corrupt c hc ⟨w, hopen ▸ hw⟩,
      fun i hi => by
        have hall := hI.delivered_allSub i hi
        simp only [SFEState.allSubmitted, decide_eq_true_eq] at hall ⊢
        intro j
        by_cases hjh : j = h <;> simp [sfe', hjh, hall j],
      hab.trans hI.aborted_eq, ?_⟩
    · intro j hj hjf
      have hjh : j ≠ h := fun heq => by simp [heq] at hjf
      obtain ⟨h1, h2, h3⟩ := hI.honest_unsub j hj (by simpa [hjh] using hjf)
      exact ⟨fun w => by simp [hcmd, hjh, h1], fun w => by simp [hin, hjh, h2],
        fun w r => by simp [hov, hjh, h3]⟩
    · intro j hj hjt
      by_cases hjh : j = h
      · subst hjh
        refine ⟨fun w => by simp [hcmd], fun w r => by simp [hov], fun xj hxj k => ?_⟩
        simp only [sfe', Function.update_self, Option.some.injEq] at hxj
        subst hxj
        rw [hin]
        simp only [↓reduceIte, gmwInputWire_eq, (finProdFinEquiv (j, k)).isLt, ↓reduceDIte,
          Fin.eta, Equiv.symm_apply_apply]
      · obtain ⟨h1, h2, h3⟩ := hI.honest_sub j hj (by simpa [hjh] using hjt)
        exact ⟨fun w => by simp [hcmd, hjh, h1], fun w r => by simp [hov, hjh, h2],
          fun xj hxj k => by
            rw [hin, ite_eq_right hjh]
            exact h3 xj (by simpa [sfe', Function.update_of_ne hjh] using hxj) k⟩
    · intro c hc xc hxc k
      have hch : c ≠ h := fun heq => hh (heq ▸ hc)
      rw [hin, ite_eq_right hch]
      exact hI.corrupt_inputs c hc xc (by simpa [sfe', Function.update_of_ne hch] using hxc) k
    · refine ⟨hcap.trans hI.sync.cap_eq, ?_, ?_, hopen.trans hI.sync.opened_eq,
        hab.trans hI.sync.aborted_eq, fun w => hwires ▸ hI.sync.wires_isSome w,
        fun w j => ?_, fun w c hc => ?_⟩
      · funext w j
        by_cases hjh : j = h
        · simp [hcmd, hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
        · rw [hcmd, ite_eq_right hjh, congrFun (congrFun hI.sync.wireCmd_eq w) j]
          simp only [gmwSimSyncHonest, hsub_ne j hjh]
      · funext w r j
        by_cases hjh : j = h
        · simp [hov, hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
        · rw [hov, ite_eq_right hjh, congrFun (congrFun (congrFun hI.sync.openVote_eq w) r) j]
          simp only [gmwSimSyncHonest, hsub_ne j hjh]
      · by_cases hjh : j = h
        · subst hjh
          simp only [hin, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe', Function.update_self,
            Option.isSome_some, hh, not_false_eq_true, and_self]
          split_ifs <;> rfl
        · simpa [hin, hjh, gmwSimSyncHonest, SFEState.status, sfe', Function.update_of_ne hjh] using
            hI.sync.inputVal_isSome w j
      · have hch : c ≠ h := fun heq => hh (heq ▸ hc)
        simpa [hin, hch, gmwSimSyncHonest, SFEState.status, sfe', Function.update_of_ne hch] using
          hI.sync.inputVal_corrupt w c hc
    · refine ⟨fun w hw => ?_⟩
      obtain ⟨op, hop, hdeps, hin'⟩ := hI.wire_deps.spec w (hwires ▸ hw)
      refine ⟨op, hop, fun u hu => hwires ▸ hdeps u hu, fun owner heq => ?_⟩
      obtain ⟨h1, h2⟩ := hin' owner heq
      have hne : owner ≠ h := fun hoh => by simp [hoh, hfree w] at h2
      simp [hin, hcmd, hne, h1, h2]
    · intro x' hx' w b hw
      refine hI.wires_val x' (fun i k b' hval => ?_) w b (hwires ▸ hw)
      have hne : i ≠ h := fun hih => by simp [hih, hin0] at hval
      exact hx' i k b' (by simp [hin, hne, hval])
    · intro w j hj
      rw [hcmd] at hj
      by_cases hjh : j = h
      · subst hjh
        simp only [↓reduceIte, hin] at hj ⊢
        split_ifs with hw
        · exact nomatch (hj ▸ gmwSpecOp_eq_some_iff.mpr
            (mem_gmwWireSpec_input_iff (C := C).mpr ⟨hw, rfl⟩))
        · rfl
        · rfl
      · simpa [hin, hjh] using hI.inputVal_of_cmd_none w j (by simpa [hjh] using hj)

private theorem gmwStep_honest_query {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) :
    gmwDecodedOpenOut n wIn wOut C h rSt.2 =
      iSt.2.partyOutput (MPC.circuitFunctionality n wIn wOut C) h := by
  simp only [SFEState.partyOutput, hI.delivered_honest h hh]
  by_cases hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true
  · have hsub : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      have hd := hI.delivered_allSub h (by rw [hI.delivered_honest h hh]; exact decide_eq_true hall)
      simpa [SFEState.allSubmitted] using hd
    rw [decide_eq_true hall, ite_eq_left rfl]
    simp only [SFEState.eval?, dite_eq_left hsub, Option.map_some]
    refine gmwDecodedOpenOut_eq_output hall fun j => ?_
    have hmem : gmwOutWire n wIn wOut C h j ∈ gmwPartyOpenWires n wIn wOut C h :=
      mem_gmwPartyOpenWires_iff.mpr (Or.inr ⟨j, rfl⟩)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.opened_spec _ h (hall _ hmem)).2
    have hval := hI.eval_wire_of_allSub hsub hb
    rw [gmwExpectedVal_outWire] at hval
    exact hval ▸ hb
  · rw [gmwDecodedOpenOut_of_not_all hall, decide_eq_false hall, ite_eq_right Bool.false_ne_true,
      hI.aborted_eq]

private theorem gmwStep_corrupt_input {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {c : Fin n} (hc : c ∈ Cset) (x : AuthGMWInput n)
    (hx : ∀ w, x ≠ .queryOpen w) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (rSt.2.onInput c x).1 = (aS₁.onInput c x).1 ∧
    GMWInv C Cset (rSt.1, (rSt.2.onInput c x).2)
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (aS₁.onInput c x).2, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  obtain ⟨hrep, hsync'⟩ := hI.sync.onInput_corrupt x hx
  obtain ⟨_, hw, ho, hab, hcmd_ne, hin_ne, hov_ne, hin_all, hcmd_m⟩ :=
    AuthGMWState.onInput_frame c x rSt.2
  obtain ⟨hin_m, hnone'⟩ := hin_all hI.inputVal_of_cmd_none
  obtain ⟨_, _, _, _, hcmdS, hinS, hovS, _, _⟩ := AuthGMWState.onInput_frame c x aS₁
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onInput c x)
    (fun _ _ => rfl)
    (fun h hh w => hcmdS w h (fun heq => hh (heq ▸ hc)))
    (fun h hh w => hinS w h (fun heq => hh (heq ▸ hc)))
    (fun h hh w r => hovS w r h (fun heq => hh (heq ▸ hc)))
  refine ⟨hrep, hI.inBoundsR.onInput c x, hI.submitted_eq, ?_, ?_,
    fun c' hc' xc hxc k => hin_m _ _ _ (hI.corrupt_inputs c' hc' xc hxc k),
    hsync_rt.symm ▸ hsync', ?_,
    fun x' hx' w b hwb =>
      hI.wires_val x' (fun i k b' hb' => hx' i k b' (hin_m _ _ _ hb')) w b (hw ▸ hwb),
    fun w r hop => ⟨(hI.opened_spec w r (ho ▸ hop)).1, hw ▸ (hI.opened_spec w r (ho ▸ hop)).2⟩,
    fun h hh => by simpa [ho] using hI.delivered_honest h hh,
    fun c' hc' ⟨w, hwc⟩ => hI.delivered_corrupt c' hc' ⟨w, ho ▸ hwc⟩,
    hI.delivered_allSub, hab.trans hI.aborted_eq, hnone'⟩
  · intro h hh hf
    have hne : h ≠ c := fun heq => hh (heq ▸ hc)
    obtain ⟨h1, h2, h3⟩ := hI.honest_unsub h hh hf
    exact ⟨fun w => (hcmd_ne w h hne).trans (h1 w),
      fun w => (hin_ne w h hne).trans (h2 w),
      fun w r => (hov_ne w r h hne).trans (h3 w r)⟩
  · intro h hh ht
    have hne : h ≠ c := fun heq => hh (heq ▸ hc)
    obtain ⟨h1, h2, h3⟩ := hI.honest_sub h hh ht
    exact ⟨fun w => (hcmd_ne w h hne).trans (h1 w),
      fun w r => (hov_ne w r h hne).trans (h2 w r),
      fun xh hxh k => (hin_ne _ h hne).trans (h3 xh hxh k)⟩
  · refine ⟨fun w hwd => ?_⟩
    obtain ⟨op, hop, hdeps, hin⟩ := hI.wire_deps.spec w (hw ▸ hwd)
    refine ⟨op, hop, fun u hu => hw ▸ hdeps u hu, fun owner heq => ?_⟩
    obtain ⟨h1, h2⟩ := hin owner heq
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨by simp [hin_m _ _ _ hb], hcmd_m _ _ _ h2⟩

private theorem gmwStep_corrupt_queryOpen {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (κ : ℕ) {c : Fin n} (hc : c ∈ Cset) (w : ℕ) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimCorruptOpenReply C aS₁ c w)) iSt.2 =
      pure ((rSt.2.onInput c (.queryOpen w)).1, iSt.2) ∧
    GMWInv C Cset rSt (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    (gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  refine ⟨?_, { hI with sync := hsync_rt.symm ▸ hI.sync }⟩
  dsimp only [gmwSimCorruptOpenReply, AuthGMWState.onInput]
  rw [← hI.sync.cap_eq, ← hI.sync.opened_eq, ← hI.sync.aborted_eq]
  split_ifs with h1 h2 h3
  · subst h2
    obtain ⟨_, hdef⟩ := hI.opened_spec _ c h1.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      simpa [SFEState.allSubmitted] using
        hI.delivered_allSub c (hI.delivered_corrupt c hc ⟨_, h1.2⟩)
    have hval := hI.eval_wire_of_allSub hall hb
    rw [gmwExpectedVal_zeroBarrier] at hval
    subst hval
    simp only [hb, Option.map_some]
    uc_norm [liftNet]
  · dsimp only [liftNet, queryNet]
    uc_norm [corruptRouter_fsfe_handle_inl_run _ _ hc]
    simp only [SFEState.input]
    let f := MPC.circuitFunctionality n wIn wOut C
    have hdel : iSt.2.delivered c = true := hI.delivered_corrupt c hc ⟨w, h1.2⟩
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      simpa [SFEState.allSubmitted] using hI.delivered_allSub c hdel
    have hpo : iSt.2.partyOutput f c =
        some (.output (f (fun i => (iSt.2.inputs i).get (hall i)) c)) := by
      simp [SFEState.partyOutput, hdel, SFEState.eval?, hall]
    rw [show iSt.2.partyOutput (MPC.circuitFunctionality n wIn wOut C) c =
      some (.output (f (fun i => (iSt.2.inputs i).get (hall i)) c)) from hpo]
    obtain ⟨hmem, hdef⟩ := hI.opened_spec w c h1.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    have hval := hI.eval_wire_of_allSub hall hb
    rcases mem_gmwPartyOpenWires_iff.mp hmem with rfl | ⟨j, rfl⟩
    · exact absurd rfl h2
    · rw [gmwExpectedVal_outWire] at hval
      have hlt : gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C < n * wOut := by
        rw [gmwOutWire_sub_outBase]
        exact (finProdFinEquiv (c, j)).isLt
      have hj : (finProdFinEquiv.symm
          (⟨gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C, hlt⟩ : Fin (n * wOut))).2 = j := by
        have heq : (⟨gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C, hlt⟩ : Fin (n * wOut)) =
            finProdFinEquiv (c, j) := Fin.ext (gmwOutWire_sub_outBase n wIn wOut C c j)
        simp [heq]
      simp only [hb, Option.map_some, hval, hj, f]
      uc_norm
  · exfalso
    obtain ⟨hmem, _⟩ := hI.opened_spec w c h1.2
    rcases mem_gmwPartyOpenWires_iff.mp hmem with rfl | ⟨j, rfl⟩
    · exact h2 rfl
    · exact h3 (gmwOutWire_bounds n wIn wOut C c j)
  · uc_norm [liftNet]
  · uc_norm [liftNet]

private theorem gmwStep_backdoor_deliverWire {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset)
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (w : ℕ) (op : AuthGMWWireOp n) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverWire w op)).2)
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
        (aS₁.onBackdoor (.deliverWire w op)).2, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverWire w op)
  have hsync_f := (gmwSimSyncHonest_ofAuthState_onBackdoor Cset iSt.2.status.submitted
    iSt.2.status.submitted iSt.1 (.deliverWire w op) (fun _ _ => rfl)).symm ▸ hsync'
  have hinB' := hI.inBoundsR.onBackdoor (.deliverWire w op)
  dsimp only [AuthGMWState.onBackdoor] at hsync_f hinB' ⊢
  by_cases hcond : w < rSt.2.cap ∧ op.inBounds rSt.2.cap = true ∧ (!rSt.2.aborted) = true ∧
      (rSt.2.wires w).isNone = true ∧ ∀ i : Fin n, rSt.2.wireCmd w i = some op
  · rw [ite_eq_left hcond] at hsync_f hinB' ⊢
    cases hev : rSt.2.evalWireOp w op with
    | none =>
      rw [hev] at hsync_f
      exact { hI with sync := hsync_f }
    | some v =>
      rw [hev] at hsync_f hinB'
      have hsub₀ : rSt.1 h₀ = true := by
        cases hst : rSt.1 h₀ with
        | true => rfl
        | false =>
          have hnone := (hI.honest_unsub h₀ hh₀ hst).1 w
          rw [hcond.2.2.2.2 h₀] at hnone
          cases hnone
      have hspec : (w, op) ∈ gmwWireSpec n wIn wOut C := by
        have hcmd₀ := (hI.honest_sub h₀ hh₀ hsub₀).1 w
        rw [hcond.2.2.2.2 h₀] at hcmd₀
        exact gmwSpecOp_eq_some_iff.mp hcmd₀.symm
      refine ⟨hinB', hI.submitted_eq, hI.honest_unsub, hI.honest_sub, hI.corrupt_inputs,
        hsync_f, ?_, ?_, ?_, hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub,
        hI.aborted_eq, hI.inputVal_of_cmd_none⟩
      · refine ⟨fun w' hw' => ?_⟩
        by_cases hww : w' = w
        · subst hww
          refine ⟨op, hspec, fun u hu => ?_, fun owner heq => ?_⟩
          · have hud : (rSt.2.wires u).isSome = true := by
              cases op with
              | input _ => cases hu
              | gate g =>
                exact (rSt.2.evalWireOp_isSome_iff_deps w' (.gate g)).mp (by simp [hev]) u hu
            by_cases huw : u = w' <;> simp [huw, hud]
          · subst heq
            exact ⟨by simp [AuthGMWState.evalWireOp] at hev; simp [hev], hcond.2.2.2.2 owner⟩
        · simp only [hww, ↓reduceIte] at hw'
          obtain ⟨op', hop', hdeps, hin⟩ := hI.wire_deps.spec w' hw'
          exact ⟨op', hop', fun u hu => by by_cases huw : u = w <;> simp [huw, hdeps u hu], hin⟩
      · intro x hx w' b hwb
        by_cases hww : w' = w
        · subst hww
          simp only [↓reduceIte, Option.some.injEq] at hwb
          subst hwb
          exact evalWireOp_eq_gmwExpectedVal (a := rSt.2) hx (hI.wires_val x hx) hspec hev
        · simp only [hww, ↓reduceIte] at hwb
          exact hI.wires_val x hx w' b hwb
      · intro w' r hop
        obtain ⟨h1, h2⟩ := hI.opened_spec w' r hop
        exact ⟨h1, by by_cases hww : w' = w <;> simp [hww, h2]⟩
  · rw [ite_eq_right hcond] at hsync_f ⊢
    exact { hI with sync := hsync_f }

private theorem gmwStep_backdoor_deliverOpen {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset)
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (κ : ℕ) (w : ℕ) (r : Fin n) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    let aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
    let prog : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
      if aS₂.opened w r && !aS₁.opened w r then do
        gmwSimFlushCorrupt Cset aS₁
        if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) then do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr (.deliver r))
          pure ()
        else pure ()
      else pure ()
    ∃ sfe',
      (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
        (liftNet prog) iSt.2 = pure ((), sfe') ∧
      GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverOpen w r)).2)
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂, sfe') := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  let aR₂ := (rSt.2.onBackdoor (.deliverOpen w r)).2
  set aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverOpen w r)
  have hsync_rt (sfe' : SFEState n (BitString wIn))
      (hhon : ∀ h ∉ Cset, sfe'.inputs h = iSt.2.inputs h) :=
    gmwSimSyncHonest_ofAuthState_onBackdoor Cset iSt.2.status.submitted sfe'.status.submitted
      iSt.1 (.deliverOpen w r) (fun h hh => by simp only [SFEState.status, hhon h hh])
  have hflip_eq : (aR₂.opened w r && !rSt.2.opened w r) = (aS₂.opened w r && !aS₁.opened w r) := by
    rw [congrFun (congrFun hsync'.opened_eq w) r, congrFun (congrFun hI.sync.opened_eq w) r]
  by_cases hflip : (aS₂.opened w r && !aS₁.opened w r) = true
  · obtain ⟨hcondR, haR₂_eq⟩ := rSt.2.onBackdoor_deliverOpen_of_flip w r (hflip_eq.trans hflip)
    have hsub_hon : ∀ i ∉ Cset, rSt.1 i = true := fun i hi => Bool.eq_true_of_not_eq_false
      fun hst => absurd ((hI.honest_unsub i hi hst).2.2 w r) (by simp [hcondR.2.2.2 i])
    have hopen_mem := of_decide_eq_true
      (((hI.honest_sub h₀ hh₀ (hsub_hon h₀ hh₀)).2.1 w r).symm.trans (hcondR.2.2.2 h₀))
    have hallIn := hI.wire_deps.allInputs_of_openWire hopen_mem hcondR.2.2.1
    set sfe₁ := gmwFlushedState Cset aS₁ iSt.2
    have hsfe₁_all : sfe₁.allSubmitted = true := gmwFlushedState_allSubmitted Cset aS₁ iSt.2
      fun h hh => (hI.submitted_eq h hh).symm.trans (hsub_hon h hh)
    have hsfe₁_cor : ∀ c ∈ Cset, ∀ xc, sfe₁.inputs c = some xc →
        ∀ k, rSt.2.inputVal (gmwInputWire n wIn c k) c = some (xc k) := by
      intro c hc xc hxc k
      rw [gmwFlushedState_inputs_corrupt Cset aS₁ iSt.2 hc] at hxc
      cases hs : iSt.2.inputs c with
      | some v => exact hI.corrupt_inputs c hc xc (by simpa [hs] using hxc) k
      | none =>
        simp only [hs, Option.none_or, Option.some.injEq] at hxc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallIn c k).1
        simp [← hxc, hb, ← hI.sync.inputVal_corrupt _ c hc, aS₁]
    let delCond : Prop := r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) = true
    let sfe' : SFEState n (BitString wIn) :=
      if delCond then { sfe₁ with delivered := Function.update sfe₁.delivered r true } else sfe₁
    have hfields : sfe'.inputs = sfe₁.inputs ∧ sfe'.aborted = iSt.2.aborted := by
      by_cases h : delCond <;> simp [sfe', sfe₁, gmwFlushedState, h]
    have hhon' : ∀ h ∉ Cset, sfe'.inputs h = iSt.2.inputs h :=
      fun h hh => (congrFun hfields.1 h).trans (gmwFlushedState_inputs_honest Cset aS₁ iSt.2 hh)
    refine ⟨sfe', ?_, ?_⟩
    · rw [ite_eq_left hflip]
      dsimp only [liftNet]
      uc_norm [runFrom_gmwSimFlushCorrupt C κ Cset aS₁ iSt.2]
      by_cases hdel : delCond
      · have hab : (!sfe₁.aborted) = true := hI.aborted_eq ▸ hcondR.2.1
        dsimp only [sfe₁] at hsfe₁_all hab
        rw [ite_eq_left (hdel : r ∈ Cset ∨ _)]
        simp only [sfe', hdel, ↓reduceIte, queryNet]
        uc_norm
        erw [corruptRouter_fsfe_handle_inr_run]
        simp only [SFEState.backdoor, Bool.and_eq_true_iff.mpr ⟨hsfe₁_all, hab⟩, ↓reduceIte]
        uc_norm
      · rw [ite_eq_right (hdel : ¬ (r ∈ Cset ∨ _))]
        simp only [sfe', hdel, ↓reduceIte]
        uc_norm
    · rw [haR₂_eq]
      refine ⟨haR₂_eq ▸ hI.inBoundsR.onBackdoor (.deliverOpen w r),
        fun h hh => (hI.submitted_eq h hh).trans (congrArg Option.isSome (hhon' h hh)).symm,
        hI.honest_unsub,
        fun h hh ht => ⟨(hI.honest_sub h hh ht).1, (hI.honest_sub h hh ht).2.1,
          fun xh hxh => (hI.honest_sub h hh ht).2.2 xh (hhon' h hh ▸ hxh)⟩,
        fun c hc xc hxc => hsfe₁_cor c hc xc (hfields.1 ▸ hxc),
        (hsync_rt sfe' hhon').symm ▸ haR₂_eq ▸ hsync', ⟨hI.wire_deps.spec⟩, hI.wires_val, ?_, ?_,
        ?_, fun _ _ => (by simpa [SFEState.allSubmitted, hfields.1] using hsfe₁_all),
        hI.aborted_eq.trans hfields.2.symm, hI.inputVal_of_cmd_none⟩
      · intro w' r' hop
        dsimp only at hop
        split_ifs at hop with hwr
        · exact ⟨hwr.1 ▸ hwr.2 ▸ hopen_mem, hwr.1 ▸ hcondR.2.2.1⟩
        · exact hI.opened_spec w' r' hop
      · intro h hh
        by_cases hhr : h = r
        · subst hhr
          have hop_eq : ∀ u, (if u = w ∧ True then true else rSt.2.opened u h) = aR₂.opened u h :=
            fun u => by simp [aR₂, haR₂_eq]
          have hdel_iff :
              delCond ↔ ∀ u ∈ gmwPartyOpenWires n wIn wOut C h, aR₂.opened u h = true := by
            simp only [delCond, hh, false_or, List.all_eq_true]
            exact ⟨fun hs u hu => (congrFun (congrFun hsync'.opened_eq u) h).trans (hs u hu),
              fun hr u hu => (congrFun (congrFun hsync'.opened_eq u) h).symm.trans (hr u hu)⟩
          by_cases hdel : delCond
          · simp only [sfe', hdel, ↓reduceIte, Function.update_self]
            exact (decide_eq_true fun u hu => (hop_eq u).symm ▸ hdel_iff.mp hdel u hu).symm
          · simp only [sfe', sfe₁, gmwFlushedState, hdel, ↓reduceIte, hI.delivered_honest h hh]
            rw [decide_eq_false (fun hall =>
                hdel (hdel_iff.mpr fun u hu => by simp [aR₂, haR₂_eq, hall u hu])),
              decide_eq_false (fun hall =>
                hdel (hdel_iff.mpr fun u hu => hop_eq u ▸ hall u hu))]
        · dsimp only [sfe', sfe₁, gmwFlushedState]
          split_ifs <;> simp [hhr, hI.delivered_honest h hh]
      · intro c hc ⟨w', hw'⟩
        by_cases hcr : c = r
        · subst hcr
          simp [sfe', delCond, hc]
        · simp only [hcr, and_false, ↓reduceIte] at hw'
          dsimp only [sfe', sfe₁, gmwFlushedState]
          split_ifs <;> simpa [Function.update_of_ne hcr] using hI.delivered_corrupt c hc ⟨w', hw'⟩
  · have hsame := rSt.2.onBackdoor_deliverOpen_eq_self w r (hflip_eq.symm ▸ hflip)
    refine ⟨iSt.2, by rw [ite_eq_right hflip]; rfl, ?_⟩
    rw [hsame]
    exact { hI with sync := (hsync_rt iSt.2 (fun _ _ => rfl)).symm ▸ hsame ▸ hsync' }

private theorem gmwStep_backdoor_abort {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    GMWInv C Cset (rSt.1, { rSt.2 with aborted := true })
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) { aS₁ with aborted := true },
        { iSt.2 with aborted := true }) := by
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor .abort
  have hsync_rt := gmwSimSyncHonest_ofAuthState_onBackdoor Cset iSt.2.status.submitted
    { iSt.2 with aborted := true }.status.submitted iSt.1 .abort (fun _ _ => rfl)
  exact ⟨hI.inBoundsR.onBackdoor .abort, hI.submitted_eq, hI.honest_unsub, hI.honest_sub,
    hI.corrupt_inputs, hsync_rt.symm ▸ hsync', ⟨hI.wire_deps.spec⟩, hI.wires_val,
    hI.opened_spec, hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub, rfl,
    hI.inputVal_of_cmd_none⟩

private theorem gmwStep_backdoor_query {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (bq : AuthGMWBackQ n)
    (hbq : (∃ w op, bq = .queryWire w op) ∨ (∃ w r, bq = .queryOpen w r)) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (rSt.2.onBackdoor bq).1 = (aS₁.onBackdoor bq).1 ∧
    (rSt.2.onBackdoor bq).2 = rSt.2 ∧ (aS₁.onBackdoor bq).2 = aS₁ ∧
    GMWInv C Cset rSt (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  have hst : ∀ s : AuthGMWState n, (s.onBackdoor bq).2 = s := fun s => by
    rcases hbq with ⟨w, op, rfl⟩ | ⟨w, r, rfl⟩ <;> dsimp only [AuthGMWState.onBackdoor] <;>
      split_ifs <;> rfl
  have hsync_rt := gmwSimSyncHonest_ofAuthState_onBackdoor Cset iSt.2.status.submitted
    iSt.2.status.submitted iSt.1 bq (fun _ _ => rfl)
  rw [hst aS₁] at hsync_rt
  exact ⟨(hI.sync.onBackdoor bq).1, hst rSt.2, hst aS₁,
    { hI with sync := hsync_rt.symm ▸ hI.sync }⟩

/-! ### Exact simulation theorem and call-bounded UC realization -/

private theorem exec_maliciousGMWAuth_of_step {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool)
    (R : (gmwRealMachine n wIn wOut C κ Cset).State →
      (gmwIdealMachine n wIn wOut C κ Cset).State → Prop)
    (hinit : R (gmwRealState C κ Cset (fun _ => false) { cap := gmwCapVal n wIn wOut C }) ({}, {}))
    (hstep : ∀ q rSt iSt, R rSt iSt →
      ∃ rep rSt' iSt',
        ((gmwRealMachine n wIn wOut C κ Cset).handle q).run rSt = pure (rep, rSt') ∧
        ((gmwIdealMachine n wIn wOut C κ Cset).handle q).run iSt = pure (rep, iSt') ∧
        R rSt' iSt') :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Cset Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Cset Z κ z := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  uc_norm [gmwRealMachine_init C κ Cset, gmwIdealMachine_init C κ Cset]
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine Machine.runFrom_intertwine (gmwRealMachine n wIn wOut C κ Cset)
    (gmwIdealMachine n wIn wOut C κ Cset) (fun _ => True) R (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (gmwRealState C κ Cset (fun _ => false) { cap := gmwCapVal n wIn wOut C }) ({}, {})
    hinit (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
  intro q rSt iSt k l _ hR hcont
  obtain ⟨rep, rSt', iSt', h1, h2, hR'⟩ := hstep q rSt iSt hR
  rw [h1, h2, pure_bind, pure_bind]
  exact hcont rep rSt' iSt' hR'

private theorem gmwIdealMachine_handle_inr_pure {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : GMWAuthRealQ n wIn) (b b' : BoundedAuthState n (gmwCapVal n wIn wOut C))
    (sfe : SFEState n (BitString wIn)) (rep : GMWAuthRealR n wOut)
    (heq : ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b = pure (rep, b')) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
      pure (rep, (b', sfe)) := by
  erw [gmwIdealMachine_handle_inr, heq]
  dsimp only [liftNet]
  uc_norm

private theorem exec_maliciousGMWAuth_eq_univ {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Finset.univ Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Finset.univ Z κ z := by
  refine exec_maliciousGMWAuth_of_step C Finset.univ Z κ z
    (fun rSt iSt => ∃ st a, rSt = gmwRealState C κ Finset.univ st a ∧ a = iSt.1.toAuthState)
    ⟨fun _ => false, { cap := gmwCapVal n wIn wOut C }, rfl,
      by simp [BoundedAuthState.toAuthState]⟩ ?_
  rintro q _ ⟨b, sfe⟩ ⟨st, a, rfl, hEq'⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩⟩
  · exact ⟨none, _, _, gmwRealMachine_handle_inl_mem C κ Finset.univ (Finset.mem_univ i) x st a,
      gmwIdealMachine_handle_inl_mem C κ Finset.univ (Finset.mem_univ i) x b sfe,
      ⟨st, a, rfl, hEq'⟩⟩
  · obtain ⟨st', _, hR⟩ := gmwRealMachine_handle_inr_inl C κ Finset.univ i x st a
    exact ⟨.inl none, _, _, hR,
      gmwIdealMachine_handle_inr_pure C κ Finset.univ _ b b sfe _
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st', a, rfl, hEq'⟩⟩
  · exact ⟨.inr (.inl ()), _, _, gmwRealMachine_handle_inr_inr_inl C κ Finset.univ st a,
      gmwIdealMachine_handle_inr_pure C κ Finset.univ _ b b sfe _
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, a, rfl, hEq'⟩⟩
  · exact ⟨.inr (.inr (.inl (a.onInput i x).1)), _, _,
      by simpa using gmwRealMachine_handle_inr_inr_inr_inl C κ Finset.univ i x st a,
      hEq' ▸ gmwIdealMachine_handle_inr_pure C κ Finset.univ _ b
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (b.toAuthState.onInput i x).2) sfe
        (.inr (.inr (.inl (b.toAuthState.onInput i x).1)))
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, _, rfl, by
        rw [hEq']
        exact (BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onInput i x)).symm⟩⟩
  · exact ⟨.inr (.inr (.inr (a.onBackdoor bq).1)), _, _,
      gmwRealMachine_handle_inr_inr_inr_inr C κ Finset.univ bq st a,
      hEq' ▸ gmwIdealMachine_handle_inr_pure C κ Finset.univ _ b
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (b.toAuthState.onBackdoor bq).2) sfe
        (.inr (.inr (.inr (b.toAuthState.onBackdoor bq).1)))
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, _, rfl, by
        rw [hEq']
        exact (BoundedAuthState.toAuthState_ofAuthState
          (b.toAuthState_inBounds.onBackdoor bq)).symm⟩⟩

private theorem gmwIdealMachine_handle_inr_poll {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : GMWAuthRealQ n wIn)
    (k : SFEStatus n → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)))
    (b b' : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe sfe' : SFEState n (BitString wIn))
    (rep : GMWAuthRealR n wOut)
    (hdef : ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b = (gmwPollSFEStatus >>= k))
    (hk : (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (k sfe.status)) sfe = pure ((rep, b'), sfe')) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
      pure (rep, (b', sfe')) := by
  erw [gmwIdealMachine_handle_inr, hdef]
  dsimp only [liftNet] at hk ⊢
  uc_norm [runFrom_gmwPollSFEStatus C κ Cset sfe]
  erw [hk, map_pure]
  rfl

private theorem runFrom_liftNet_bind_const {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {α : Type} (p : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit)
    {sfe sfe' : SFEState n (BitString wIn)} (res : α)
    (hp : (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
        (liftNet p) sfe = pure ((), sfe')) :
    (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
        (liftNet (p >>= fun _ => pure res)) sfe = pure (res, sfe') := by
  dsimp only [liftNet] at hp ⊢
  uc_norm [hp]

private theorem gmwSim_handle_corrupt_nonUniv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) {Cset : Finset (Fin n)}
    (hne : Cset ≠ Finset.univ) {i : Fin n} (hi : i ∈ Cset) (x : AuthGMWInput n)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle (.inr (.inr (.inl (i, x))))).run b =
      gmwPollSFEStatus >>= fun st => match x with
        | .queryOpen w => do
          let rep ← gmwSimCorruptOpenReply C
            (gmwSimSyncHonest C Cset st.submitted b.toAuthState) i w
          pure (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
            (gmwSimSyncHonest C Cset st.submitted b.toAuthState))
        | _ => pure (.inr (.inr (.inl
            ((gmwSimSyncHonest C Cset st.submitted b.toAuthState).onInput i x).1)),
          BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
            ((gmwSimSyncHonest C Cset st.submitted b.toAuthState).onInput i x).2) := by
  cases x <;> simp only [maliciousGMWAuthSim, StateT.run, hne, hi, ↓reduceIte]

private theorem gmwSim_handle_backdoor_nonUniv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) {Cset : Finset (Fin n)}
    (hne : Cset ≠ Finset.univ) (bq : AuthGMWBackQ n)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle (.inr (.inr (.inr bq)))).run b =
      gmwPollSFEStatus >>= fun st =>
        let aS₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        match bq with
        | .abort => do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr .abort)
          pure (.inr (.inr (.inr .ack)),
            BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) { aS₁ with aborted := true })
        | .deliverOpen w r =>
          let aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
          (if aS₂.opened w r && !aS₁.opened w r then do
            gmwSimFlushCorrupt Cset aS₁
            if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) then do
              let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                (.inr (.deliver r))
              pure ()
            else pure ()
          else pure ()) >>= fun _ =>
            pure (.inr (.inr (.inr .ack)),
              BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂)
        | _ => pure (.inr (.inr (.inr (aS₁.onBackdoor bq).1)),
          BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (aS₁.onBackdoor bq).2) := by
  cases bq <;> simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]

private theorem gmwStep_nonUniv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) {Cset : Finset (Fin n)}
    (hne : Cset ≠ Finset.univ)
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ GMWAuthRealQ n wIn)
    {st : Fin n → Bool} {a : AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset (st, a) iSt) :
    ∃ rep st' a' iSt',
      ((gmwRealMachine n wIn wOut C κ Cset).handle q).run (gmwRealState C κ Cset st a) =
        pure (rep, gmwRealState C κ Cset st' a') ∧
      ((gmwIdealMachine n wIn wOut C κ Cset).handle q).run iSt = pure (rep, iSt') ∧
      GMWInv C Cset (st', a') iSt' := by
  rcases iSt with ⟨b, sfe⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Fin n, h₀ ∉ Cset :=
    not_forall.mp fun hall => hne (Finset.eq_univ_iff_forall.mpr hall)
  let aS₁ := gmwSimSyncHonest C Cset sfe.status.submitted b.toAuthState
  let pack := BoundedAuthState.ofAuthState (n := n) (gmwCapVal n wIn wOut C)
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩⟩
  · by_cases hi : i ∈ Cset
    · exact ⟨none, st, a, (b, sfe), gmwRealMachine_handle_inl_mem C κ Cset hi x st a,
        gmwIdealMachine_handle_inl_mem C κ Cset hi x b sfe, hI⟩
    · cases x with
      | input v =>
        obtain ⟨a', hR, haT, haF⟩ := gmwRealMachine_handle_inl_notMem_input C κ Cset hi v st a
          hI.inBoundsR.cap_eq (fun hf => (hI.honest_unsub i hi hf).1)
          (fun hf => (hI.honest_unsub i hi hf).2.1) (fun hf => (hI.honest_unsub i hi hf).2.2)
        refine ⟨none, if st i then st else Function.update st i true, a',
          (b, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i (.input v) sfe).2),
          hR, ?_, gmwStep_honest_input hI hi v haT haF⟩
        erw [gmwIdealMachine_handle_inl_notMem C κ Cset hi (.input v) b sfe]
        dsimp only [SFEState.input]
        split_ifs <;> rfl
      | query =>
        refine ⟨sfe.partyOutput (MPC.circuitFunctionality n wIn wOut C) i, st, a, (b, sfe), ?_,
          gmwIdealMachine_handle_inl_notMem C κ Cset hi .query b sfe, hI⟩
        rw [gmwRealMachine_handle_inl_notMem_query C κ Cset hi st a hI.inBoundsR.cap_eq
          (fun w _ hop => (hI.opened_spec w i hop).2), gmwStep_honest_query hI hi]
  · obtain ⟨st', hst', hR⟩ := gmwRealMachine_handle_inr_inl C κ Cset i x st a
    exact ⟨.inl none, st', a, (b, sfe), hR, gmwIdealMachine_handle_inr_pure C κ Cset _ b b sfe _
      (by simp [maliciousGMWAuthSim, StateT.run, hne]), hI.of_honest_st_eq hst'⟩
  · exact ⟨.inr (.inl ()), st, a, (b, sfe), gmwRealMachine_handle_inr_inr_inl C κ Cset st a,
      gmwIdealMachine_handle_inr_pure C κ Cset _ b b sfe _
        (by simp [maliciousGMWAuthSim, StateT.run, hne]), hI⟩
  · by_cases hi : i ∈ Cset
    · have hR := ite_eq_left hi ▸ gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a
      cases hx : x with
      | queryOpen w =>
        obtain ⟨hrun, hinv'⟩ := gmwStep_corrupt_queryOpen hI κ hi w
        refine ⟨.inr (.inr (.inl (a.onInput i (.queryOpen w)).1)), st, a, (pack aS₁, sfe),
          by rw [← hx, hR, hx, a.onInput_queryOpen_snd],
          gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe sfe _
            (gmwSim_handle_corrupt_nonUniv C κ hne hi (.queryOpen w) b) ?_, hinv'⟩
        dsimp only [liftNet] at hrun ⊢
        uc_norm [hrun]
      | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
        obtain ⟨hrep, hinv'⟩ := gmwStep_corrupt_input hI hi x (fun _ h => by cases hx.symm.trans h)
        refine ⟨.inr (.inr (.inl (a.onInput i x).1)), st, (a.onInput i x).2,
          (pack (aS₁.onInput i x).2, sfe), by rw [← hx]; exact hR,
          gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe sfe _
            (by rw [← hx]; exact gmwSim_handle_corrupt_nonUniv C κ hne hi x b) ?_, hinv'⟩
        rw [hx]
        dsimp only [liftNet, aS₁, pack]
        rw [← hx, ← hrep]
        uc_norm
    · exact ⟨.inr (.inr (.inl none)), st, a, (b, sfe),
        by simpa [hi] using gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a,
        gmwIdealMachine_handle_inr_pure C κ Cset _ b b sfe _
          (by simp [maliciousGMWAuthSim, StateT.run, hne, hi]), hI⟩
  · have hR := gmwRealMachine_handle_inr_inr_inr_inr C κ Cset bq st a
    cases hbq : bq with
    | queryWire _ _ | queryOpen _ _ =>
      obtain ⟨hrep, hR2, hS2, hinv'⟩ := gmwStep_backdoor_query hI bq (by simp [hbq])
      refine ⟨.inr (.inr (.inr (a.onBackdoor bq).1)), st, a, (pack aS₁, sfe),
        by rw [← hbq, hR, hR2],
        gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe sfe _
          (by rw [← hbq]; exact gmwSim_handle_backdoor_nonUniv C κ hne bq b) ?_, hinv'⟩
      rw [hbq]
      dsimp only [liftNet, aS₁, pack]
      rw [← hbq, ← hrep, hS2]
      uc_norm
    | deliverWire w op =>
      refine ⟨.inr (.inr (.inr (a.onBackdoor (.deliverWire w op)).1)), st,
        (a.onBackdoor (.deliverWire w op)).2, (pack (aS₁.onBackdoor (.deliverWire w op)).2, sfe),
        by rw [← hbq]; exact hR, gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe sfe _
          (gmwSim_handle_backdoor_nonUniv C κ hne (.deliverWire w op) b) ?_,
        gmwStep_backdoor_deliverWire hh₀ hI w op⟩
      dsimp only [liftNet, aS₁, pack]
      rw [← (hI.sync.onBackdoor (.deliverWire w op)).1]
      uc_norm
    | deliverOpen w r =>
      obtain ⟨sfe', hrun, hinv'⟩ := gmwStep_backdoor_deliverOpen hh₀ hI κ w r
      refine ⟨.inr (.inr (.inr .ack)), st, (a.onBackdoor (.deliverOpen w r)).2,
        (pack (aS₁.onBackdoor (.deliverOpen w r)).2, sfe'),
        by rw [← hbq, hR, hbq, a.onBackdoor_deliverOpen_fst],
        gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe sfe' _
          (gmwSim_handle_backdoor_nonUniv C κ hne (.deliverOpen w r) b) ?_, hinv'⟩
      exact runFrom_liftNet_bind_const C κ Cset _ _ hrun
    | abort =>
      refine ⟨.inr (.inr (.inr .ack)), st, { a with aborted := true },
        (pack { aS₁ with aborted := true }, { sfe with aborted := true }),
        by rw [hbq] at hR; exact hR, gmwIdealMachine_handle_inr_poll C κ Cset _ _ b _ sfe _ _
          (gmwSim_handle_backdoor_nonUniv C κ hne .abort b) ?_,
        gmwStep_backdoor_abort hI⟩
      dsimp only [liftNet, queryNet, aS₁, pack]
      uc_norm [corruptRouter_fsfe_handle_inr_run]

/-- **Exact zero-error execution equality:** for every static coalition `Cset`, environment `Z`,
security parameter `κ`, and auxiliary input `z`, executing `maliciousGMWAuthProtocol` with the
dummy adversary equals executing `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`maliciousGMWAuthSim`. -/
theorem exec_maliciousGMWAuth_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Cset Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Cset Z κ z := by
  by_cases hU : Cset = Finset.univ
  · subst hU
    exact exec_maliciousGMWAuth_eq_univ C Z κ z
  · refine exec_maliciousGMWAuth_of_step C Cset Z κ z
      (fun rSt iSt => ∃ st a, rSt = gmwRealState C κ Cset st a ∧ GMWInv C Cset (st, a) iSt)
      ⟨fun _ => false, { cap := gmwCapVal n wIn wOut C }, rfl, gmwInv_init C Cset⟩ ?_
    rintro q _ iSt ⟨st, a, rfl, hI'⟩
    obtain ⟨rep, st', a', iSt', hR, hId, hI''⟩ := gmwStep_nonUniv C κ hU q hI'
    exact ⟨rep, gmwRealState C κ Cset st' a', iSt', hR, hId, ⟨st', a', rfl, hI''⟩⟩

/-- **Exact zero-error call-bounded UC realization:** for every `n`, `wIn`, `wOut`, and Boolean
circuit `C : Circuit Boolean.signature (n * wIn) (n * wOut)`, `maliciousGMWAuthProtocol` realizes
`fsfe (MPC.circuitFunctionality n wIn wOut C)` against static malicious corruptions with zero
distinguishing error. -/
theorem realizes_maliciousGMW_in_authGMW (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) := by
  rw [Realizes, emulates_iff_emulatesDummy]
  refine ⟨maliciousGMWAuthSim n wIn wOut C, Polynomial.C (n + 2),
    maliciousGMWAuthSim_polyBounded n wIn wOut C, fun _ =>
      ⟨fun _ => 0, negligible_zero, fun Cset Z _ κ z => ?_⟩⟩
  rw [advantage, exec_maliciousGMWAuth_eq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC

end
