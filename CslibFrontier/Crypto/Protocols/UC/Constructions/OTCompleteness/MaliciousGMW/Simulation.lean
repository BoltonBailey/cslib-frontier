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
open scoped NNReal MaliciousGMW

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
  cases op <;> simp [h.inputVal_isSome, h.wires_isSome]

private theorem AuthSyncEq.onInput_corrupt {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) {c : Fin n}
    (x : AuthGMWInput n) (hx : ∀ w, x ≠ .queryOpen w) :
    (aR.onInput c x).1 = (aS.onInput c x).1 ∧
      AuthSyncEq Cset (aR.onInput c x).2 (aS.onInput c x).2 := by
  rcases aR with ⟨cap, wiresR, inR, cmd, ov, op, ab⟩
  rcases aS with ⟨capS, wiresS, inS, cmdS, ovS, opS, abS⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hw, hin, hcor⟩
  dsimp only at hw hin hcor
  have h0 : AuthSyncEq Cset ⟨cap, wiresR, inR, cmd, ov, op, ab⟩
      ⟨cap, wiresS, inS, cmd, ov, op, ab⟩ := ⟨rfl, rfl, rfl, rfl, rfl, hw, hin, hcor⟩
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with _ hco
    · subst hco
      exact ⟨rfl, { h0 with
        wireCmd_eq := rfl
        inputVal_isSome := fun w' j => by by_cases hww : w' = w ∧ j = c <;> simp [hww, hin]
        inputVal_corrupt := fun w' c' hc' => by
          by_cases hww : w' = w ∧ c' = c <;> simp [hww, hcor w' c' hc'] }⟩
    · exact ⟨rfl, { h0 with wireCmd_eq := rfl }⟩
    · exact ⟨rfl, h0⟩
  | gate _ _ | openTo _ _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact ⟨rfl, { h0 with wireCmd_eq := rfl, openVote_eq := rfl }⟩
  | queryWire _ =>
    dsimp only [AuthGMWState.onInput]
    rw [← hw]
    split_ifs <;> exact ⟨rfl, h0⟩
  | queryOpen w => exact absurd rfl (hx w)

private theorem AuthSyncEq.onBackdoor {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) (bq : AuthGMWBackQ n) :
    (aR.onBackdoor bq).1 = (aS.onBackdoor bq).1 ∧
      AuthSyncEq Cset (aR.onBackdoor bq).2 (aS.onBackdoor bq).2 := by
  have hev_all := h.evalWireOp_isSome
  rcases aR with ⟨cap, wiresR, inR, cmd, ov, op, ab⟩
  rcases aS with ⟨capS, wiresS, inS, cmdS, ovS, opS, abS⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hw, hin, hcor⟩
  dsimp only at hw hin hcor
  have h0 : AuthSyncEq Cset ⟨cap, wiresR, inR, cmd, ov, op, ab⟩
      ⟨cap, wiresS, inS, cmd, ov, op, ab⟩ := ⟨rfl, rfl, rfl, rfl, rfl, hw, hin, hcor⟩
  cases bq with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨by simp [hw], h0⟩
  | deliverWire w op' =>
    dsimp only [AuthGMWState.onBackdoor]
    have hnone : (wiresR w).isNone = (wiresS w).isNone := by
      have := hw w
      cases hR : wiresR w <;> cases hS : wiresS w <;> simp_all
    rw [← hnone]
    split_ifs
    · have hev := hev_all w op'
      cases hR : AuthGMWState.evalWireOp ⟨cap, wiresR, inR, cmd, ov, op, ab⟩ w op' <;>
        cases hS : AuthGMWState.evalWireOp ⟨cap, wiresS, inS, cmd, ov, op, ab⟩ w op' <;>
        simp only [hR, hS, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          Bool.true_eq_false] at hev
      · exact ⟨rfl, h0⟩
      · exact ⟨rfl, { h0 with
          wires_isSome := fun w' => by by_cases hww : w' = w <;> simp [hww, hw] }⟩
    · exact ⟨rfl, h0⟩
  | deliverOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    rw [← hw]
    split_ifs <;> exact ⟨rfl, { h0 with opened_eq := rfl }⟩
  | abort => exact ⟨rfl, { h0 with aborted_eq := rfl }⟩

section Internal

private abbrev GMWRealSt (n : ℕ) := (Fin n → Bool) × AuthGMWState n

private abbrev GMWIdealSt {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :=
  BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)

private abbrev gmwSync {n wIn wOut : ℕ} (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (iSt : GMWIdealSt C) : AuthGMWState n :=
  gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState

private abbrev gmwPack {n wIn wOut : ℕ} (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    AuthGMWState n → BoundedAuthState n (gmwCapVal n wIn wOut C) :=
  BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)

private abbrev gmwSfeProto {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)

private structure GMWInv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (rSt : GMWRealSt n) (iSt : GMWIdealSt C) : Prop where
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
  sync : AuthSyncEq Cset rSt.2 (gmwSync C Cset iSt)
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

variable {n wIn wOut : ℕ} {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
  {Cset : Finset (Fin n)}

private theorem GMWInv.eval_wire_of_allSub {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) (hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true)
    {w : ℕ} {b : Bool} (hw : rSt.2.wires w = some b) :
    b = gmwExpectedVal n wIn wOut C (fun i => (iSt.2.inputs i).get (hall i)) w := by
  refine hI.wires_val _ (fun i k b' hval => ?_) w b hw
  obtain ⟨xi, hxi⟩ := Option.isSome_iff_exists.mp (hall i)
  rw [show (iSt.2.inputs i).get (hall i) = xi by simp [hxi]]
  by_cases hi : i ∈ Cset
  · exact Option.some.inj ((hI.corrupt_inputs i hi xi hxi k).symm.trans hval)
  · have hsub : rSt.1 i = true := (hI.submitted_eq i hi).trans (by simp [hxi])
    exact Option.some.inj (((hI.honest_sub i hi hsub).2.2 xi hxi k).symm.trans hval)

private theorem gmwSimSyncHonest_ofAuthState_eq {sub sub' : Fin n → Bool} {a a' : AuthGMWState n}
    (hin : a'.InBounds (gmwCapVal n wIn wOut C)) (hsub : ∀ h ∉ Cset, sub' h = sub h)
    (hcmd : ∀ h ∉ Cset, ∀ w, a'.wireCmd w h = (gmwSimSyncHonest C Cset sub a).wireCmd w h)
    (hinV : ∀ h ∉ Cset, ∀ w, a'.inputVal w h = (gmwSimSyncHonest C Cset sub a).inputVal w h)
    (hov : ∀ h ∉ Cset, ∀ w r, a'.openVote w r h = (gmwSimSyncHonest C Cset sub a).openVote w r h) :
    gmwSimSyncHonest C Cset sub' (gmwPack C a').toAuthState = a' := by
  rw [BoundedAuthState.toAuthState_ofAuthState hin]
  cases a' with | mk cap wires inputVal wireCmd openVote opened aborted =>
    simp only [gmwSimSyncHonest, AuthGMWState.mk.injEq, true_and, and_true] at hcmd hinV hov ⊢
    refine ⟨funext fun w => funext fun j => ?_, funext fun w => funext fun j => ?_,
      funext fun w => funext fun r => funext fun j => ?_⟩ <;>
      (by_cases hj : j ∉ Cset
       · by_cases hs : sub j = true <;>
           simp [hj, hsub j hj, hs, hinV j hj, hcmd j hj, hov j hj]
       · simp [hj])

private theorem gmwSync_pack_id (Cset : Finset (Fin n)) (iSt : GMWIdealSt C) :
    gmwSync C Cset (gmwPack C (gmwSync C Cset iSt), iSt.2) = gmwSync C Cset iSt :=
  gmwSimSyncHonest_ofAuthState_eq (gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

private theorem gmwSync_pack_onBackdoor (Cset : Finset (Fin n))
    (sfe sfe' : SFEState n (BitString wIn)) (b : BoundedAuthState n (gmwCapVal n wIn wOut C))
    (bq : AuthGMWBackQ n) (hsub : ∀ h ∉ Cset, sfe'.status.submitted h = sfe.status.submitted h) :
    gmwSync C Cset (gmwPack C ((gmwSync C Cset (b, sfe)).onBackdoor bq).2, sfe') =
      ((gmwSync C Cset (b, sfe)).onBackdoor bq).2 := by
  obtain ⟨_, hf_cmd, hf_in, hf_ov⟩ := AuthGMWState.onBackdoor_fields bq (gmwSync C Cset (b, sfe))
  exact gmwSimSyncHonest_ofAuthState_eq
    ((gmwSimSyncHonest_inBounds b.toAuthState_inBounds).onBackdoor bq) hsub
    (fun _ _ _ => congrFun (congrFun hf_cmd _) _)
    (fun _ _ _ => congrFun (congrFun hf_in _) _)
    (fun _ _ _ _ => congrFun (congrFun (congrFun hf_ov _) _) _)

private theorem gmwInv_init (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) :
    GMWInv C Cset (fun _ => false, { cap := gmwCapVal n wIn wOut C }) ({}, {}) := by
  have hsync : gmwSync C Cset ({}, {}) = { cap := gmwCapVal n wIn wOut C } := by
    simp [gmwSync, gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, (fun _ _ _ h => nomatch h),
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
    hsync.symm ▸ ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ h => nomatch h⟩, (fun _ _ _ _ h => nomatch h), (fun _ _ h => nomatch h),
    fun h _ => (decide_eq_false fun hall =>
      Bool.false_ne_true (hall _ (mem_gmwPartyOpenWires_iff.mpr (.inl rfl)))).symm,
    (fun _ _ ⟨_, h⟩ => nomatch h), (fun _ h => nomatch h), rfl, fun _ _ _ => rfl⟩

private theorem GMWInv.of_honest_st_eq {st st' : Fin n → Bool} {a : AuthGMWState n}
    {iSt : GMWIdealSt C} (hI : GMWInv C Cset (st, a) iSt) (heq : ∀ h ∉ Cset, st' h = st h) :
    GMWInv C Cset (st', a) iSt :=
  { hI with
    submitted_eq := fun h hh => (heq h hh).trans (hI.submitted_eq h hh)
    honest_unsub := fun h hh hf => hI.honest_unsub h hh ((heq h hh).symm.trans hf)
    honest_sub := fun h hh ht => hI.honest_sub h hh ((heq h hh).symm.trans ht) }

/-! ### Per-transition preservation lemmas for `GMWInv` -/

@[local simp]
private def gmwHonestInVal (h : Fin n) (x : BitString wIn) (prev : ℕ → Fin n → Option Bool)
    (w : ℕ) (j : Fin n) : Option Bool :=
  if j = h then
    if hw : w < n * wIn then
      if (finProdFinEquiv.symm ⟨w, hw⟩).1 = h then some (x (finProdFinEquiv.symm ⟨w, hw⟩).2)
      else none
    else none
  else prev w j

private theorem gmwStep_honest_input_sync {a a' : AuthGMWState n}
    {b : BoundedAuthState n (gmwCapVal n wIn wOut C)} {sfe : SFEState n (BitString wIn)}
    {h : Fin n} (hh : h ∉ Cset) (x : BitString wIn)
    (hsync : AuthSyncEq Cset a (gmwSync C Cset (b, sfe)))
    (hcap : a'.cap = a.cap) (hwires : a'.wires = a.wires)
    (hopen : a'.opened = a.opened) (hab : a'.aborted = a.aborted)
    (hcmd : ∀ w j, a'.wireCmd w j = if j = h then gmwSpecOp n wIn wOut C w else a.wireCmd w j)
    (hin : ∀ w j, a'.inputVal w j = gmwHonestInVal h x a.inputVal w j)
    (hov : ∀ w r j, a'.openVote w r j =
      if j = h then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else a.openVote w r j) :
    AuthSyncEq Cset a' (gmwSync C Cset
      (b, { sfe with inputs := Function.update sfe.inputs h (some x) })) := by
  set sfe' : SFEState n (BitString wIn) :=
    { sfe with inputs := Function.update sfe.inputs h (some x) }
  have hsub_ne : ∀ j ≠ h, sfe'.status.submitted j = sfe.status.submitted j := fun j hjh => by
    simp [sfe', SFEState.status, Function.update_of_ne hjh]
  refine ⟨hcap.trans hsync.cap_eq, ?_, ?_, hopen.trans hsync.opened_eq, hab.trans hsync.aborted_eq,
    fun w => hwires ▸ hsync.wires_isSome w, fun w j => ?_, fun w c hc => ?_⟩
  · funext w j
    by_cases hjh : j = h
    · simp [hcmd, hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
    · simp only [hcmd, ite_eq_right hjh, congrFun (congrFun hsync.wireCmd_eq w) j,
        gmwSimSyncHonest, hsub_ne j hjh]
  · funext w r j
    by_cases hjh : j = h
    · simp [hov, hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
    · simp only [hov, ite_eq_right hjh, congrFun (congrFun (congrFun hsync.openVote_eq w) r) j,
        gmwSimSyncHonest, hsub_ne j hjh]
  · by_cases hjh : j = h
    · subst hjh
      simp only [hin, gmwHonestInVal, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe',
        Function.update_self, Option.isSome_some, hh, not_false_eq_true, and_self]
      split_ifs <;> rfl
    · simpa [hin, hjh, gmwSimSyncHonest, SFEState.status, sfe', Function.update_of_ne hjh] using
        hsync.inputVal_isSome w j
  · have hch : c ≠ h := fun heq => hh (heq ▸ hc)
    simpa [hin, hch, gmwSimSyncHonest, SFEState.status, sfe', Function.update_of_ne hch] using
      hsync.inputVal_corrupt w c hc

private theorem gmwStep_honest_input_wires {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) (hstf : rSt.1 h = false)
    (x : BitString wIn) {a' : AuthGMWState n} (hwires : a'.wires = rSt.2.wires)
    (hcmd : ∀ w j, a'.wireCmd w j = if j = h then gmwSpecOp n wIn wOut C w else rSt.2.wireCmd w j)
    (hin : ∀ w j, a'.inputVal w j = gmwHonestInVal h x rSt.2.inputVal w j) :
    WireDeps n wIn wOut C a' ∧
    (∀ x' : Fin n → BitString wIn,
      (∀ i k b, a'.inputVal (gmwInputWire n wIn i k) i = some b → x' i k = b) →
      ∀ w b, a'.wires w = some b → b = gmwExpectedVal n wIn wOut C x' w) ∧
    (∀ w j, a'.wireCmd w j = none → a'.inputVal w j = none) := by
  obtain ⟨hfree, hin0, _⟩ := hI.honest_unsub h hh hstf
  refine ⟨⟨fun w hw => ?_⟩, fun x' hx' w b hw => ?_, fun w j hj => ?_⟩
  · obtain ⟨op, hop, hdeps, hin'⟩ := hI.wire_deps.spec w (hwires ▸ hw)
    refine ⟨op, hop, fun u hu => hwires ▸ hdeps u hu, fun owner heq => ?_⟩
    obtain ⟨h1, h2⟩ := hin' owner heq
    have hne : owner ≠ h := fun hoh => by simp [hoh, hfree w] at h2
    simp [hin, hcmd, hne, h1, h2]
  · refine hI.wires_val x' (fun i k b' hval => ?_) w b (hwires ▸ hw)
    have hne : i ≠ h := fun hih => by simp [hih, hin0] at hval
    exact hx' i k b' (by simp [hin, hne, hval])
  · rw [hcmd] at hj
    by_cases hjh : j = h
    · subst hjh
      simp only [↓reduceIte, hin, gmwHonestInVal] at hj ⊢
      split_ifs with hw
      · exact nomatch (hj ▸ gmwSpecOp_eq_some_iff.mpr
          (mem_gmwWireSpec_input_iff (C := C).mpr ⟨hw, rfl⟩))
      · rfl
      · rfl
    · simpa [hin, hjh] using hI.inputVal_of_cmd_none w j (by simpa [hjh] using hj)

private theorem gmwStep_honest_input {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) (x : BitString wIn)
    {a' : AuthGMWState n} (ha_true : rSt.1 h = true → a' = rSt.2)
    (ha_false : rSt.1 h = false →
      a'.cap = rSt.2.cap ∧ a'.wires = rSt.2.wires ∧ a'.opened = rSt.2.opened ∧
      a'.aborted = rSt.2.aborted ∧
      (rSt.2.InBounds (gmwCapVal n wIn wOut C) → a'.InBounds (gmwCapVal n wIn wOut C)) ∧
      (∀ w j, a'.wireCmd w j = if j = h then gmwSpecOp n wIn wOut C w else rSt.2.wireCmd w j) ∧
      (∀ w j, a'.inputVal w j = gmwHonestInVal h x rSt.2.inputVal w j) ∧
      (∀ w r j, a'.openVote w r j =
        if j = h then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else rSt.2.openVote w r j)) :
    GMWInv C Cset (if rSt.1 h then rSt.1 else Function.update rSt.1 h true, a')
      (iSt.1, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) h (.input x) iSt.2).2) := by
  have hsub := hI.submitted_eq h hh
  by_cases hst : rSt.1 h = true
  · have hnone : (iSt.2.inputs h).isNone = false := by
      cases hi : iSt.2.inputs h <;> simp [hi, hst] at hsub ⊢
    simpa [hst, ha_true hst, SFEState.input, hnone] using hI
  · have hstf : rSt.1 h = false := Bool.eq_false_iff.mpr hst
    have hnone : (iSt.2.inputs h).isNone = true := by
      cases hi : iSt.2.inputs h <;> simp [hi, hstf] at hsub ⊢
    obtain ⟨hcap, hwires, hopen, hab, hinB, hcmd, hin, hov⟩ := ha_false hstf
    obtain ⟨hwdeps, hwval, hnone'⟩ :=
      gmwStep_honest_input_wires hI hh hstf x hwires hcmd hin
    set sfe' : SFEState n (BitString wIn) :=
      { iSt.2 with inputs := Function.update iSt.2.inputs h (some x) }
    simp only [hstf, Bool.false_eq_true, ↓reduceIte, SFEState.input, hnone]
    change GMWInv C Cset (Function.update rSt.1 h true, a') (iSt.1, sfe')
    refine ⟨hinB hI.inBoundsR,
      fun j hj => by by_cases hjh : j = h <;> simp [sfe', hjh, hI.submitted_eq j hj],
      fun j hj hjf => ?_, fun j hj hjt => ?_, fun c hc xc hxc k => ?_,
      gmwStep_honest_input_sync hh x hI.sync hcap hwires hopen hab hcmd hin hov,
      hwdeps, hwval,
      fun w r hop => ⟨(hI.opened_spec w r (hopen ▸ hop)).1,
        hwires ▸ (hI.opened_spec w r (hopen ▸ hop)).2⟩,
      fun j hj => by simpa [sfe', hopen] using hI.delivered_honest j hj,
      fun c hc ⟨w, hw⟩ => hI.delivered_corrupt c hc ⟨w, hopen ▸ hw⟩,
      fun i hi => by
        have hall := hI.delivered_allSub i hi
        simp only [SFEState.allSubmitted, decide_eq_true_eq] at hall ⊢
        intro j
        by_cases hjh : j = h <;> simp [sfe', hjh, hall j],
      hab.trans hI.aborted_eq, hnone'⟩
    · have hjh : j ≠ h := fun heq => by simp [heq] at hjf
      obtain ⟨h1, h2, h3⟩ := hI.honest_unsub j hj (by simpa [hjh] using hjf)
      exact ⟨fun w => by simp [hcmd, hjh, h1], fun w => by simp [hin, hjh, h2],
        fun w r => by simp [hov, hjh, h3]⟩
    · by_cases hjh : j = h
      · subst hjh
        refine ⟨fun w => by simp [hcmd], fun w r => by simp [hov], fun xj hxj k => ?_⟩
        simp only [sfe', Function.update_self, Option.some.injEq] at hxj
        subst hxj
        simp only [hin, gmwHonestInVal, ↓reduceIte, gmwInputWire_eq, (finProdFinEquiv (j, k)).isLt,
          ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      · obtain ⟨h1, h2, h3⟩ := hI.honest_sub j hj (by simpa [hjh] using hjt)
        exact ⟨fun w => by simp [hcmd, hjh, h1], fun w r => by simp [hov, hjh, h2],
          fun xj hxj k => (hin _ j).trans (by
            simp only [gmwHonestInVal, ite_eq_right hjh]
            exact h3 xj (by simpa [sfe', Function.update_of_ne hjh] using hxj) k)⟩
    · have hch : c ≠ h := fun heq => hh (heq ▸ hc)
      exact (hin _ c).trans (by
        simp only [gmwHonestInVal, ite_eq_right hch]
        exact hI.corrupt_inputs c hc xc
          (by simpa [sfe', Function.update_of_ne hch] using hxc) k)

private theorem gmwStep_honest_query {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) :
    gmwDecodedOpenOut n wIn wOut C h rSt.2 =
      iSt.2.partyOutput (MPC.circuitFunctionality n wIn wOut C) h := by
  simp only [SFEState.partyOutput, hI.delivered_honest h hh]
  by_cases hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true
  · have hsub : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      have hd := hI.delivered_allSub h ((hI.delivered_honest h hh).trans (decide_eq_true hall))
      simpa [SFEState.allSubmitted] using hd
    rw [decide_eq_true hall, ite_eq_left rfl]
    simp only [SFEState.eval?, dite_eq_left hsub, Option.map_some]
    refine gmwDecodedOpenOut_eq_output hall fun j => ?_
    have hmem : gmwOutWire n wIn wOut C h j ∈ gmwPartyOpenWires n wIn wOut C h := by grind
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.opened_spec _ h (hall _ hmem)).2
    have hval := hI.eval_wire_of_allSub hsub hb
    rw [gmwExpectedVal_outWire] at hval
    exact hval ▸ hb
  · rw [gmwDecodedOpenOut_of_not_all hall, decide_eq_false hall, ite_eq_right Bool.false_ne_true,
      hI.aborted_eq]

private theorem gmwStep_corrupt_input {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {c : Fin n} (hc : c ∈ Cset) (x : AuthGMWInput n)
    (hx : ∀ w, x ≠ .queryOpen w) :
    (rSt.2.onInput c x).1 = ((gmwSync C Cset iSt).onInput c x).1 ∧
    GMWInv C Cset (rSt.1, (rSt.2.onInput c x).2)
      (gmwPack C ((gmwSync C Cset iSt).onInput c x).2, iSt.2) := by
  obtain ⟨hrep, hsync'⟩ := hI.sync.onInput_corrupt x hx
  obtain ⟨_, hw, ho, hab, hcmd_ne, hin_ne, hov_ne, hin_all, hcmd_m⟩ :=
    AuthGMWState.onInput_frame c x rSt.2
  obtain ⟨hin_m, hnone'⟩ := hin_all hI.inputVal_of_cmd_none
  obtain ⟨_, _, _, _, hcmdS, hinS, hovS, _, _⟩ :=
    AuthGMWState.onInput_frame c x (gmwSync C Cset iSt)
  have hne : ∀ h ∉ Cset, h ≠ c := fun _ hh heq => hh (heq ▸ hc)
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq (C := C) (Cset := Cset)
    (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onInput c x)
    (fun _ _ => rfl) (fun h hh w => hcmdS w h (hne h hh))
    (fun h hh w => hinS w h (hne h hh)) (fun h hh w r => hovS w r h (hne h hh))
  refine ⟨hrep, { hI with
    inBoundsR := hI.inBoundsR.onInput c x
    honest_unsub := fun h hh hf =>
      let ⟨h1, h2, h3⟩ := hI.honest_unsub h hh hf
      ⟨fun w => (hcmd_ne w h (hne h hh)).trans (h1 w),
       fun w => (hin_ne w h (hne h hh)).trans (h2 w),
       fun w r => (hov_ne w r h (hne h hh)).trans (h3 w r)⟩
    honest_sub := fun h hh ht =>
      let ⟨h1, h2, h3⟩ := hI.honest_sub h hh ht
      ⟨fun w => (hcmd_ne w h (hne h hh)).trans (h1 w),
       fun w r => (hov_ne w r h (hne h hh)).trans (h2 w r),
       fun xh hxh k => (hin_ne _ h (hne h hh)).trans (h3 xh hxh k)⟩
    corrupt_inputs := fun c' hc' xc hxc k => hin_m _ _ _ (hI.corrupt_inputs c' hc' xc hxc k)
    sync := by
      change AuthSyncEq Cset (rSt.2.onInput c x).2
        (gmwSimSyncHonest C Cset iSt.2.status.submitted
          (gmwPack C ((gmwSync C Cset iSt).onInput c x).2).toAuthState)
      exact hsync_rt.symm ▸ hsync'
    wire_deps := ⟨fun w hwd => by
      obtain ⟨op, hop, hdeps, hin⟩ := hI.wire_deps.spec w (hw ▸ hwd)
      refine ⟨op, hop, fun u hu => hw ▸ hdeps u hu, fun owner heq => ?_⟩
      obtain ⟨h1, h2⟩ := hin owner heq
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
      exact ⟨by simp [hin_m _ _ _ hb], hcmd_m _ _ _ h2⟩⟩
    wires_val := fun x' hx' w b hwb =>
      hI.wires_val x' (fun i k b' hb' => hx' i k b' (hin_m _ _ _ hb')) w b (hw ▸ hwb)
    opened_spec := fun w r hop =>
      ⟨(hI.opened_spec w r (ho ▸ hop)).1, hw ▸ (hI.opened_spec w r (ho ▸ hop)).2⟩
    delivered_honest := fun h hh => by simpa [ho] using hI.delivered_honest h hh
    delivered_corrupt := fun c' hc' ⟨w, hwc⟩ => hI.delivered_corrupt c' hc' ⟨w, ho ▸ hwc⟩
    aborted_eq := hab.trans hI.aborted_eq
    inputVal_of_cmd_none := hnone' }⟩

private theorem gmwStep_corrupt_queryOpen {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) (κ : ℕ) {c : Fin n} (hc : c ∈ Cset) (w : ℕ) :
    (gmwSfeProto C κ Cset).runFrom
      (liftNet (gmwSimCorruptOpenReply C (gmwSync C Cset iSt) c w)) iSt.2 =
      pure ((rSt.2.onInput c (.queryOpen w)).1, iSt.2) ∧
    GMWInv C Cset rSt (gmwPack C (gmwSync C Cset iSt), iSt.2) := by
  refine ⟨?_, { hI with sync := (gmwSync_pack_id Cset iSt).symm ▸ hI.sync }⟩
  dsimp only [gmwSimCorruptOpenReply, AuthGMWState.onInput]
  rw [← hI.sync.cap_eq, ← hI.sync.opened_eq, ← hI.sync.aborted_eq]
  split_ifs with h1 h2 h3
  · subst h2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.opened_spec _ c h1.2).2
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      simpa [SFEState.allSubmitted] using
        hI.delivered_allSub c (hI.delivered_corrupt c hc ⟨_, h1.2⟩)
    have hval : b = false :=
      (hI.eval_wire_of_allSub hall hb).trans (gmwExpectedVal_zeroBarrier _ _ _ _ _)
    subst hval
    uc_norm [liftNet, hb]
  · dsimp only [liftNet, queryNet]
    uc_norm [corruptRouter_fsfe_handle_inl_run _ _ hc, SFEState.input]
    have hdel : iSt.2.delivered c = true := hI.delivered_corrupt c hc ⟨w, h1.2⟩
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      simpa [SFEState.allSubmitted] using hI.delivered_allSub c hdel
    obtain ⟨hmem, hdef⟩ := hI.opened_spec w c h1.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    rcases mem_gmwPartyOpenWires_iff.mp hmem with rfl | ⟨j, rfl⟩
    · exact absurd rfl h2
    · have hval := hI.eval_wire_of_allSub hall hb
      rw [gmwExpectedVal_outWire] at hval
      have hsub : (⟨gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C,
            by grind [gmwCapVal_eq, gmwOutWire_bounds n wIn wOut C c j]⟩ : Fin (n * wOut)) =
          finProdFinEquiv (c, j) := Fin.ext (gmwOutWire_sub_outBase n wIn wOut C c j)
      uc_norm [SFEState.partyOutput, SFEState.eval?, hdel, dite_eq_left hall, hb, hval, hsub,
        Equiv.symm_apply_apply, Option.map_some, ↓reduceIte]
  · rcases mem_gmwPartyOpenWires_iff.mp (hI.opened_spec w c h1.2).1 with rfl | ⟨j, rfl⟩
    · exact absurd rfl h2
    · exact absurd (gmwOutWire_bounds n wIn wOut C c j) h3
  · uc_norm [liftNet]
  · uc_norm [liftNet]

private theorem gmwStep_backdoor_deliverWire {h₀ : Fin n} (hh₀ : h₀ ∉ Cset)
    {rSt : GMWRealSt n} {iSt : GMWIdealSt C} (hI : GMWInv C Cset rSt iSt)
    (w : ℕ) (op : AuthGMWWireOp n) :
    GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverWire w op)).2)
      (gmwPack C ((gmwSync C Cset iSt).onBackdoor (.deliverWire w op)).2, iSt.2) := by
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverWire w op)
  have hsync_f := (gmwSync_pack_onBackdoor Cset iSt.2 iSt.2 iSt.1 (.deliverWire w op)
    (fun _ _ => rfl)).symm ▸ hsync'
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
      have hsub₀ : rSt.1 h₀ = true := Bool.eq_true_of_not_eq_false fun hst =>
        nomatch (hI.honest_unsub h₀ hh₀ hst).1 w ▸ hcond.2.2.2.2 h₀
      have hspec : (w, op) ∈ gmwWireSpec n wIn wOut C :=
        gmwSpecOp_eq_some_iff.mp (((hI.honest_sub h₀ hh₀ hsub₀).1 w).symm.trans (hcond.2.2.2.2 h₀))
      refine { hI with
        inBoundsR := hinB'
        sync := hsync_f
        wire_deps := ⟨fun w' hw' => by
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
              refine ⟨?_, hcond.2.2.2.2 owner⟩
              simp only [AuthGMWState.evalWireOp] at hev
              simp [hev]
          · simp only [hww, ↓reduceIte] at hw'
            obtain ⟨op', hop', hdeps, hin⟩ := hI.wire_deps.spec w' hw'
            exact ⟨op', hop', fun u hu => by by_cases huw : u = w <;> simp [huw, hdeps u hu], hin⟩⟩
        wires_val := fun x hx w' b hwb => by
          by_cases hww : w' = w
          · subst hww
            simp only [↓reduceIte, Option.some.injEq] at hwb
            exact hwb ▸ evalWireOp_eq_gmwExpectedVal (a := rSt.2) hx (hI.wires_val x hx) hspec hev
          · exact hI.wires_val x hx w' b (by simpa [hww] using hwb)
        opened_spec := fun w' r hop =>
          ⟨(hI.opened_spec w' r hop).1,
            by by_cases hww : w' = w <;> simp [hww, (hI.opened_spec w' r hop).2]⟩ }
  · rw [ite_eq_right hcond] at hsync_f ⊢
    exact { hI with sync := hsync_f }

private abbrev gmwDeliverOpenSfe (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (aS₁ : AuthGMWState n) (sfe : SFEState n (BitString wIn))
    (w : ℕ) (r : Fin n) : SFEState n (BitString wIn) :=
  let aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
  let sfe₁ := gmwFlushedState Cset aS₁ sfe
  if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) then
    { sfe₁ with delivered := Function.update sfe₁.delivered r true }
  else sfe₁

private theorem gmwIdealMachine_handle_inr_poll (κ : ℕ) (nq : GMWAuthRealQ n wIn)
    (k : SFEStatus n → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)))
    (b b' : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe sfe' : SFEState n (BitString wIn))
    (rep : GMWAuthRealR n wOut)
    (hdef : ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b = (gmwPollSFEStatus >>= k))
    (hk : (gmwSfeProto C κ Cset).runFrom (liftNet (k sfe.status)) sfe = pure ((rep, b'), sfe')) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
      pure (rep, (b', sfe')) := by
  refine (gmwIdealMachine_handle_inr C κ Cset nq b sfe).trans ?_
  rw [hdef]
  dsimp only [liftNet] at hk ⊢
  uc_norm [runFrom_gmwPollSFEStatus]
  exact (congrArg (Functor.map _) hk).trans (map_pure _ _)

private theorem gmwStep_deliverOpen_run (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (κ : ℕ) (Cset : Finset (Fin n)) (aS₁ : AuthGMWState n) (sfe : SFEState n (BitString wIn))
    (w : ℕ) (r : Fin n)
    (hsfe₁_all : (gmwFlushedState Cset aS₁ sfe).allSubmitted = true)
    (hab : (!sfe.aborted) = true) :
    (gmwSfeProto C κ Cset).runFrom (liftNet (do
      gmwSimFlushCorrupt Cset aS₁
      if r ∈ Cset ∨
          (gmwPartyOpenWires n wIn wOut C r).all ((aS₁.onBackdoor (.deliverOpen w r)).2.opened · r)
      then do
        let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
          (.inr (.deliver r))
        pure ()
      else pure ())) sfe =
      pure ((), gmwDeliverOpenSfe C Cset aS₁ sfe w r) := by
  dsimp only [gmwDeliverOpenSfe, liftNet]
  uc_norm [runFrom_gmwSimFlushCorrupt]
  by_cases hdel : r ∈ Cset ∨
      (gmwPartyOpenWires n wIn wOut C r).all ((aS₁.onBackdoor (.deliverOpen w r)).2.opened · r) =
        true
  · rw [ite_eq_left hdel, ite_eq_left hdel]
    dsimp only [queryNet]
    uc_norm [corruptRouter_fsfe_handle_inr_run Cset (MPC.circuitFunctionality n wIn wOut C) κ
      (.deliver r)]
    simp only [SFEState.backdoor, gmwFlushedState] at hsfe₁_all ⊢
    simp only [Bool.and_eq_true_iff.mpr ⟨hsfe₁_all, hab⟩, ↓reduceIte]
    rfl
  · rw [ite_eq_right hdel, ite_eq_right hdel]
    uc_norm

private theorem gmwStep_deliverOpen_delivered {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {w : ℕ} {r : Fin n}
    (haR₂_eq : (rSt.2.onBackdoor (.deliverOpen w r)).2 =
      { rSt.2 with opened := fun w' r' => if w' = w ∧ r' = r then true else rSt.2.opened w' r' })
    (hopen_eq : (rSt.2.onBackdoor (.deliverOpen w r)).2.opened =
      ((gmwSync C Cset iSt).onBackdoor (.deliverOpen w r)).2.opened) :
    let sfe' := gmwDeliverOpenSfe C Cset (gmwSync C Cset iSt) iSt.2 w r
    (∀ h ∉ Cset, sfe'.delivered h = decide (∀ w' ∈ gmwPartyOpenWires n wIn wOut C h,
      (if w' = w ∧ h = r then true else rSt.2.opened w' h) = true)) ∧
    (∀ c ∈ Cset, (∃ w', (if w' = w ∧ c = r then true else rSt.2.opened w' c) = true) →
      sfe'.delivered c = true) := by
  dsimp only [gmwDeliverOpenSfe]
  refine ⟨fun h hh => ?_, fun c hc ⟨w', hw'⟩ => ?_⟩
  · by_cases hhr : h = r
    · subst hhr
      have hop_eq : ∀ u, (if u = w ∧ True then true else rSt.2.opened u h) =
          (rSt.2.onBackdoor (.deliverOpen w h)).2.opened u h := fun u => by simp [haR₂_eq]
      by_cases hdel : h ∈ Cset ∨
          (gmwPartyOpenWires n wIn wOut C h).all
            (((gmwSync C Cset iSt).onBackdoor (.deliverOpen w h)).2.opened · h) = true
      · have hall : ∀ u ∈ gmwPartyOpenWires n wIn wOut C h,
            (if u = w ∧ True then true else rSt.2.opened u h) = true := by
          simp only [hh, false_or, List.all_eq_true, ← hopen_eq] at hdel
          exact fun u hu => (hop_eq u).symm ▸ hdel u hu
        simp only [hdel, ↓reduceIte, Function.update_self, decide_eq_true hall]
      · simp only [gmwFlushedState, hdel, ↓reduceIte, hI.delivered_honest h hh]
        have hnot : ¬ ∀ u ∈ gmwPartyOpenWires n wIn wOut C h,
            (rSt.2.onBackdoor (.deliverOpen w h)).2.opened u h = true := by
          simpa only [hh, false_or, List.all_eq_true, ← hopen_eq] using hdel
        rw [decide_eq_false fun hall =>
              hnot fun u hu => by simp [haR₂_eq, hall u hu],
          decide_eq_false fun hall => hnot fun u hu => hop_eq u ▸ hall u hu]
    · dsimp only [gmwFlushedState]
      split_ifs <;> simp [hhr, hI.delivered_honest h hh]
  · by_cases hcr : c = r
    · subst hcr
      simp [hc]
    · simp only [hcr, and_false, ↓reduceIte] at hw'
      dsimp only [gmwFlushedState]
      split_ifs <;> simpa [Function.update_of_ne hcr] using hI.delivered_corrupt c hc ⟨w', hw'⟩

private theorem gmwStep_deliverOpen_inv {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) {w : ℕ} {r : Fin n}
    (hcondR : w < rSt.2.cap ∧ (!rSt.2.aborted) = true ∧ (rSt.2.wires w).isSome = true ∧
      ∀ i : Fin n, rSt.2.openVote w r i = true)
    (haR₂_eq : (rSt.2.onBackdoor (.deliverOpen w r)).2 =
      { rSt.2 with opened := fun w' r' => if w' = w ∧ r' = r then true else rSt.2.opened w' r' })
    (hopen_mem : w ∈ gmwPartyOpenWires n wIn wOut C r)
    (hallIn : ∀ (i : Fin n) (k : Fin wIn),
      (rSt.2.inputVal (gmwInputWire n wIn i k) i).isSome = true ∧
      rSt.2.wireCmd (gmwInputWire n wIn i k) i = some (.input i))
    (hsfe₁_all : (gmwFlushedState Cset (gmwSync C Cset iSt) iSt.2).allSubmitted = true) :
    GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverOpen w r)).2)
      (gmwPack C ((gmwSync C Cset iSt).onBackdoor (.deliverOpen w r)).2,
        gmwDeliverOpenSfe C Cset (gmwSync C Cset iSt) iSt.2 w r) := by
  set aS₁ := gmwSync C Cset iSt
  set sfe₁ := gmwFlushedState Cset aS₁ iSt.2
  set sfe' := gmwDeliverOpenSfe C Cset aS₁ iSt.2 w r
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverOpen w r)
  have hfields : sfe'.inputs = sfe₁.inputs ∧ sfe'.aborted = iSt.2.aborted := by
    dsimp only [sfe', gmwDeliverOpenSfe]
    split_ifs <;> simp [sfe₁, gmwFlushedState]
  have hhon' : ∀ h ∉ Cset, sfe'.inputs h = iSt.2.inputs h :=
    fun h hh => (congrFun hfields.1 h).trans (gmwFlushedState_inputs_honest Cset aS₁ iSt.2 hh)
  have hsync_rt := gmwSync_pack_onBackdoor Cset iSt.2 sfe' iSt.1 (.deliverOpen w r)
    (fun h hh => by simp only [SFEState.status, hhon' h hh])
  obtain ⟨hdelH, hdelC⟩ := gmwStep_deliverOpen_delivered hI haR₂_eq hsync'.opened_eq
  rw [haR₂_eq]
  refine { hI with
    inBoundsR := haR₂_eq ▸ hI.inBoundsR.onBackdoor (.deliverOpen w r)
    wire_deps := ⟨hI.wire_deps.spec⟩
    submitted_eq := fun h hh =>
      (hI.submitted_eq h hh).trans (congrArg Option.isSome (hhon' h hh)).symm
    honest_sub := fun h hh ht => ⟨(hI.honest_sub h hh ht).1, (hI.honest_sub h hh ht).2.1,
      fun xh hxh => (hI.honest_sub h hh ht).2.2 xh (hhon' h hh ▸ hxh)⟩
    corrupt_inputs := fun c hc xc hxc k => by
      have hxc' : sfe₁.inputs c = some xc := hfields.1 ▸ hxc
      rw [gmwFlushedState_inputs_corrupt Cset aS₁ iSt.2 hc] at hxc'
      cases hs : iSt.2.inputs c with
      | some v => exact hI.corrupt_inputs c hc xc (by simpa [hs] using hxc') k
      | none =>
        simp only [hs, Option.none_or, Option.some.injEq] at hxc'
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallIn c k).1
        simp [← hxc', hb, ← hI.sync.inputVal_corrupt _ c hc, aS₁]
    sync := hsync_rt.symm ▸ haR₂_eq ▸ hsync'
    opened_spec := fun w' r' hop => by
      dsimp only at hop
      split_ifs at hop with hwr
      · exact ⟨hwr.1 ▸ hwr.2 ▸ hopen_mem, hwr.1 ▸ hcondR.2.2.1⟩
      · exact hI.opened_spec w' r' hop
    delivered_honest := hdelH
    delivered_corrupt := hdelC
    delivered_allSub := fun _ _ => by simpa [SFEState.allSubmitted, hfields.1] using hsfe₁_all
    aborted_eq := hI.aborted_eq.trans hfields.2.symm }

private theorem gmwStep_backdoor_deliverOpen (κ : ℕ) (hne : Cset ≠ Finset.univ)
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset) {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) (w : ℕ) (r : Fin n) :
    ∃ sfe',
      ((gmwIdealMachine n wIn wOut C κ Cset).handle
          (.inr (.inr (.inr (.inr (.deliverOpen w r)))))).run iSt =
        pure (.inr (.inr (.inr .ack)),
          (gmwPack C ((gmwSync C Cset iSt).onBackdoor (.deliverOpen w r)).2, sfe')) ∧
      GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverOpen w r)).2)
        (gmwPack C ((gmwSync C Cset iSt).onBackdoor (.deliverOpen w r)).2, sfe') := by
  rcases iSt with ⟨b, sfe⟩
  set aS₁ := gmwSync C Cset (b, sfe)
  set aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverOpen w r)
  have hflip_eq : ((rSt.2.onBackdoor (.deliverOpen w r)).2.opened w r && !rSt.2.opened w r) =
      (aS₂.opened w r && !aS₁.opened w r) := by
    rw [congrFun (congrFun hsync'.opened_eq w) r, congrFun (congrFun hI.sync.opened_eq w) r]
  by_cases hflip : (aS₂.opened w r && !aS₁.opened w r) = true
  · obtain ⟨hcondR, haR₂_eq⟩ := rSt.2.onBackdoor_deliverOpen_of_flip w r (hflip_eq.trans hflip)
    have hsub_hon : ∀ i ∉ Cset, rSt.1 i = true := fun i hi => Bool.eq_true_of_not_eq_false
      fun hst => absurd ((hI.honest_unsub i hi hst).2.2 w r) (by simp [hcondR.2.2.2 i])
    have hopen_mem := of_decide_eq_true
      (((hI.honest_sub h₀ hh₀ (hsub_hon h₀ hh₀)).2.1 w r).symm.trans (hcondR.2.2.2 h₀))
    have hallIn := hI.wire_deps.allInputs_of_openWire hopen_mem hcondR.2.2.1
    have hsfe₁_all : (gmwFlushedState Cset aS₁ sfe).allSubmitted = true :=
      gmwFlushedState_allSubmitted Cset aS₁ sfe fun h hh =>
        (hI.submitted_eq h hh).symm.trans (hsub_hon h hh)
    refine ⟨gmwDeliverOpenSfe C Cset aS₁ sfe w r,
      gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe _ _ (by
        simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
        rfl) ?_,
      gmwStep_deliverOpen_inv hI hcondR haR₂_eq hopen_mem hallIn hsfe₁_all⟩
    dsimp only [liftNet]
    rw [ite_eq_left hflip, Machine.liftRightProgram_bind]
    have hrun := gmwStep_deliverOpen_run C κ Cset aS₁ sfe w r hsfe₁_all
      (hI.aborted_eq ▸ hcondR.2.1)
    dsimp only [liftNet, aS₁, gmwSync] at hrun
    refine (Machine.runFrom_bind (gmwSfeProto C κ Cset) _ _ sfe).trans ?_
    rw [hrun]
    uc_norm
  · have hsame := rSt.2.onBackdoor_deliverOpen_eq_self w r (hflip_eq.symm ▸ hflip)
    have hsync_rt := gmwSync_pack_onBackdoor Cset sfe sfe b (.deliverOpen w r) (fun _ _ => rfl)
    refine ⟨sfe, gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe sfe _ (by
        simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
        rfl) ?_, ?_⟩
    · dsimp only [liftNet]
      rw [ite_eq_right hflip]
      uc_norm
    · rw [hsame]
      exact { hI with sync := hsync_rt.symm ▸ hsame ▸ hsync' }

private theorem gmwStep_backdoor_abort {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) :
    GMWInv C Cset (rSt.1, { rSt.2 with aborted := true })
      (gmwPack C { gmwSync C Cset iSt with aborted := true }, { iSt.2 with aborted := true }) :=
  { hI with
    inBoundsR := hI.inBoundsR.onBackdoor .abort
    wire_deps := ⟨hI.wire_deps.spec⟩
    sync := (gmwSync_pack_onBackdoor Cset iSt.2 { iSt.2 with aborted := true } iSt.1 .abort
      (fun _ _ => rfl)).symm ▸ (hI.sync.onBackdoor .abort).2
    aborted_eq := rfl }

private theorem gmwStep_backdoor_query {rSt : GMWRealSt n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset rSt iSt) (bq : AuthGMWBackQ n)
    (hbq : (∃ w op, bq = .queryWire w op) ∨ (∃ w r, bq = .queryOpen w r)) :
    (rSt.2.onBackdoor bq).1 = ((gmwSync C Cset iSt).onBackdoor bq).1 ∧
    (rSt.2.onBackdoor bq).2 = rSt.2 ∧ ((gmwSync C Cset iSt).onBackdoor bq).2 = gmwSync C Cset iSt ∧
    GMWInv C Cset rSt (gmwPack C (gmwSync C Cset iSt), iSt.2) := by
  have hst : ∀ s : AuthGMWState n, (s.onBackdoor bq).2 = s := fun s => by
    rcases hbq with ⟨w, op, rfl⟩ | ⟨w, r, rfl⟩ <;> dsimp only [AuthGMWState.onBackdoor] <;>
      split_ifs <;> rfl
  exact ⟨(hI.sync.onBackdoor bq).1, hst rSt.2, hst _,
    { hI with sync := (gmwSync_pack_id Cset iSt).symm ▸ hI.sync }⟩

/-! ### Exact simulation theorem and call-bounded UC realization -/

private theorem exec_maliciousGMWAuth_of_step
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)) (κ : ℕ) (z : List Bool)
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

private theorem gmwIdealMachine_handle_inr_pure (κ : ℕ) (nq : GMWAuthRealQ n wIn)
    (b b' : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn))
    (rep : GMWAuthRealR n wOut)
    (heq : ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b = pure (rep, b')) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
      pure (rep, (b', sfe)) := by
  refine (gmwIdealMachine_handle_inr C κ Cset nq b sfe).trans ?_
  rw [heq]
  dsimp only [liftNet]
  uc_norm

private theorem exec_maliciousGMWAuth_eq_univ
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)) (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Finset.univ Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Finset.univ Z κ z := by
  refine exec_maliciousGMWAuth_of_step Z κ z
    (fun rSt iSt => ∃ st a, rSt = gmwRealState C κ Finset.univ st a ∧ a = iSt.1.toAuthState)
    ⟨fun _ => false, { cap := gmwCapVal n wIn wOut C }, rfl,
      by simp [BoundedAuthState.toAuthState]⟩ ?_
  rintro q _ ⟨b, sfe⟩ ⟨st, a, rfl, hEq'⟩
  dsimp only at hEq'
  subst hEq'
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩⟩
  · exact ⟨none, _, _, gmwRealMachine_handle_inl_mem C κ Finset.univ (Finset.mem_univ i) x st _,
      gmwIdealMachine_handle_inl_mem C κ Finset.univ (Finset.mem_univ i) x b sfe,
      ⟨st, _, rfl, rfl⟩⟩
  · obtain ⟨st', _, hR⟩ := gmwRealMachine_handle_inr_inl C κ Finset.univ i x st _
    exact ⟨.inl none, _, _, hR,
      gmwIdealMachine_handle_inr_pure κ _ b b sfe _ (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st', _, rfl, rfl⟩⟩
  · exact ⟨.inr (.inl ()), _, _, gmwRealMachine_handle_inr_inr_inl C κ Finset.univ st _,
      gmwIdealMachine_handle_inr_pure κ _ b b sfe _ (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, _, rfl, rfl⟩⟩
  · exact ⟨.inr (.inr (.inl (b.toAuthState.onInput i x).1)), _, _,
      by simpa using gmwRealMachine_handle_inr_inr_inr_inl C κ Finset.univ i x st _,
      gmwIdealMachine_handle_inr_pure κ _ b (gmwPack C (b.toAuthState.onInput i x).2) sfe _
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, _, rfl,
        (BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onInput i x)).symm⟩⟩
  · exact ⟨.inr (.inr (.inr (b.toAuthState.onBackdoor bq).1)), _, _,
      gmwRealMachine_handle_inr_inr_inr_inr C κ Finset.univ bq st _,
      gmwIdealMachine_handle_inr_pure κ _ b (gmwPack C (b.toAuthState.onBackdoor bq).2) sfe _
        (by simp [maliciousGMWAuthSim, StateT.run]),
      ⟨st, _, rfl,
        (BoundedAuthState.toAuthState_ofAuthState (b.toAuthState_inBounds.onBackdoor bq)).symm⟩⟩

private theorem gmwStep_nonUniv_corrupt (κ : ℕ) (hne : Cset ≠ Finset.univ)
    (i : Fin n) (x : AuthGMWInput n) {st : Fin n → Bool} {a : AuthGMWState n}
    {b : BoundedAuthState n (gmwCapVal n wIn wOut C)} {sfe : SFEState n (BitString wIn)}
    (hI : GMWInv C Cset (st, a) (b, sfe)) :
    ∃ rep st' a' iSt',
      ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
          (gmwRealState C κ Cset st a) = pure (rep, gmwRealState C κ Cset st' a') ∧
      ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
          (b, sfe) = pure (rep, iSt') ∧
      GMWInv C Cset (st', a') iSt' := by
  let aS₁ := gmwSync C Cset (b, sfe)
  by_cases hi : i ∈ Cset
  · have hR := ite_eq_left hi ▸ gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a
    cases hx : x with
    | queryOpen w =>
      obtain ⟨hrun, hinv'⟩ := gmwStep_corrupt_queryOpen hI κ hi w
      refine ⟨.inr (.inr (.inl (a.onInput i (.queryOpen w)).1)), st, a, (gmwPack C aS₁, sfe),
        by rw [← hx, hR, hx, a.onInput_queryOpen_snd],
        gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe sfe _ (by
          simp only [maliciousGMWAuthSim, StateT.run, hne, hi, ↓reduceIte]
          rfl) ?_, hinv'⟩
      dsimp only [liftNet] at hrun ⊢
      uc_norm [hrun]
    | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
      obtain ⟨hrep, hinv'⟩ := gmwStep_corrupt_input hI hi x (fun _ h => by cases hx.symm.trans h)
      refine ⟨.inr (.inr (.inl (a.onInput i x).1)), st, (a.onInput i x).2,
        (gmwPack C (aS₁.onInput i x).2, sfe), hx ▸ hR,
        gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe sfe _ (by
          simp only [maliciousGMWAuthSim, StateT.run, hne, hi, ↓reduceIte]
          rfl) ?_, hinv'⟩
      dsimp only [liftNet, aS₁]
      rw [← hx, ← hrep]
      uc_norm
  · exact ⟨.inr (.inr (.inl none)), st, a, (b, sfe),
      by simpa [hi] using gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a,
      gmwIdealMachine_handle_inr_pure κ _ b b sfe _
        (by simp [maliciousGMWAuthSim, StateT.run, hne, hi]), hI⟩

private theorem gmwStep_nonUniv_backdoor (κ : ℕ) (hne : Cset ≠ Finset.univ)
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset) (bq : AuthGMWBackQ n) {st : Fin n → Bool} {a : AuthGMWState n}
    {b : BoundedAuthState n (gmwCapVal n wIn wOut C)} {sfe : SFEState n (BitString wIn)}
    (hI : GMWInv C Cset (st, a) (b, sfe)) :
    ∃ rep st' a' iSt',
      ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
          (gmwRealState C κ Cset st a) = pure (rep, gmwRealState C κ Cset st' a') ∧
      ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
          (b, sfe) = pure (rep, iSt') ∧
      GMWInv C Cset (st', a') iSt' := by
  let aS₁ := gmwSync C Cset (b, sfe)
  have hR := gmwRealMachine_handle_inr_inr_inr_inr C κ Cset bq st a
  cases hbq : bq with
  | queryWire _ _ | queryOpen _ _ =>
    obtain ⟨hrep, hR2, hS2, hinv'⟩ := gmwStep_backdoor_query hI bq (by simp [hbq])
    refine ⟨.inr (.inr (.inr (a.onBackdoor bq).1)), st, a, (gmwPack C aS₁, sfe),
      by rw [← hbq, hR, hR2],
      gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe sfe _ (by
        simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
        rfl) ?_, hinv'⟩
    dsimp only [liftNet, aS₁]
    rw [← hbq, ← hrep, hS2]
    uc_norm
  | deliverWire w op =>
    refine ⟨.inr (.inr (.inr (a.onBackdoor (.deliverWire w op)).1)), st,
      (a.onBackdoor (.deliverWire w op)).2, (gmwPack C (aS₁.onBackdoor (.deliverWire w op)).2, sfe),
      hbq ▸ hR, gmwIdealMachine_handle_inr_poll κ _ _ b _ sfe sfe _ (by
        simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
        rfl) ?_,
      gmwStep_backdoor_deliverWire hh₀ hI w op⟩
    dsimp only [liftNet, aS₁]
    rw [← (hI.sync.onBackdoor (.deliverWire w op)).1]
    uc_norm
  | deliverOpen w r =>
    obtain ⟨sfe', hId, hinv'⟩ := gmwStep_backdoor_deliverOpen κ hne hh₀ hI w r
    exact ⟨.inr (.inr (.inr .ack)), st, (a.onBackdoor (.deliverOpen w r)).2,
      (gmwPack C (aS₁.onBackdoor (.deliverOpen w r)).2, sfe'),
      by rw [← hbq, hR, hbq, a.onBackdoor_deliverOpen_fst], hId, hinv'⟩
  | abort =>
    exact ⟨.inr (.inr (.inr .ack)), st, { a with aborted := true },
      (gmwPack C { aS₁ with aborted := true }, { sfe with aborted := true }),
      (by
        subst hbq
        exact hR),
      gmwIdealMachine_handle_abort C κ hne b sfe,
      gmwStep_backdoor_abort hI⟩

private theorem gmwStep_nonUniv (κ : ℕ) (hne : Cset ≠ Finset.univ)
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ GMWAuthRealQ n wIn)
    {st : Fin n → Bool} {a : AuthGMWState n} {iSt : GMWIdealSt C}
    (hI : GMWInv C Cset (st, a) iSt) :
    ∃ rep st' a' iSt',
      ((gmwRealMachine n wIn wOut C κ Cset).handle q).run (gmwRealState C κ Cset st a) =
        pure (rep, gmwRealState C κ Cset st' a') ∧
      ((gmwIdealMachine n wIn wOut C κ Cset).handle q).run iSt = pure (rep, iSt') ∧
      GMWInv C Cset (st', a') iSt' := by
  rcases iSt with ⟨b, sfe⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Fin n, h₀ ∉ Cset :=
    not_forall.mp fun hall => hne (Finset.eq_univ_iff_forall.mpr hall)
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
        refine (gmwIdealMachine_handle_inl_notMem C κ Cset hi (.input v) b sfe).trans ?_
        dsimp only [SFEState.input]
        split_ifs <;> rfl
      | query =>
        refine ⟨sfe.partyOutput (MPC.circuitFunctionality n wIn wOut C) i, st, a, (b, sfe), ?_,
          gmwIdealMachine_handle_inl_notMem C κ Cset hi .query b sfe, hI⟩
        rw [gmwRealMachine_handle_inl_notMem_query C κ Cset hi st a hI.inBoundsR.cap_eq
          (fun w _ hop => (hI.opened_spec w i hop).2), gmwStep_honest_query hI hi]
  · obtain ⟨st', hst', hR⟩ := gmwRealMachine_handle_inr_inl C κ Cset i x st a
    exact ⟨.inl none, st', a, (b, sfe), hR, gmwIdealMachine_handle_inr_pure κ _ b b sfe _
      (by simp [maliciousGMWAuthSim, StateT.run, hne]), hI.of_honest_st_eq hst'⟩
  · exact ⟨.inr (.inl ()), st, a, (b, sfe), gmwRealMachine_handle_inr_inr_inl C κ Cset st a,
      gmwIdealMachine_handle_inr_pure κ _ b b sfe _
        (by simp [maliciousGMWAuthSim, StateT.run, hne]), hI⟩
  · exact gmwStep_nonUniv_corrupt κ hne i x hI
  · exact gmwStep_nonUniv_backdoor κ hne hh₀ bq hI

end Internal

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
    exact exec_maliciousGMWAuth_eq_univ Z κ z
  · refine exec_maliciousGMWAuth_of_step Z κ z
      (fun rSt iSt => ∃ st a, rSt = gmwRealState C κ Cset st a ∧ GMWInv C Cset (st, a) iSt)
      ⟨fun _ => false, { cap := gmwCapVal n wIn wOut C }, rfl, gmwInv_init C Cset⟩ ?_
    rintro q _ iSt ⟨st, a, rfl, hI'⟩
    obtain ⟨rep, st', a', iSt', hR, hId, hI''⟩ := gmwStep_nonUniv κ hU q hI'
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
