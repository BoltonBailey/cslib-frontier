/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.BothHonestBack
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UpdateSimp

/-!
# Both-Honest Exact Zero-Error Simulation for `authGMW2Protocol`

Proves exact zero-error UC execution equality between `authGMW2Protocol cap` (in the
`fHComMul`-hybrid model against `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) when both parties are honest (`0 ∉ C` and `1 ∉ C`), in this library's
call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020], Section 4;
budgets count oracle calls and private coin draws only, with unbounded local computation, and
no `Adversary.IsPPT`, `Computational.EmulatesOn`, or polynomial-time ITM UC implication is
claimed, not yet `Realizes` or `Emulates`). The proof uses `Machine.eval_run_eq_of_kernel`
(`AuthGMW2BH.kernel`, `AuthGMW2BH.Inv`), `PMF.bind_uniformOfFintype_update`, and
`eval_unifBool_bind_xor_left`. The remaining corruption regimes (`C = {0}`, `C = {1}`), full
`Realizes`, and honest-run completeness are not proved in the library yet and are tracked by
#1212.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_bothHonest`: exact real/ideal execution equality
  (`0, 1 ∉ C`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open AuthGMW2BH Cslib.Probability

/-! ### Small local helpers -/

private theorem opt_none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) :
    o = none := by
  cases o <;> simp_all

private theorem agmw_upd_pt {β : Type} (f : Fin 2 → AGMWPartyState) (i : Fin 2)
    (a : AGMWPartyState) (g : AGMWPartyState → β) (h : g a = g (f i)) (k : Fin 2) :
    g (Function.update f i a k) = g (f k) := by
  by_cases hk : k = i <;> simp [hk, h]

private theorem agmw_bank_simProveAnd (hm : HComMulState) (i k : Fin 2) (a b d : ℕ) :
    agmwBank (agmwSimProveAnd i a b d hm) k = agmwBank hm k := by
  dsimp only [agmwSimProveAnd]
  split <;> rfl

private theorem agmw_mul_simProveAnd (hm : HComMulState) (i : Fin 2) (a b d : ℕ) :
    (agmwSimProveAnd i a b d hm).mulSlots = hm.mulSlots := by
  dsimp only [agmwSimProveAnd]
  split <;> rfl

private theorem agmw_stepInput_commit_eq {hm : HComMulState} {i : Fin 2} {id : ℕ} {b : Bool}
    (hlt : id < (agmwBank hm i).cap) (hnone : (agmwBank hm i).bits id = none) :
    (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, HComMulState.setBankBit]
  simp only [agmwBank] at hlt hnone
  simp [hlt, hnone]

private theorem agmw_stepInput_openLin_eq {hm : HComMulState} {i : Fin 2} {ids : List ℕ}
    (hall : (agmwBank hm i).allCommitted ids = true) :
    (hm.stepInput i (.openLin ids)).2 =
      agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids) := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, agmwSetBankOpened]
  simp only [agmwBank] at hall ⊢
  simp [hall]

private theorem agmw_stepInput_reqMul_eq {hm : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hmId : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req i = none) :
    (hm.stepInput i (.reqMul mId sp)).2 =
      hm.setMul mId
        { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) } := by
  dsimp only [HComMulState.stepInput]
  simp [hmId, hsp, hnone]

private theorem agmw_extractMulShare_some {hm : HComMulState} {i : Fin 2} {mId : ℕ} {b : Bool}
    (h : agmwExtractMulShare (hm.stepInput i (.queryMul mId)).1 = some b) :
    mId < hm.cap ∧ (hm.mulSlots mId).delivered i = true ∧
      ∃ uv, (hm.mulSlots mId).shares = some uv ∧ agmwPickShare i uv = b := by
  dsimp only [HComMulState.stepInput] at h
  by_cases hlt : mId < hm.cap
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.mulSlots mId).delivered i = true
    · simp only [hd, ↓reduceIte] at h
      rcases hs : (hm.mulSlots mId).shares with _ | ⟨u, v⟩
      · simp [hs, agmwExtractMulShare] at h
      · simp only [hs, agmwExtractMulShare, Option.some.injEq] at h
        exact ⟨hlt, hd, (u, v), rfl, h⟩
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractMulShare] at h
  · simp [hlt, agmwExtractMulShare] at h

private theorem mul_add_ne_of_ne {a b x y : ℕ} (ha : 0 < a) (h : x ≠ y) :
    a * x + b ≠ a * y + b := fun e => h (Nat.mul_left_cancel ha (Nat.add_right_cancel e))

private theorem slotShare_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) : agmwSlotShare w₁ ≠ agmwSlotShare w₂ :=
  mul_add_ne_of_ne (by decide) h

private theorem slotLocAnd_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) :
    agmwSlotLocAnd w₁ ≠ agmwSlotLocAnd w₂ := mul_add_ne_of_ne (by decide) h

private theorem mulAB_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) : agmwMulAB w₁ ≠ agmwMulAB w₂ :=
  mul_add_ne_of_ne (b := 0) (by decide) h

private theorem mulBA_ne {w₁ w₂ : ℕ} (h : w₁ ≠ w₂) : agmwMulBA w₁ ≠ agmwMulBA w₂ :=
  mul_add_ne_of_ne (by decide) h

private theorem slot_zero_ne_share {w : ℕ} : agmwSlotZero ≠ agmwSlotShare w :=
  Nat.zero_ne_add_one _

private theorem slot_zero_ne_locAnd {w : ℕ} : agmwSlotZero ≠ agmwSlotLocAnd w :=
  Nat.zero_ne_add_one _

private theorem slot_share_ne_locAnd {w₁ w₂ : ℕ} : agmwSlotShare w₁ ≠ agmwSlotLocAnd w₂ := by
  dsimp only [agmwSlotShare, agmwSlotLocAnd]
  omega

private theorem mulAB_ne_ba {w₁ w₂ : ℕ} : agmwMulAB w₁ ≠ agmwMulBA w₂ := by
  dsimp only [agmwMulAB, agmwMulBA]
  omega

private theorem mulAB_ne_pad {w₁ w₂ : ℕ} {r : Fin 2} : agmwMulAB w₁ ≠ agmwMulPad w₂ r := by
  have := r.isLt
  dsimp only [agmwMulAB, agmwMulPad]
  omega

private theorem mulBA_ne_pad {w₁ w₂ : ℕ} {r : Fin 2} : agmwMulBA w₁ ≠ agmwMulPad w₂ r := by
  have := r.isLt
  dsimp only [agmwMulBA, agmwMulPad]
  omega

private theorem mulPad_ne {w₁ w₂ : ℕ} {r₁ r₂ : Fin 2} (h : ¬(w₁ = w₂ ∧ r₁ = r₂)) :
    agmwMulPad w₁ r₁ ≠ agmwMulPad w₂ r₂ := fun e => by
  have := r₁.isLt
  have := r₂.isLt
  dsimp only [agmwMulPad] at e
  exact h ⟨by omega, Fin.ext (by omega)⟩

private theorem mulPubEq_queryOpen_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (ids : List ℕ) :
    (s₁.stepInput i (.queryOpen ids)).1 = (s₂.stepInput i (.queryOpen ids)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver]
  simp only [agmwBank] at hb
  rw [h.cap_eq, hb.openDeliv_eq, hb.opened_eq, hb.aborted_eq]
  split_ifs <;> rfl

private theorem slotOcc_congr_same {pt pt' : Fin 2 → AGMWPartyState} {hm hm' : HComMulState}
    (hb : ∀ k id, ((agmwBank hm k).bits id).isSome = slotOcc pt hm k id)
    (hbits : ∀ k, (agmwBank hm' k).bits = (agmwBank hm k).bits)
    (hzc : ∀ k, (pt' k).zeroCommitted = (pt k).zeroCommitted)
    (hsc : ∀ k, (pt' k).shareCommitted = (pt k).shareCommitted)
    (hst : ∀ k, (pt' k).started = (pt k).started)
    (hcmd : ∀ k, (pt' k).wireCmd = (pt k).wireCmd)
    (hout : ∀ m, (hm'.mulSlots m).outCommitted = (hm.mulSlots m).outCommitted) :
    ∀ k id, ((agmwBank hm' k).bits id).isSome = slotOcc pt' hm' k id := by
  intro k id
  rw [hbits k, hb k id]
  dsimp only [slotOcc, isStartedAnd]
  rw [hzc k, hsc k, hst k, hcmd k]
  simp only [hout]

private theorem slotOcc_congr_upd {pt : Fin 2 → AGMWPartyState} {i : Fin 2} {p' : AGMWPartyState}
    {hm hm' : HComMulState} (hb : ∀ k id, ((agmwBank hm k).bits id).isSome = slotOcc pt hm k id)
    (hbits : ∀ k, (agmwBank hm' k).bits = (agmwBank hm k).bits)
    (hzc : p'.zeroCommitted = (pt i).zeroCommitted)
    (hsc : p'.shareCommitted = (pt i).shareCommitted)
    (hst : p'.started = (pt i).started) (hcmd : p'.wireCmd = (pt i).wireCmd)
    (hout : ∀ m, (hm'.mulSlots m).outCommitted = (hm.mulSlots m).outCommitted) :
    ∀ k id, ((agmwBank hm' k).bits id).isSome = slotOcc (Function.update pt i p') hm' k id :=
  slotOcc_congr_same hb hbits (agmw_upd_pt pt i p' AGMWPartyState.zeroCommitted hzc)
    (agmw_upd_pt pt i p' AGMWPartyState.shareCommitted hsc)
    (agmw_upd_pt pt i p' AGMWPartyState.started hst)
    (agmw_upd_pt pt i p' AGMWPartyState.wireCmd hcmd) hout

private theorem inv_same_wire_upd {c : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {i : Fin 2} {p' : AGMWPartyState} {hm' : HComMulState}
    (hcor : hm'.corrupt = sS.hm.corrupt := by rfl)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hp_base : p'.wireCmd = (sS.party i).wireCmd ∧ p'.started = (sS.party i).started ∧
      p'.shareCommitted = (sS.party i).shareCommitted ∧ p'.ready = (sS.party i).ready ∧
      p'.opened = (sS.party i).opened ∧ p'.aborted = (sS.party i).aborted := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hms : ∀ m, (hm'.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (hm'.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (hm'.mulSlots m).delivered = (sS.hm.mulSlots m).delivered := by
      exact fun _ => ⟨rfl, rfl, rfl⟩)
    (hp_os : ∀ k w r, (Function.update sS.party i p' k).openStarted w r = true →
      (sS.party k).ready w = true ∧ sF.openVote w r k = true ∧
        (Function.update sS.party i p' k).zeroCommitted = true)
    (hp_sent : ∀ k w r, (Function.update sS.party i p' k).openSent w r = true →
      k = 1 - r ∧ (Function.update sS.party i p' k).openStarted w r = true ∧
        (sS.hm.mulSlots (agmwMulPad w r)).delivered k = true)
    (hp_ol : ∀ k w r, ((agmwBank hm' k).opened (agmwLinOpen w r)).isSome =
      (Function.update sS.party i p' k).openSent w r)
    (hb_occ : ∀ k id, ((agmwBank hm' k).bits id).isSome =
      slotOcc (Function.update sS.party i p') hm' k id)
    (hm_req : ∀ k m, (hm'.mulSlots m).req k = mulReq (Function.update sS.party i p' k) m)
    (hm_sr : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      ∃ sp, (hm'.mulSlots m).req 0 = some sp ∧ (hm'.mulSlots m).req 1 = some sp) :
    Inv c C (⟨Function.update sS.party i p', hm'⟩, sF) :=
  hI.of_same_wire hcor hcap hbf rfl rfl rfl rfl rfl
    (fun k => agmw_upd_pt sS.party i p' _ hp_base.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_base.2.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_base.2.2.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_base.2.2.2.1 k) hms
    (fun k w => (agmw_upd_pt sS.party i p' AGMWPartyState.opened hp_base.2.2.2.2.1 k).symm ▸
      hI.f_opened k w)
    hI.f_opened_wire
    (fun k => (agmw_upd_pt sS.party i p' AGMWPartyState.aborted hp_base.2.2.2.2.2 k).trans
      (hI.f_aborted k))
    hp_os hp_sent hp_ol hb_occ hm_req hm_sr

private theorem inv_same_wire_open {c : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF sF' : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {i : Fin 2} {p' : AGMWPartyState} {hm' : HComMulState}
    (hcor : hm'.corrupt = sS.hm.corrupt := by rfl)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hf_base : sF'.cap = sF.cap ∧ sF'.wireCmd = sF.wireCmd ∧ sF'.inputVal = sF.inputVal ∧
      sF'.wires = sF.wires ∧ sF'.openVote = sF.openVote ∧ sF'.aborted = sF.aborted := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp_keep : p'.wireCmd = (sS.party i).wireCmd ∧ p'.started = (sS.party i).started ∧
      p'.shareCommitted = (sS.party i).shareCommitted ∧ p'.ready = (sS.party i).ready ∧
      p'.zeroCommitted = (sS.party i).zeroCommitted ∧ p'.openStarted = (sS.party i).openStarted ∧
      p'.aborted = (sS.party i).aborted := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hm_keep : hm'.mulSlots = sS.hm.mulSlots ∧
      ∀ k, (agmwBank hm' k).bits = (agmwBank sS.hm k).bits)
    (hf_op : ∀ k w, ((Function.update sS.party i p' k).opened w).isSome = sF'.opened w k)
    (hf_opw : ∀ k w, sF'.opened w k = true → (sF'.wires w).isSome = true)
    (hp_sent : ∀ k w r, (Function.update sS.party i p' k).openSent w r = true →
      k = 1 - r ∧ (Function.update sS.party i p' k).openStarted w r = true ∧
        (sS.hm.mulSlots (agmwMulPad w r)).delivered k = true)
    (hp_ol : ∀ k w r, ((agmwBank hm' k).opened (agmwLinOpen w r)).isSome =
      (Function.update sS.party i p' k).openSent w r) :
    Inv c C (⟨Function.update sS.party i p', hm'⟩, sF') :=
  hI.of_same_wire hcor hcap hbf
    hf_base.1 hf_base.2.1 hf_base.2.2.1 hf_base.2.2.2.1 hf_base.2.2.2.2.1
    (fun k => agmw_upd_pt sS.party i p' _ hp_keep.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_keep.2.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_keep.2.2.1 k)
    (fun k => agmw_upd_pt sS.party i p' _ hp_keep.2.2.2.1 k)
    (fun _ => by simp [hm_keep.1]) hf_op hf_opw
    (fun k => (agmw_upd_pt sS.party i p' AGMWPartyState.aborted hp_keep.2.2.2.2.2.2 k).trans
      ((hI.f_aborted k).trans hf_base.2.2.2.2.2.symm))
    (fun k w r ho =>
      (agmw_upd_pt sS.party i p' AGMWPartyState.zeroCommitted hp_keep.2.2.2.2.1 k).symm ▸
        hI.p_openStarted k w r
          (agmw_upd_pt sS.party i p' AGMWPartyState.openStarted hp_keep.2.2.2.2.2.1 k ▸ ho))
    hp_sent hp_ol
    (slotOcc_congr_upd hI.b_occ hm_keep.2 hp_keep.2.2.2.2.1 hp_keep.2.2.1 hp_keep.2.1
      hp_keep.1 (fun _ => by simp [hm_keep.1]))
    (fun k m => by
      rw [hm_keep.1, hI.m_req k m]
      exact (agmw_upd_pt sS.party i p' (fun p => mulReq p m)
        (by simp [mulReq, hp_keep.2.1, hp_keep.1, hp_keep.2.2.2.2.2.1]) k).symm)
    (fun m hs => by simpa [hm_keep.1] using hI.m_shares_req m hs)

private theorem readyOp_setReady {C : Finset (Fin 2)} {pt : Fin 2 → AGMWPartyState}
    (h0 : (0 : Fin 2) ∉ C) {w : ℕ} {op : AuthGMWWireOp 2} (hc0 : (pt 0).wireCmd w = some op) :
    readyOp (agmwSetReady C w pt) = Function.update (readyOp pt) w (some op) := by
  funext w'
  dsimp only [readyOp, agmwSetReady]
  simp only [ite_eq_right h0]
  by_cases hw' : w' = w <;> simp [hw', hc0, readyOp]

private theorem evalWireOp_congr {s₁ s₂ : AuthGMWState 2} {w : ℕ} {op : AuthGMWWireOp 2}
    (hiv : ∀ k, s₁.inputVal w k = s₂.inputVal w k)
    (hw : ∀ u ∈ op.deps, s₁.wires u = s₂.wires u) :
    s₁.evalWireOp w op = s₂.evalWireOp w op := by
  rcases op with owner | (_ | a | ⟨a, b⟩ | ⟨a, b⟩)
  · exact hiv owner
  · rfl
  · simp [AuthGMWState.evalWireOp, hw a (by simp [AuthGMWWireOp.deps])]
  · simp [AuthGMWState.evalWireOp, hw a (by simp [AuthGMWWireOp.deps]),
      hw b (by simp [AuthGMWWireOp.deps])]
  · simp [AuthGMWState.evalWireOp, hw a (by simp [AuthGMWWireOp.deps]),
      hw b (by simp [AuthGMWWireOp.deps])]

private theorem mkHM_congr_upd (c : ℕ) (pt : Fin 2 → AGMWPartyState) (i : Fin 2)
    (p' : AGMWPartyState) (hm : HComMulState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (hcmd : p'.wireCmd = (pt i).wireCmd) (hsc : p'.shareCommitted = (pt i).shareCommitted)
    (hrd : p'.ready = (pt i).ready) (hos : p'.openSent = (pt i).openSent) :
    (∀ k, bhShare c (Function.update pt i p') iv f k = bhShare c pt iv f k) ∧
      mkHM c ⟨Function.update pt i p', hm⟩ iv f = mkHM c ⟨pt, hm⟩ iv f :=
  mkHM_congr_same_wire (c := c) (pt₁ := Function.update pt i p') (pt₂ := pt) (hm := hm)
    (iv := iv) (f := f) (agmw_upd_pt pt i p' AGMWPartyState.wireCmd hcmd)
    (agmw_upd_pt pt i p' AGMWPartyState.shareCommitted hsc)
    (agmw_upd_pt pt i p' AGMWPartyState.ready hrd 0)
    (agmw_upd_pt pt i p' AGMWPartyState.openSent hos)

private theorem mkParty_upd {c : ℕ} {pt : Fin 2 → AGMWPartyState} {sF : AuthGMWState 2}
    {f f' : ℕ → Bool} {i : Fin 2} {p' q' : AGMWPartyState}
    (hsh_ne : ∀ k, k ≠ i →
      bhShare c (Function.update pt i p') sF.inputVal f k = bhShare c pt sF.inputVal f' k)
    (hsh_i : q'.share = bhShare c (Function.update pt i p') sF.inputVal f i)
    (hcmd : q'.wireCmd = fun w => sF.wireCmd w i := by rfl)
    (hiv : q'.inputVal = fun w => sF.inputVal w i := by rfl)
    (hov : q'.openVote = fun w r => sF.openVote w r i := by rfl)
    (hzc : q'.zeroCommitted = p'.zeroCommitted := by rfl)
    (hst : q'.started = p'.started := by rfl)
    (hsc : q'.shareCommitted = p'.shareCommitted := by rfl)
    (hrd : q'.ready = p'.ready := by rfl)
    (hos : q'.openStarted = p'.openStarted := by rfl)
    (hsn : q'.openSent = p'.openSent := by rfl)
    (hop : q'.opened = fun w => if sF.opened w i then sF.wires w else none := by rfl)
    (hab : q'.aborted = p'.aborted := by rfl) :
    Function.update (mkParty c pt sF f') i q' = mkParty c (Function.update pt i p') sF f := by
  funext k
  by_cases hk : k = i
  · simp only [hk, Function.update_self, mkParty]
    exact AGMWPartyState.ext hcmd hiv hov hzc hst hsc hsh_i hrd hos hsn hop hab
  · simp only [Function.update_of_ne hk, mkParty, hsh_ne k hk]

private theorem bhShare_update_pt {c : ℕ} {pt : Fin 2 → AGMWPartyState} {sF : AuthGMWState 2}
    {f : ℕ → Bool} {i : Fin 2} {p' : AGMWPartyState} {w : ℕ} {sh : Bool}
    (hsh_ne : ∀ k w', ¬ (k = i ∧ w' = w) →
      bhShare c (Function.update pt i p') sF.inputVal f k w' = bhShare c pt sF.inputVal f k w')
    (hsh_w : bhShare c (Function.update pt i p') sF.inputVal f i w = sh) :
    Function.update (bhShare c pt sF.inputVal f i) w sh =
      bhShare c (Function.update pt i p') sF.inputVal f i := funext fun w' =>
  if hw' : w' = w then by simp [hw', hsh_w]
  else (Function.update_of_ne hw' ..).trans (hsh_ne i w' fun e => hw' e.2).symm

private theorem readyOp_upd_wire {pt : Fin 2 → AGMWPartyState} {i : Fin 2} {p' : AGMWPartyState}
    {w : ℕ} (hnr0 : (pt 0).ready w = false) (hrd : p'.ready = (pt i).ready)
    (hcmd : ∀ w', w' ≠ w → p'.wireCmd w' = (pt i).wireCmd w') :
    readyOp (Function.update pt i p') = readyOp pt := by
  funext w'
  dsimp only [readyOp]
  rw [agmw_upd_pt pt i p' AGMWPartyState.ready hrd 0]
  rcases eq_or_ne w' w with rfl | hw'
  · simp [hnr0]
  · by_cases h0 : (0 : Fin 2) = i <;> simp [h0, hcmd w' hw']

private theorem slotOcc_setBit {pt : Fin 2 → AGMWPartyState} {hm hm' : HComMulState}
    {i : Fin 2} {p' : AGMWPartyState} {id₀ : ℕ}
    (hb : ∀ k id, ((agmwBank hm k).bits id).isSome = slotOcc pt hm k id)
    (hbits : ∀ k, (agmwBank hm' k).bits = (agmwBank (hm.setBankBit i id₀ false) k).bits)
    (hout : ∀ m, (hm'.mulSlots m).outCommitted = (hm.mulSlots m).outCommitted)
    (hz : ∀ k, (Function.update pt i p' k).zeroCommitted =
      if k = i ∧ agmwSlotZero = id₀ then true else (pt k).zeroCommitted)
    (hsc : ∀ k w', (Function.update pt i p' k).shareCommitted w' =
      if k = i ∧ agmwSlotShare w' = id₀ then true else (pt k).shareCommitted w')
    (hia : ∀ k w', isStartedAnd (Function.update pt i p' k) w' =
      if k = i ∧ agmwSlotLocAnd w' = id₀ then true else isStartedAnd (pt k) w')
    (hne_out : ∀ m, mulOutSlot m ≠ id₀) :
    ∀ k id, ((agmwBank hm' k).bits id).isSome = slotOcc (Function.update pt i p') hm' k id := by
  intro k id
  rw [hbits, bank_bits_set_isSome, hb]
  rcases slot_cases id with rfl | ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨m, rfl⟩
  · simp only [slotOcc_zero, hz]
  · simp only [slotOcc_share, hsc]
  · simp only [slotOcc_locAnd, hia]
  · simp only [slotOcc_mulOut, hout, hne_out m, and_false, ↓reduceIte]

private theorem slotOcc_setShare {pt : Fin 2 → AGMWPartyState} {hm hm' : HComMulState}
    {i : Fin 2} {p' : AGMWPartyState} {w : ℕ}
    (hb : ∀ k id, ((agmwBank hm k).bits id).isSome = slotOcc pt hm k id)
    (hbits : ∀ k, (agmwBank hm' k).bits =
      (agmwBank (hm.setBankBit i (agmwSlotShare w) false) k).bits)
    (hout : ∀ m, (hm'.mulSlots m).outCommitted = (hm.mulSlots m).outCommitted)
    (hz : p'.zeroCommitted = (pt i).zeroCommitted)
    (hsc : p'.shareCommitted = Function.update (pt i).shareCommitted w true)
    (hia : ∀ w', isStartedAnd p' w' = isStartedAnd (pt i) w') :
    ∀ k id, ((agmwBank hm' k).bits id).isSome = slotOcc (Function.update pt i p') hm' k id :=
  slotOcc_setBit hb hbits hout
    (fun k => by
      rw [agmw_upd_pt pt i p' AGMWPartyState.zeroCommitted hz k]
      simp [slot_zero_ne_share])
    (fun k w' => by
      by_cases hk : k = i
      · by_cases hw' : w' = w <;> [simp [hk, hw', hsc]; simp [hk, hw', slotShare_ne hw', hsc]]
      · simp [hk])
    (fun k w' => by by_cases hk : k = i <;> simp [hk, slot_share_ne_locAnd.symm, hia])
    (fun m => mulOutSlot_ne_share m w)

private theorem mkReal_upd_wire_ctx {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) {i : Fin 2} {w : ℕ} {p' : AGMWPartyState}
    (hnr0 : (sS.party 0).ready w = false) (hnsc : (sS.party i).shareCommitted w = false)
    (hrd : p'.ready = (sS.party i).ready)
    (hcmd : ∀ w', w' ≠ w → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hcmd_st : ∀ w', (sS.party i).started w' = true → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hsc_ne : ∀ w', w' ≠ w → p'.shareCommitted w' = (sS.party i).shareCommitted w')
    (hos : p'.openSent = (sS.party i).openSent) (f : ℕ → Bool) :
    let pt' := Function.update sS.party i p'
    bhAcc c pt' sF.inputVal f = bhAcc c sS.party sF.inputVal f ∧
      (∀ k w', ¬ (k = i ∧ w' = w) →
        bhShare c pt' sF.inputVal f k w' = bhShare c sS.party sF.inputVal f k w') ∧
      mkHM c ⟨pt', sS.hm⟩ sF.inputVal f = mkHM c sS sF.inputVal f := by
  let pt' := Function.update sS.party i p'
  have hacc : bhAcc c pt' sF.inputVal f = bhAcc c sS.party sF.inputVal f := by
    dsimp only [bhAcc, pt']
    rw [readyOp_upd_wire hnr0 hrd hcmd]
  have hsh_ne : ∀ k w', ¬ (k = i ∧ w' = w) →
      bhShare c pt' sF.inputVal f k w' = bhShare c sS.party sF.inputVal f k w' := fun k w' hne => by
    dsimp only [bhShare]
    rw [hacc]
    by_cases hk : k = i
    · subst hk
      have hw' : w' ≠ w := fun e => hne ⟨rfl, e⟩
      simp [pt', hsc_ne w' hw', hcmd w' hw']
    · simp [pt', hk]
  exact ⟨hacc, hsh_ne, hI.mkHM_congr_party f rfl (fun u _ => congrFun hacc u)
    (fun k w' hsc => hsh_ne k w' fun ⟨e1, e2⟩ => Bool.noConfusion (hnsc.symm.trans (e1 ▸ e2 ▸ hsc)))
    (fun k w' hs => by
      by_cases hk : k = i
      · subst hk
        simp [Function.update_self, hcmd_st w' hs]
      · simp [Function.update_of_ne hk])
    (fun k w' r =>
      congrFun (congrFun (agmw_upd_pt sS.party i p' AGMWPartyState.openSent hos k) w') r)⟩

private theorem m_req_of_mulCases {pt' : Fin 2 → AGMWPartyState} {hm' : HComMulState}
    (hab : ∀ k w', (hm'.mulSlots (agmwMulAB w')).req k = mulReq (pt' k) (agmwMulAB w'))
    (hba : ∀ k w', (hm'.mulSlots (agmwMulBA w')).req k = mulReq (pt' k) (agmwMulBA w'))
    (hpad : ∀ k w' r, (hm'.mulSlots (agmwMulPad w' r)).req k = mulReq (pt' k) (agmwMulPad w' r)) :
    ∀ k m, (hm'.mulSlots m).req k = mulReq (pt' k) m := fun k m => by
  rcases mul_cases m with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', r, rfl⟩
  · exact hab k w'
  · exact hba k w'
  · exact hpad k w' r

private theorem mkHM_set_bit_ne {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} {i : Fin 2} {id₀ id : ℕ} {b : Bool} (hne : id ≠ id₀) :
    (agmwBank ((mkHM c sS iv f).setBankBit i id₀ b) i).bits id =
      (agmwBank (mkHM c sS iv f) i).bits id := by simp [agmwBank, HComMulState.setBankBit, hne]

private theorem mkHM_set_bit_self {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} (i : Fin 2) (id : ℕ) (b : Bool) :
    (agmwBank ((mkHM c sS iv f).setBankBit i id b) i).bits id = some b := by
  simp [agmwBank, HComMulState.setBankBit]

private theorem inv_acc_xor {c : ℕ} {C : Finset (Fin 2)} {sI : AGMWIdealState}
    (hI : Inv c C sI) (f : ℕ → Bool) :
    ∀ w v, sI.2.wires w = some v →
      ((bhAcc c sI.1.party sI.2.inputVal f w).1 ^^
        (bhAcc c sI.1.party sI.2.inputVal f w).2) = v := by
  obtain ⟨depth, _, hd⟩ := hI.dag
  suffices ∀ n w v, depth w = n → sI.2.wires w = some v →
      ((bhAcc c sI.1.party sI.2.inputVal f w).1 ^^
        (bhAcc c sI.1.party sI.2.inputVal f w).2) = v from fun w v => this _ w v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w v rfl hv
    have hr : (sI.1.party 0).ready w = true := (hI.f_ready 0 w).trans (by simp [hv])
    obtain ⟨op, v', hc0, hc1, hv', hev⟩ := hI.f_ready_eval w hr
    rw [hv] at hv'
    cases hv'
    have hro : readyOp sI.1.party w = some op := by simp [readyOp, hr, hc0]
    have hdep : ∀ u ∈ op.deps, ∀ vu, sI.2.wires u = some vu →
        ((bhAcc c sI.1.party sI.2.inputVal f u).1 ^^
          (bhAcc c sI.1.party sI.2.inputVal f u).2) = vu := fun u hu vu hvu =>
      ih (depth u) (hd w op hro u hu) u vu rfl hvu
    have hsc0 := (hI.p_ready_lt 0 w hr).2
    have hsc1 := (hI.p_ready_lt 1 w ((hI.ready_eq 1 w).trans hr)).2
    set a := bhAcc c sI.1.party sI.2.inputVal f
    change (agmwPickShare 0 (a w) ^^ agmwPickShare 1 (a w)) = v
    rw [← hI.share_of_ready f 0 hr, ← hI.share_of_ready f 1 hr]
    simp only [bhShare, hsc0, hsc1, hc0, hc1, ↓reduceIte]
    rcases op with owner | (b | w₁ | ⟨w₁, w₂⟩ | ⟨w₁, w₂⟩)
    · simp only [AuthGMWState.evalWireOp] at hev
      fin_cases owner <;> simp_all [evalShareI, agmwAsAnd, agmwLocalShare]
    · simp only [AuthGMWState.evalWireOp, Option.some.injEq] at hev
      simp [evalShareI, agmwAsAnd, agmwLocalShare, hev]
    · simp only [AuthGMWState.evalWireOp, Option.map_eq_some_iff] at hev
      obtain ⟨v₁, hv₁, rfl⟩ := hev
      have hx₁ := hdep w₁ (by simp [AuthGMWWireOp.deps]) v₁ hv₁
      simp only [evalShareI, agmwAsAnd, agmwLocalShare, agmwPickShare, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ← hx₁]
      cases (a w₁).1 <;> cases (a w₁).2 <;> rfl
    · rcases h₁ : sI.2.wires w₁ with _ | v₁ <;> rcases h₂ : sI.2.wires w₂ with _ | v₂ <;>
        simp only [AuthGMWState.evalWireOp, h₁, h₂, Option.some.injEq, reduceCtorEq] at hev
      have hx₁ := hdep w₁ (by simp [AuthGMWWireOp.deps]) v₁ h₁
      have hx₂ := hdep w₂ (by simp [AuthGMWWireOp.deps]) v₂ h₂
      simp only [evalShareI, agmwAsAnd, agmwLocalShare, agmwPickShare, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ← hx₁, ← hx₂, ← hev]
      cases (a w₁).1 <;> cases (a w₁).2 <;> cases (a w₂).1 <;> cases (a w₂).2 <;> rfl
    · rcases h₁ : sI.2.wires w₁ with _ | v₁ <;> rcases h₂ : sI.2.wires w₂ with _ | v₂ <;>
        simp only [AuthGMWState.evalWireOp, h₁, h₂, Option.some.injEq, reduceCtorEq] at hev
      have hx₁ := hdep w₁ (by simp [AuthGMWWireOp.deps]) v₁ h₁
      have hx₂ := hdep w₂ (by simp [AuthGMWWireOp.deps]) v₂ h₂
      simp only [evalShareI, agmwAsAnd, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ← hx₁, ← hx₂, ← hev]
      exact agmw_and_share_xor _ _ _ _ _ _ _ _
        (by cases f (agmwMulAB w) <;> cases ((a w₁).1 && (a w₂).2) <;> rfl)
        (by cases f (agmwMulBA w) <;> cases ((a w₂).1 && (a w₁).2) <;> rfl)

/-! ### Party-port input step -/

private theorem party_inVal_some {sF : AuthGMWState 2} (i : Fin 2) (x : AuthGMWInput 2)
    (h : ∀ k w, sF.wireCmd w k = some (.input k) → (sF.inputVal w k).isSome = true) :
    ∀ k w, (sF.onInput i x).2.wireCmd w k = some (.input k) →
      ((sF.onInput i x).2.inputVal w k).isSome = true := by
  intro k w hc
  cases x with
  | commitInput w₀ owner b =>
    dsimp only [AuthGMWState.onInput] at hc ⊢
    by_cases hg : w₀ < sF.cap ∧ (sF.wireCmd w₀ i).isNone = true
    · simp only [ite_eq_left hg] at hc ⊢
      by_cases hwk : w = w₀ ∧ k = i
      · rcases hwk with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Option.some.injEq, AuthGMWWireOp.input.injEq] at hc
        subst hc
        simp
      · simp only [ite_eq_right hwk] at hc
        rcases eq_or_ne i owner with rfl | ho <;> [simpa [hwk] using h k w hc; simp [ho, h k w hc]]
    · simp only [ite_eq_right hg] at hc ⊢
      exact h k w hc
  | gate w₀ g =>
    dsimp only [AuthGMWState.onInput] at hc ⊢
    by_cases hg : w₀ < sF.cap ∧ g.inBounds sF.cap = true ∧ (sF.wireCmd w₀ i).isNone = true
    · simp only [ite_eq_left hg] at hc ⊢
      by_cases hwk : w = w₀ ∧ k = i
      · simp [hwk] at hc
      · exact h k w (by simpa [hwk] using hc)
    · simp only [ite_eq_right hg] at hc ⊢
      exact h k w hc
  | openTo _ _ | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput] at hc ⊢
    split_ifs at hc ⊢ <;> exact h k w hc

private theorem party_onInput_eq {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (i : Fin 2) (x : AuthGMWInput 2)
    (f : ℕ → Bool)
    (hsh : ∀ k, bhShare c sS.party (sF.onInput i x).2.inputVal f k =
      bhShare c sS.party sF.inputVal f k) :
    ((mkParty c sS.party sF f i).onInput c i x).1 = (sF.onInput i x).1 ∧
      Function.update (mkParty c sS.party sF f) i ((mkParty c sS.party sF f i).onInput c i x).2 =
        mkParty c sS.party (sF.onInput i x).2 f := by
  obtain ⟨_, hwires, hopened, _, hcmd_ne, hiv_ne, hov_ne, _, _⟩ :=
    AuthGMWState.onInput_frame i x sF
  suffices hself : ((mkParty c sS.party sF f i).onInput c i x).1 = (sF.onInput i x).1 ∧
      ((mkParty c sS.party sF f i).onInput c i x).2 =
        mkParty c sS.party (sF.onInput i x).2 f i by
    refine ⟨hself.1, funext fun k => ?_⟩
    by_cases hk : k = i
    · simp [hk, hself.2]
    · rw [Function.update_of_ne hk]
      exact AGMWPartyState.ext (funext fun w => (hcmd_ne w k hk).symm)
        (funext fun w => (hiv_ne w k hk).symm)
        (funext fun w => funext fun r => (hov_ne w r k hk).symm) rfl rfl rfl (hsh k).symm
        rfl rfl rfl (funext fun w => by simp only [mkParty, hopened, hwires]) rfl
  have hshi := (hsh i).symm
  cases x with
  | commitInput w owner b =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty] at hshi ⊢
    rw [hI.f_cap] at hshi ⊢
    by_cases hg : w < c ∧ (sF.wireCmd w i).isNone = true
    · simp only [ite_eq_left hg] at hshi ⊢
      exact ⟨trivial, AGMWPartyState.ext (funext fun w' => by by_cases h : w' = w <;> simp [h])
        (funext fun w' => by by_cases ho : i = owner <;> by_cases h : w' = w <;> simp [ho, h])
        rfl rfl rfl rfl hshi rfl rfl rfl rfl rfl⟩
    · simp only [ite_eq_right hg]
      exact ⟨trivial, trivial⟩
  | gate w g =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap]
    by_cases hg : w < c ∧ g.inBounds c = true ∧ (sF.wireCmd w i).isNone = true
    · simp only [ite_eq_left hg]
      exact ⟨trivial, AGMWPartyState.ext (funext fun w' => by by_cases h : w' = w <;> simp [h])
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · simp only [ite_eq_right hg]
      exact ⟨trivial, trivial⟩
  | openTo w r =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap]
    by_cases hg : w < c
    · simp only [ite_eq_left hg]
      refine ⟨trivial, AGMWPartyState.ext rfl rfl (funext fun w' => funext fun r' => ?_)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
      by_cases hwr : w' = w ∧ r' = r
      · rcases hwr with ⟨rfl, rfl⟩
        simp [agmwUpd2_self]
      · simp [agmwUpd2_of_ne _ _ hwr, hwr]
    · simp only [ite_eq_right hg]
      exact ⟨trivial, trivial⟩
  | queryWire w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap, hI.f_ready i w, hI.f_aborted i]
    split_ifs <;> exact ⟨rfl, rfl⟩
  | queryOpen w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap, hI.f_aborted i]
    have hws : sF.opened w i = true → (sF.wires w).isSome = true := hI.f_opened_wire i w
    by_cases ho : sF.opened w i = true <;> by_cases hw : w < c <;>
      by_cases ha : sF.aborted = true <;> simp [ho, hw, ha, hws]

private theorem step_party {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (x : AuthGMWInput 2) : StepOK cap κ C (.inl (i, x)) (sS, sF) := by
  set c := cap κ
  set sF' := (sF.onInput i x).2
  have hsame_iv : ∀ k w, (sS.party k).started w = true → sF'.inputVal w k = sF.inputVal w k := by
    intro k w hst
    cases x with
    | commitInput w₀ owner b =>
      dsimp only [sF', AuthGMWState.onInput]
      by_cases hg : w₀ < sF.cap ∧ sF.wireCmd w₀ i = none
      · rw [ite_eq_left ⟨hg.1, Option.isNone_iff_eq_none.mpr hg.2⟩]
        by_cases hw : w = w₀ ∧ k = i
        · obtain ⟨_, _, hc, _⟩ := hI.p_started_cmd k w hst
          dsimp only at hc
          rw [← hw.1, ← hw.2, hc] at hg
          cases hg.2
        · rcases eq_or_ne i owner with rfl | ho <;> [simp [hw]; simp [ho]]
      · rw [ite_eq_right (mt (fun ⟨h1, h2⟩ => ⟨h1, Option.isNone_iff_eq_none.mp h2⟩) hg)]
    | gate _ _ | openTo _ _ | queryWire _ | queryOpen _ =>
      dsimp only [sF', AuthGMWState.onInput]
      split_ifs <;> rfl
  have hacc : ∀ f, bhAcc c sS.party sF'.inputVal f = bhAcc c sS.party sF.inputVal f := fun f =>
    funext fun w => readySharesFuel_congr rfl (fun w' k hro => by
      rw [hI.readyOp_isSome] at hro
      exact hsame_iv k w' (hI.p_shCom_started k w'
        (hI.p_ready_lt k w' ((hI.ready_eq k w').trans hro)).2)) (fun _ _ _ _ => ⟨rfl, rfl⟩) c w
  have hsh : ∀ f k, bhShare c sS.party sF'.inputVal f k = bhShare c sS.party sF.inputVal f k :=
    fun f k => funext fun w => by
      dsimp only [bhShare]
      rw [hacc f]
      by_cases hsc : (sS.party k).shareCommitted w = true
      · simp only [ite_eq_left hsc]
        rcases (sS.party k).wireCmd w with _ | _ <;>
          [rfl; exact evalShareI_congr (hsame_iv k w (hI.p_shCom_started k w hsc))
            (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)]
      · simp only [ite_eq_right hsc]
  obtain ⟨hcap, hwires, hopened, hab, _, _, _, _, hcmd_mono⟩ := AuthGMWState.onInput_frame i x sF
  have hInv' : Inv c C (sS, sF') :=
    { hI with
      f_cap := hcap.trans hI.f_cap
      f_inVal_some := party_inVal_some i x hI.f_inVal_some
      f_ready := fun k w => hwires.symm ▸ hI.f_ready k w
      f_opened := fun k w => hopened.symm ▸ hI.f_opened k w
      f_opened_wire := fun k w ho => hwires.symm ▸ hI.f_opened_wire k w (hopened ▸ ho)
      f_aborted := fun k => hab.symm ▸ hI.f_aborted k
      f_ready_eval := fun w hr => by
        obtain ⟨op, v, c0, c1, hv, hev⟩ := hI.f_ready_eval w hr
        refine ⟨op, v, c0, c1, hwires ▸ hv, (evalWireOp_congr (fun k => hsame_iv k w
          (hI.p_shCom_started k w (hI.p_ready_lt k w ((hI.ready_eq k w).trans hr)).2))
          (fun u _ => congrFun hwires u)).trans hev⟩
      p_started_cmd := fun k w hs =>
        let ⟨op, hc, hfc, hd⟩ := hI.p_started_cmd k w hs
        ⟨op, hc, hcmd_mono w k op hfc, hd⟩
      p_openStarted := fun k w r ho => by
        obtain ⟨hr, hov, hz⟩ := hI.p_openStarted k w r ho
        dsimp only at hov
        refine ⟨hr, ?_, hz⟩
        cases x <;> dsimp only [sF', AuthGMWState.onInput] <;> split_ifs <;> simp [hov] }
  refine stepOK_det (sI' := (sS, sF')) (r := (sF.onInput i x).1)
    ((closeEval_authGMW2Ideal_party cap κ C i x sS sF).trans (by rw [ite_eq_right hi]))
    (fun ω => (closeEval_authGMW2Real_party cap κ C i x _ _).trans ?_) hInv'
  obtain ⟨ho, hp⟩ := party_onInput_eq hI i x (coinAt ω) (hsh (coinAt ω))
  have hhm := hI.mkHM_congr_party (coinAt ω) rfl (fun u _ => congrFun (hacc _) u)
    (fun k w _ => congrFun (hsh _ k) w) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [ite_eq_right hi]
  dsimp only [mkReal]
  rw [ho, hp, hhm]

/-! ### Outer-network steps: `initZero`, `startWire`, `finishAndShare`, `finalizeWire` -/

private theorem step_initZero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF)) :
    StepOK cap κ C (.inr (.inr (.inl (.initZero i)))) (sS, sF) := by
  set c := cap κ
  cases hz : (sS.party i).zeroCommitted with
  | true =>
    exact stepOK_net_det (by simp [agmwSimNet, hi, hz, agmwSimRun_pure])
      (fun _ => by simp [agmwRealNetStep, hi, mkParty, hz, mkReal]) hI
  | false =>
    have hlt : agmwSlotZero < (agmwBank sS.hm i).cap := (hI.hm_cap i) ▸ agmwSlotZero_lt c
    have hn := opt_none_of_isSome_false (by rw [hI.b_zero, hz])
    have hS1 : agmwSimCommit i agmwSlotZero sS.hm = sS.hm.setBankBit i agmwSlotZero false :=
      agmw_stepInput_commit_eq hlt hn
    let p' := { sS.party i with zeroCommitted := true }
    let pt' := Function.update sS.party i p'
    let hm' := sS.hm.setBankBit i agmwSlotZero false
    have hInv' : Inv c C (⟨pt', hm'⟩, sF) :=
      inv_same_wire_upd hI
        (hcap := fun k => (bank_cap_set ..).trans (hI.hm_cap k))
        (hbf := bank_bits_false_set hI.hm_bits_false i _)
        (hp_os := fun k w r ho => by
          obtain ⟨a, b, d⟩ := hI.p_openStarted k w r
            (agmw_upd_pt sS.party i p' AGMWPartyState.openStarted rfl k ▸ ho)
          refine ⟨a, b, ?_⟩
          by_cases hk : k = i <;> [simp [p', hk]; simpa [pt', hk] using d])
        (hp_sent := fun k w r ho => (agmw_upd_pt sS.party i p' AGMWPartyState.openStarted
          rfl k).symm ▸ hI.p_openSent k w r (agmw_upd_pt sS.party i p' AGMWPartyState.openSent
            rfl k ▸ ho))
        (hp_ol := fun k w r => by
          rw [bank_opened_set, agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k,
            hI.p_openLin])
        (hb_occ := slotOcc_setBit hI.b_occ (fun _ => rfl) (fun _ => rfl)
          (fun k => by by_cases hk : k = i <;> simp [p', hk])
          (fun k _ => (agmw_upd_pt sS.party i p' AGMWPartyState.shareCommitted rfl k).symm ▸
            by simp [slot_zero_ne_share.symm])
          (fun k w' => (agmw_upd_pt sS.party i p' (fun p => isStartedAnd p w') rfl k).symm ▸
            by simp [slot_zero_ne_locAnd.symm])
          mulOutSlot_ne_zero)
        (hm_req := fun k m =>
          (agmw_upd_pt sS.party i p' (fun p => mulReq p m) rfl k).symm ▸ hI.m_req k m)
        (hm_sr := hI.m_shares_req)
    refine stepOK_net_det (sS' := ⟨pt', hm'⟩) (sF' := sF)
      (by simp [agmwSimNet, hi, hz, hS1, agmwSimRun_pure, pt', p', hm']) (fun ω => ?_) hInv'
    set f := coinAt ω
    obtain ⟨hsh, hhmP⟩ := mkHM_congr_upd c sS.party i p' sS.hm sF.inputVal f rfl rfl rfl rfl
    have hnR : (agmwBank (mkHM c sS sF.inputVal f) i).bits agmwSlotZero = none :=
      (mkHM_bits ..).trans (by simp [hn])
    simp only [show cap κ = c from rfl, agmwRealNetStep, ite_eq_right hi,
      show (mkParty c sS.party sF f i).zeroCommitted = false from hz,
      Bool.not_false, ↓reduceIte, mkReal]
    rw [agmw_stepInput_commit_eq (hm := mkHM c sS sF.inputVal f) hlt hnR, ← hhmP,
      mkHM_setBankBit (sS := ⟨pt', sS.hm⟩) (bhSlotBit_zero ..)]
    exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm) rfl

private theorem startWire_and_real {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w w₁ w₂ : ℕ} (hw : w < c) (hns : (sS.party i).started w = false)
    (hr1 : (sS.party 0).ready w₁ = true) (hr2 : (sS.party 0).ready w₂ = true)
    (ω : Coins c) :
    let op : AuthGMWWireOp 2 := .gate (.and w₁ w₂)
    agmwRealStartWireBody i w op (mkParty c sS.party sF (coinAt ω))
      (mkHM c sS sF.inputVal (coinAt ω)) = mkReal c (agmwSimStartWireBody i w op sS, sF) ω := by
  set op : AuthGMWWireOp 2 := .gate (.and w₁ w₂)
  set f := coinAt ω
  set iv := sF.inputVal
  have hnsc := hI.not_shCom_of_not_started hns
  have hnr0 := hI.not_ready0_of_not_shCom hnsc
  have hsc1 := (hI.p_ready_lt i w₁ ((hI.ready_eq i w₁).trans hr1)).2
  have hsc2 := (hI.p_ready_lt i w₂ ((hI.ready_eq i w₂).trans hr2)).2
  dsimp only at hnsc hnr0 hsc1 hsc2
  have hltL : agmwSlotLocAnd w < (agmwBank sS.hm i).cap := (hI.hm_cap i) ▸ agmwSlotLocAnd_lt hw
  have hnL : (agmwBank sS.hm i).bits (agmwSlotLocAnd w) = none :=
    opt_none_of_isSome_false ((hI.b_locAnd i w).trans (by simp [isStartedAnd, hns]))
  have hS1 : agmwSimCommit i (agmwSlotLocAnd w) sS.hm =
      sS.hm.setBankBit i (agmwSlotLocAnd w) false := agmw_stepInput_commit_eq hltL hnL
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true }
  let pt' := Function.update sS.party i p'
  let hm1 := sS.hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
  let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p') hnr0 hnsc rfl
    (fun _ h => by simp [p', h])
    (fun w' hs => by
      simp [p', show w' ≠ w from fun e => Bool.noConfusion (hns.symm.trans (e ▸ hs))])
    (fun _ _ => rfl) rfl f
  have hsh : ∀ k, bhShare c pt' iv f k = bhShare c sS.party iv f k := fun k => funext fun w' =>
    if hw' : k = i ∧ w' = w then hw'.1 ▸ hw'.2 ▸ by simp [bhShare, pt', p', hnsc]
    else hsh_ne k w' hw'
  set shL := bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂
  have hbitL : bhSlotBit c ⟨pt', sS.hm⟩ iv f i (agmwSlotLocAnd w) = shL := by
    simp only [bhSlotBit_locAnd, pt', p', Function.update_self, op, shL]
    dsimp only [iv]
    rw [hacc, hI.share_of_ready f i hr1, hI.share_of_ready f i hr2]
  have hnLR : (agmwBank (mkHM c sS iv f) i).bits (agmwSlotLocAnd w) = none :=
    (mkHM_bits ..).trans (by simp [hnL])
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotLocAnd w) shL = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit hbitL
  have hand : bitsAndHolds (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits
      (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) = true := by
    rw [← hR1, bitsAndHolds, mkHM_set_bit_ne slot_share_ne_locAnd,
      mkHM_set_bit_ne slot_share_ne_locAnd, mkHM_set_bit_self, mkHM_bits, mkHM_bits,
      hI.b_share, hI.b_share, hsc1, hsc2, bhSlotBit_share, bhSlotBit_share]
    simp [shL]
  have hout2 : ∀ m, (sS.hm.mulSlots m).shares = none →
      ∀ k, (agmwBank hm2 k).bits (mulOutSlot m) = none := fun m hsn k => by
    rw [agmw_bank_simProveAnd]
    by_cases hk : k = i <;>
      simpa [hm1, agmwBank, HComMulState.setBankBit, hk, mulOutSlot_ne_locAnd] using
        hI.out_none_of_shares_none hsn k
  have hshAB : (sS.hm.mulSlots (agmwMulAB w)).shares = none :=
    hI.shares_none_of_req_none ((hI.m_req_ab i w).trans (by simp [hns]))
  have hshBA : (sS.hm.mulSlots (agmwMulBA w)).shares = none :=
    hI.shares_none_of_req_none ((hI.m_req_ba i w).trans (by simp [hns]))
  have hR3 := mkHM_reqMul (c := c) (sS := ⟨pt', hm2⟩) (iv := iv) (f := f) (i := i)
    (mId := agmwMulAB w) (sp := agmwSpecAB w w₁ w₂)
    (agmw_mul_simProveAnd hm1 i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) ▸ hshAB)
    (hout2 _ hshAB)
  have hR4 := mkHM_reqMul (c := c) (sS := ⟨pt', hm3⟩) (iv := iv) (f := f) (i := i)
    (mId := agmwMulBA w) (sp := agmwSpecBA w w₁ w₂)
    (by
      dsimp only [hm3, HComMulState.stepInput]
      split <;> simp [HComMulState.setMul, mulAB_ne_ba.symm, hm2, agmw_mul_simProveAnd, hm1,
        HComMulState.setBankBit, hshBA])
    (fun k => by
      dsimp only [hm3, HComMulState.stepInput]
      split <;> exact hout2 _ hshBA k)
  have hR2 : ((mkHM c ⟨pt', hm1⟩ iv f).stepInput i
        (.proveAnd (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w))).2 =
      agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w)
        (mkHM c ⟨pt', hm1⟩ iv f) := by
    simp only [agmwBank] at hand
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HComAndState.andHolds, agmwSimProveAnd]
    simp only [hand, Bool.and_true, decide_eq_true_eq]
    split_ifs <;> rfl
  dsimp only [agmwRealStartWireBody, agmwSimStartWireBody, op, agmwAsAnd, mkReal]
  rw [show (mkParty c sS.party sF f i).share = bhShare c sS.party iv f i from rfl,
    agmw_stepInput_commit_eq (hm := mkHM c sS iv f) (b := shL) hltL hnLR, hR1,
    hR2, mkHM_simProveAnd, hS1]
  exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm)
    ((congrArg (fun x : HComMulState =>
      (x.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2) hR3).trans hR4)

private theorem startWire_and_inv {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w w₁ w₂ : ℕ} (hw : w < c) (hns : (sS.party i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).deps, (sS.party 0).ready u = true)
    (hcmd : sF.wireCmd w i = some (.gate (.and w₁ w₂))) :
    Inv c C (agmwSimStartWireBody i w (.gate (.and w₁ w₂)) sS, sF) := by
  set op : AuthGMWWireOp 2 := .gate (.and w₁ w₂)
  have hw1 := (hI.p_ready_lt 0 w₁ (hdeps w₁ (by simp [op, AuthGMWWireOp.deps]))).1
  have hw2 := (hI.p_ready_lt 0 w₂ (hdeps w₂ (by simp [op, AuthGMWWireOp.deps]))).1
  have hnsc := hI.not_shCom_of_not_started hns
  have hnr0 := hI.not_ready0_of_not_shCom hnsc
  dsimp only at hnsc hnr0
  have hS1 : agmwSimCommit i (agmwSlotLocAnd w) sS.hm =
      sS.hm.setBankBit i (agmwSlotLocAnd w) false :=
    agmw_stepInput_commit_eq ((hI.hm_cap i) ▸ agmwSlotLocAnd_lt hw)
      (opt_none_of_isSome_false ((hI.b_locAnd i w).trans (by simp [isStartedAnd, hns])))
  let hm1 := sS.hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
  have hcap2 : hm2.cap = 6 * c + 1 := by
    dsimp only [hm2, agmwSimProveAnd]
    split <;> exact (bank_cap_set (hm := sS.hm) i 0 (agmwSlotLocAnd w) false).trans (hI.hm_cap 0)
  have hm2_mul : hm2.mulSlots = sS.hm.mulSlots := agmw_mul_simProveAnd ..
  have hrAB : (sS.hm.mulSlots (agmwMulAB w)).req i = none :=
    (hI.m_req_ab i w).trans (by simp [hns])
  have hrBA : (sS.hm.mulSlots (agmwMulBA w)).req i = none :=
    (hI.m_req_ba i w).trans (by simp [hns])
  let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
  have hhm3 : hm3 = hm2.setMul (agmwMulAB w) { hm2.mulSlots (agmwMulAB w) with
      req := Function.update (hm2.mulSlots (agmwMulAB w)).req i (some (agmwSpecAB w w₁ w₂)) } :=
    agmw_stepInput_reqMul_eq (hm := hm2) (hcap2 ▸ agmwMulAB_lt hw)
      (hcap2 ▸ agmwSpecAB_inBounds hw hw1 hw2) (hm2_mul ▸ hrAB)
  let hm4 := (hm3.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2
  have hhm4 : hm4 = hm3.setMul (agmwMulBA w) { hm3.mulSlots (agmwMulBA w) with
      req := Function.update (hm3.mulSlots (agmwMulBA w)).req i (some (agmwSpecBA w w₁ w₂)) } :=
    agmw_stepInput_reqMul_eq (hm := hm3) (hhm3 ▸ hcap2 ▸ agmwMulBA_lt hw)
      (hhm3 ▸ hcap2 ▸ agmwSpecBA_inBounds hw hw1 hw2)
      (by simp [hhm3, HComMulState.setMul, mulAB_ne_ba.symm, hm2_mul, hrBA])
  have hbk4 : ∀ k, agmwBank hm4 k = agmwBank hm1 k := fun k =>
    hhm4 ▸ hhm3 ▸ agmw_bank_simProveAnd ..
  have hm4_slots : (∀ m, (hm4.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (hm4.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (hm4.mulSlots m).delivered = (sS.hm.mulSlots m).delivered) ∧
      (∀ k m, (hm4.mulSlots m).req k =
        if m = agmwMulBA w ∧ k = i then some (agmwSpecBA w w₁ w₂)
        else if m = agmwMulAB w ∧ k = i then some (agmwSpecAB w w₁ w₂)
        else (sS.hm.mulSlots m).req k) := by
    refine ⟨fun m => ?_, fun k m => ?_⟩ <;> rw [hhm4, hhm3]
    · by_cases h1 : m = agmwMulBA w <;> by_cases h2 : m = agmwMulAB w <;>
        simp [HComMulState.setMul, h1, h2, mulAB_ne_ba, mulAB_ne_ba.symm, hm2_mul]
    · by_cases h1 : m = agmwMulBA w <;> by_cases h2 : m = agmwMulAB w <;> by_cases hk : k = i <;>
        simp [HComMulState.setMul, h1, h2, hk, mulAB_ne_ba, mulAB_ne_ba.symm, hm2_mul]
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true }
  simp only [agmwSimStartWireBody, op, agmwAsAnd, hS1]
  change Inv c C (⟨Function.update sS.party i p', hm4⟩, sF)
  refine hI.of_upd_wire hnr0
    (by
      rw [hhm4, hhm3]
      dsimp only [hm2, agmwSimProveAnd]
      split <;> rfl)
    (fun k => (hbk4 k).symm ▸ (bank_cap_set ..).trans (hI.hm_cap k))
    (fun k id b hb => bank_bits_false_set hI.hm_bits_false i _ k id b (hbk4 k ▸ hb))
    (fun k _ _ => congrFun ((hbk4 k).symm ▸ bank_opened_set sS.hm i k (agmwSlotLocAnd w) false) _)
    hm4_slots.1 rfl rfl rfl rfl rfl rfl
    (fun _ h => Function.update_of_ne h _ _) (fun _ h => Function.update_of_ne h _ _)
    (fun _ _ => rfl) (fun _ => by simp [p']) (fun _ => ⟨op, by simp [p'], hcmd, hdeps⟩)
    (fun hs => by simp [p', hnsc] at hs)
    (slotOcc_setBit hI.b_occ (fun k => congrArg HComState.bits (hbk4 k))
      (fun m => (hm4_slots.1 m).2.1)
      (fun k => (agmw_upd_pt sS.party i p' AGMWPartyState.zeroCommitted rfl k).symm ▸
        by simp [slot_zero_ne_locAnd])
      (fun k w' => (agmw_upd_pt sS.party i p' AGMWPartyState.shareCommitted rfl k).symm ▸
        by simp [slot_share_ne_locAnd])
      (fun k w' => by
        by_cases hk : k = i
        · by_cases hw' : w' = w <;>
            [simp [p', op, hk, hw', isStartedAnd, agmwAsAnd];
             simp [p', op, hk, hw', slotLocAnd_ne hw', isStartedAnd, agmwAsAnd]]
        · simp [p', hk, isStartedAnd, agmwAsAnd])
      (fun m => mulOutSlot_ne_locAnd m w))
    (m_req_of_mulCases
      (fun k w' => by
        rw [hm4_slots.2 k, mulReq_ab, hI.m_req_ab k w']
        by_cases hk : k = i
        · by_cases hw' : w' = w <;>
            [simp [mulAB_ne_ba, p', op, agmwAsAnd, hk, hw'];
             simp [mulAB_ne_ba, mulAB_ne hw', p', hw', hk]]
        · simp [mulAB_ne_ba, p', hk])
      (fun k w' => by
        rw [hm4_slots.2 k, mulReq_ba, hI.m_req_ba k w']
        by_cases hk : k = i
        · by_cases hw' : w' = w <;>
            [simp [p', op, agmwAsAnd, hk, hw'];
             simp [mulAB_ne_ba.symm, mulBA_ne hw', p', hw', hk]]
        · simp [mulAB_ne_ba.symm, p', hk])
      (fun k w' r => by
        rw [hm4_slots.2 k, mulReq_pad, agmw_upd_pt sS.party i p' AGMWPartyState.openStarted rfl k,
          hI.m_req_pad k w' r]
        simp [mulBA_ne_pad.symm, mulAB_ne_pad.symm]))
    (fun m hs => by
      have h1 : m ≠ agmwMulBA w := fun e => by cases (e ▸ hI.shares_none_of_req_none hrBA) ▸ hs
      have h2 : m ≠ agmwMulAB w := fun e => by cases (e ▸ hI.shares_none_of_req_none hrAB) ▸ hs
      simpa [hm4_slots.2, h1, h2] using hI.m_shares_req m hs)

private theorem startWire_lin_real {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w : ℕ} {op : AuthGMWWireOp 2} (hw : w < c) (hns : (sS.party i).started w = false)
    (hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true) (hnoAnd : agmwAsAnd op = none)
    (ω : Coins c) :
    agmwRealStartWireBody i w op (mkParty c sS.party sF (coinAt ω))
      (mkHM c sS sF.inputVal (coinAt ω)) = mkReal c (agmwSimStartWireBody i w op sS, sF) ω := by
  set f := coinAt ω
  set iv := sF.inputVal
  have hnsc := hI.not_shCom_of_not_started hns
  have hnr0 := hI.not_ready0_of_not_shCom hnsc
  have hltS : agmwSlotShare w < (agmwBank sS.hm i).cap := (hI.hm_cap i) ▸ agmwSlotShare_lt hw
  have hnS := opt_none_of_isSome_false (by rw [hI.b_share, hnsc])
  have hS1 : agmwSimCommit i (agmwSlotShare w) sS.hm = sS.hm.setBankBit i (agmwSlotShare w) false :=
    agmw_stepInput_commit_eq hltS hnS
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true
    shareCommitted := Function.update (sS.party i).shareCommitted w true }
  let pt' := Function.update sS.party i p'
  let hm1 := sS.hm.setBankBit i (agmwSlotShare w) false
  set sh := agmwLocalShare i (fun u => iv u i) (bhShare c sS.party iv f i) w op
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p') hnr0 hnsc rfl
    (fun _ h => by simp [p', h])
    (fun w' hs => by
      simp [p', show w' ≠ w from fun e => Bool.noConfusion (hns.symm.trans (e ▸ hs))])
    (fun _ h => by simp [p', h]) rfl f
  have hacc' : bhAcc c pt' iv f = bhAcc c sS.party iv f := hacc
  have hsh_w : bhShare c pt' iv f i w = sh := by
    simp only [bhShare, pt', p', Function.update_self, ↓reduceIte, hacc', evalShareI, hnoAnd, sh]
    have hsd : ∀ u ∈ op.deps, agmwPickShare i (bhAcc c sS.party iv f u) =
        bhShare c sS.party iv f i u := fun u hu => (hI.share_of_ready f i (hdeps u hu)).symm
    cases op with
    | input _ => rfl
    | gate g => cases g with
      | const _ | and _ _ => rfl
      | not w₁ => simp [agmwLocalShare, hsd w₁ (by simp [AuthGMWWireOp.deps])]
      | xor w₁ w₂ =>
        simp [agmwLocalShare, hsd w₁ (by simp [AuthGMWWireOp.deps]),
          hsd w₂ (by simp [AuthGMWWireOp.deps])]
  have hnSR : (agmwBank (mkHM c sS iv f) i).bits (agmwSlotShare w) = none :=
    (mkHM_bits ..).trans (by simp [hnS])
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotShare w) sh = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit ((bhSlotBit_share ..).trans hsh_w)
  have hbw : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare w) = some sh :=
    hR1 ▸ mkHM_set_bit_self i (agmwSlotShare w) sh
  have hbd : ∀ u ∈ op.deps,
      (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare u) =
        some (bhShare c sS.party iv f i u) := fun u hu => by
    have hshne : agmwSlotShare u ≠ agmwSlotShare w :=
      slotShare_ne fun e => Bool.noConfusion (hnr0.symm.trans (e ▸ hdeps u hu))
    have hscu := (hI.p_ready_lt i u ((hI.ready_eq i u).trans (hdeps u hu))).2
    rw [← hR1, mkHM_set_bit_ne hshne, mkHM_bits, hI.b_share, hscu, bhSlotBit_share]
    rfl
  simp only [agmwRealStartWireBody, agmwSimStartWireBody, mkReal, hnoAnd]
  rw [show agmwLocalShare i (mkParty c sS.party sF f i).inputVal
      (mkParty c sS.party sF f i).share w op = sh from rfl,
    agmw_stepInput_commit_eq (hm := mkHM c sS iv f) hltS hnSR, hR1, hS1]
  refine Prod.ext (mkParty_upd (fun k hk => funext fun w' => hsh_ne k w' fun e => hk e.1)
    (bhShare_update_pt hsh_ne hsh_w)) ?_
  · rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩
    · rfl
    · have hall : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).allCommitted ids = true := by
        rw [HComState.allCommitted, List.all_eq_true]
        intro id hid
        rcases agmwGateOpen_mem hgo id hid with rfl | ⟨u, hu, rfl⟩ <;>
          [simp [hbw]; simp [hbd u hu]]
      dsimp only
      rw [agmw_stepInput_openLin_eq hall, agmwGateOpen_xorBits hgo hbw hbd]
      exact mkHM_setOpened_ne fun _ _ => agmwGateOpen_ne_linOpen hgo

private theorem startWire_lin_inv {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w : ℕ} {op : AuthGMWWireOp 2} (hw : w < c) (hns : (sS.party i).started w = false)
    (hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true)
    (hcmd : sF.wireCmd w i = some op) (hnoAnd : agmwAsAnd op = none) :
    Inv c C (agmwSimStartWireBody i w op sS, sF) := by
  have hnsc := hI.not_shCom_of_not_started hns
  have hnr0 := hI.not_ready0_of_not_shCom hnsc
  have hS1 : agmwSimCommit i (agmwSlotShare w) sS.hm =
      sS.hm.setBankBit i (agmwSlotShare w) false :=
    agmw_stepInput_commit_eq ((hI.hm_cap i) ▸ agmwSlotShare_lt hw)
      (opt_none_of_isSome_false (by rw [hI.b_share, hnsc]))
  let hm1 := sS.hm.setBankBit i (agmwSlotShare w) false
  let hm2 := match agmwGateOpen i w op with
    | some (ids, exp) => agmwSetBankOpened hm1 i ids exp | none => hm1
  have h2 : hm2.corrupt = sS.hm.corrupt ∧ hm2.mulSlots = sS.hm.mulSlots ∧
      (∀ k, (agmwBank hm2 k).bits = (agmwBank hm1 k).bits) ∧
      (∀ k, (agmwBank hm2 k).cap = (agmwBank hm1 k).cap) ∧
      (∀ k w' r, (agmwBank hm2 k).opened (agmwLinOpen w' r) =
        (agmwBank sS.hm k).opened (agmwLinOpen w' r)) := by
    rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩ <;> simp only [hm2, hgo]
    · exact ⟨rfl, rfl, fun _ => trivial, fun _ => trivial, fun k _ _ => by rw [bank_opened_set]⟩
    · exact ⟨rfl, rfl, fun k => bank_setOpened_bits .., fun k => bank_setOpened_cap ..,
        fun k w' r => (bank_setOpened_ne hm1 i k exp (agmwGateOpen_ne_linOpen hgo).symm).trans
          (by rw [bank_opened_set])⟩
  obtain ⟨hcor, hms, hbits, hcap, hol⟩ := h2
  simp only [agmwSimStartWireBody, hnoAnd, hS1]
  change Inv c C (⟨_, hm2⟩, sF)
  refine hI.of_upd_wire hnr0 hcor (fun k => (hcap k).trans ((bank_cap_set ..).trans (hI.hm_cap k)))
    (fun k id b hb => bank_bits_false_set hI.hm_bits_false i _ k id b (hbits k ▸ hb)) hol
    (fun _ => hms ▸ ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
    (fun _ h => by simp [h]) (fun _ h => by simp [h]) (fun _ h => by simp [h]) (fun _ => by simp)
    (fun _ => ⟨op, by simp, hcmd, hdeps⟩) (fun _ ha => by simp [hnoAnd] at ha)
    (slotOcc_setShare hI.b_occ hbits (fun m => congrArg (fun x => (x m).outCommitted) hms) rfl
      rfl fun w' => by by_cases hw' : w' = w <;> simp [isStartedAnd, hw', hnoAnd, hns])
    (m_req_of_mulCases
      (fun k w' => by
        rw [hms, hI.m_req_ab k w', mulReq_ab]
        by_cases hk : k = i <;> by_cases hw' : w' = w <;> simp [hk, hw', hnoAnd, hns])
      (fun k w' => by
        rw [hms, hI.m_req_ba k w', mulReq_ba]
        by_cases hk : k = i <;> by_cases hw' : w' = w <;> simp [hk, hw', hnoAnd, hns])
      (fun k w' r => by
        rw [hms, hI.m_req_pad k w' r, mulReq_pad]
        by_cases hk : k = i <;> simp [hk]))
    (fun m hs => hms ▸ hI.m_shares_req m hs)

private theorem step_startWire {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (w : ℕ) (op : AuthGMWWireOp 2) :
    StepOK cap κ C (.inr (.inr (.inl (.startWire i w op)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hgR : ∀ f, agmwStartWireGuard c (mkParty c sS.party sF f i) w op =
      agmwStartWireGuard c (sS.party i) w op := fun _ => rfl
  cases hg : agmwStartWireGuard c (sS.party i) w op with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, hi, hg, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, hi, hgR, hg, mkReal]) hI
  | true =>
    have hg' := hg
    simp only [agmwStartWireGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at hg'
    obtain ⟨⟨⟨hw, _⟩, hns⟩, hdeps_i⟩ := hg'
    have hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true := fun u hu =>
      (hI.ready_eq i u).symm.trans (hdeps_i u hu)
    have hib : op.inBounds c = true :=
      (AuthGMWWireOp.inBounds_iff_deps c op).mpr fun u hu => (hI.p_ready_lt 0 u (hdeps u hu)).1
    have hq : sF.onBackdoor (.queryWire w op) =
        (.wireStatus (fun k => op.inBounds c && decide (sF.wireCmd w k = some op))
          (sF.wires w).isSome sF.aborted, sF) := by
      dsimp only [AuthGMWState.onBackdoor]
      rw [hI.f_cap]
      simp [hw]
    by_cases hcmd : sF.wireCmd w i = some op
    · refine stepOK_net_det (sS' := agmwSimStartWireBody i w op sS) (sF' := sF)
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, PMF.pure_bind, hq, agmwWireVote, hib, hcmd, decide_true, Bool.and_self,
          agmwSimRun_pure]) (fun ω => ?_) ?_
      · simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg,
          show (mkParty c sS.party sF (coinAt ω) i).wireCmd w = some op from hcmd,
          decide_true, Bool.and_self, ↓reduceIte]
        rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
        · exact startWire_lin_real hI hw hns hdeps ha ω
        · rcases agmwAsAnd_eq_some_iff.mp ha with rfl
          exact startWire_and_real hI hw hns (hdeps w₁ (by simp [AuthGMWWireOp.deps]))
            (hdeps w₂ (by simp [AuthGMWWireOp.deps])) ω
      · rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
        · exact startWire_lin_inv hI hw hns hdeps hcmd ha
        · rcases agmwAsAnd_eq_some_iff.mp ha with rfl
          exact startWire_and_inv hI hw hns hdeps hcmd
    · exact stepOK_net_det (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte,
          agmwSimRun_bind, agmwSimRun_back, PMF.pure_bind, hq, agmwWireVote, hib, hcmd,
          decide_false, Bool.and_false, Bool.false_eq_true, agmwSimRun_pure])
        (fun ω => by simp [hc, agmwRealNetStep, hi, hgR, hg,
          show (mkParty c sS.party sF (coinAt ω) i).wireCmd w ≠ some op from hcmd, mkReal]) hI

private theorem finishAnd_body_real {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w w₁ w₂ : ℕ} (hw : w < c) (hst : (sS.party i).started w = true)
    (hnsc : (sS.party i).shareCommitted w = false)
    (hcmdS : (sS.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hr1 : (sS.party 0).ready w₁ = true) (hr2 : (sS.party 0).ready w₂ = true)
    (hd1 : (sS.hm.mulSlots (agmwMulAB w)).delivered i = true)
    (hd2 : (sS.hm.mulSlots (agmwMulBA w)).delivered i = true)
    (hs1 : (sS.hm.mulSlots (agmwMulAB w)).shares.isSome = true)
    (hs2 : (sS.hm.mulSlots (agmwMulBA w)).shares.isSome = true) (f : ℕ → Bool) :
    let iv := sF.inputVal
    let u1 := agmwPickShare i (bhMulShares c sS iv f (agmwMulAB w))
    let u2 := agmwPickShare i (bhMulShares c sS iv f (agmwMulBA w))
    let sh := (bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂) ^^ u1 ^^ u2
    let p' := { sS.party i with
      shareCommitted := Function.update (sS.party i).shareCommitted w true }
    let hm2 :=
      agmwSetBankOpened (sS.hm.setBankBit i (agmwSlotShare w) false) i (agmwLinAnd w) false
    (Function.update (mkParty c sS.party sF f) i
        { mkParty c sS.party sF f i with
          shareCommitted := Function.update (sS.party i).shareCommitted w true
          share := Function.update (bhShare c sS.party iv f i) w sh },
      (((mkHM c sS iv f).stepInput i (.commit (agmwSlotShare w) sh)).2.stepInput i
        (.openLin (agmwLinAnd w))).2) =
      (mkParty c (Function.update sS.party i p') sF f,
        mkHM c ⟨Function.update sS.party i p', hm2⟩ iv f) := by
  set iv := sF.inputVal
  set u1 := agmwPickShare i (bhMulShares c sS iv f (agmwMulAB w))
  set u2 := agmwPickShare i (bhMulShares c sS iv f (agmwMulBA w))
  set sh := (bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂) ^^ u1 ^^ u2
  let p' := { sS.party i with shareCommitted := Function.update (sS.party i).shareCommitted w true }
  let pt' := Function.update sS.party i p'
  let hm1 := sS.hm.setBankBit i (agmwSlotShare w) false
  have hreq0 : ∀ m sp, (sS.hm.mulSlots m).shares.isSome = true →
      (sS.hm.mulSlots m).req i = some sp →
      (sS.hm.mulSlots m).req 0 = some sp := fun m sp hs ri => by
    obtain ⟨_, r0, r1⟩ := hI.m_shares_req m hs
    fin_cases i <;> simp_all
  have hrAB := hreq0 _ (agmwSpecAB w w₁ w₂) hs1
    ((hI.m_req_ab i w).trans (by simp [hst, hcmdS, agmwAsAnd]))
  have hrBA := hreq0 _ (agmwSpecBA w w₁ w₂) hs2
    ((hI.m_req_ba i w).trans (by simp [hst, hcmdS, agmwAsAnd]))
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p')
    (hI.not_ready0_of_not_shCom hnsc) hnsc rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [p', h]) rfl f
  have hacc' : bhAcc c pt' iv f = bhAcc c sS.party iv f := hacc
  have hs1' : bhShare c sS.party iv f i w₁ = agmwPickShare i (bhAcc c sS.party iv f w₁) :=
    hI.share_of_ready f i hr1
  have hs2' : bhShare c sS.party iv f i w₂ = agmwPickShare i (bhAcc c sS.party iv f w₂) :=
    hI.share_of_ready f i hr2
  have hsh_w : bhShare c pt' iv f i w = sh := by
    dsimp only [bhShare]
    rw [hacc']
    simp only [pt', p', Function.update_self, ↓reduceIte, hcmdS, evalShareI, agmwAsAnd, sh, u1, u2,
      bhMulShares_cross c sS iv f (Or.inl (by simp [agmwMulAB])) hrAB rfl rfl,
      bhMulShares_cross c sS iv f (Or.inr (by simp [agmwMulBA])) hrBA rfl rfl, hs1', hs2']
    fin_cases i <;> simp [agmwPickShare]
  have hltS : agmwSlotShare w < (agmwBank sS.hm i).cap := (hI.hm_cap i) ▸ agmwSlotShare_lt hw
  have hnSR : (agmwBank (mkHM c sS iv f) i).bits (agmwSlotShare w) = none := by
    simp [mkHM_bits, hI.b_share, hnsc]
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotShare w) sh = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit ((bhSlotBit_share ..).trans hsh_w)
  have hbm : ∀ m, (sS.hm.mulSlots m).delivered i = true →
      (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (mulOutSlot m) =
        some (agmwPickShare i (bhMulShares c sS iv f m)) := fun m hd => by
    have ho : (sS.hm.mulSlots m).outCommitted i = true := by
      have := hI.m_deliv_out m i hd
      fin_cases i <;> simp_all
    rw [← hR1, mkHM_set_bit_ne (mulOutSlot_ne_share m w), mkHM_bits, bhSlotBit_mulOut, hI.b_mulOut,
      ho]
    rfl
  have hbw : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare w) = some sh :=
    hR1 ▸ mkHM_set_bit_self i (agmwSlotShare w) sh
  have hbL : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotLocAnd w) =
      some (bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂) := by
    rw [← hR1, mkHM_set_bit_ne slot_share_ne_locAnd.symm, mkHM_bits, hI.b_locAnd, bhSlotBit_locAnd]
    simp [isStartedAnd, hst, hcmdS, agmwAsAnd, hs1', hs2']
  have hall : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).allCommitted (agmwLinAnd w) = true := by
    simp [HComState.allCommitted, agmwLinAnd, hbw, hbL, mulOutSlot_ab w ▸ hbm _ hd1,
      mulOutSlot_ba w ▸ hbm _ hd2]
  have hx : xorBits (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwLinAnd w) = false := by
    cases hL : bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂ <;>
      cases h1 : agmwPickShare i (bhMulShares c sS iv f (agmwMulAB w)) <;>
      cases h2 : agmwPickShare i (bhMulShares c sS iv f (agmwMulBA w)) <;>
      simp [xorBits, agmwLinAnd, hbw, hbL, mulOutSlot_ab w ▸ hbm _ hd1,
        mulOutSlot_ba w ▸ hbm _ hd2, sh, u1, u2, hL, h1, h2]
  refine Prod.ext (mkParty_upd (fun k hk => funext fun w' => hsh_ne k w' fun e => hk e.1)
    (bhShare_update_pt hsh_ne hsh_w)) ?_
  · rw [agmw_stepInput_commit_eq (hm := mkHM c sS iv f) hltS hnSR, hR1,
      agmw_stepInput_openLin_eq hall, hx]
    exact mkHM_setOpened_ne (agmwLinAnd_ne_linOpen w)

private theorem step_finishAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) :
    StepOK cap κ C (.inr (.inr (.inl (.finishAndShare i w)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hgR : ∀ f, agmwFinishAndGuard c (mkParty c sS.party sF f i) w =
      agmwFinishAndGuard c (sS.party i) w := fun _ => rfl
  cases hg : agmwFinishAndGuard c (sS.party i) w with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, hi, hg, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, hi, hgR, hg, mkReal]) hI
  | true =>
    have hg' := hg
    simp only [agmwFinishAndGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
    obtain ⟨⟨⟨hw, _⟩, hst⟩, hnsc⟩ := hg'
    obtain ⟨op, hcmdS, hcmdF, hdeps⟩ := hI.p_started_cmd i w hst
    dsimp only at hcmdS hcmdF hdeps
    rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
    · refine stepOK_net_det ?_ (fun ω => ?_) hI
      · simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, hcmdS]
        rcases op with _ | (_ | _ | _ | _) <;> simp [agmwSimRun_pure, agmwAsAnd] at ha ⊢
      · simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte, mkReal]
        rcases op with _ | (_ | _ | _ | _) <;> simp [mkParty, hcmdF, agmwAsAnd] at ha ⊢
    · have := agmwAsAnd_eq_some_iff.mp ha
      subst this
      cases hu1S : agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1 with
      | none =>
        refine stepOK_net_det (by simp [hc, agmwSimNet, hi, hg, hcmdS, hu1S, agmwSimRun_pure])
          (fun ω => ?_) hI
        simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte]
        simp [hc, mkHM_extractMulShare_none _ hu1S, mkParty, hcmdF, mkReal]
      | some _ =>
        cases hu2S : agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1 with
        | none =>
          refine stepOK_net_det
            (by simp [hc, agmwSimNet, hi, hg, hcmdS, hu1S, hu2S, agmwSimRun_pure])
            (fun ω => ?_) hI
          simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte]
          simp only [mkHM_extractMulShare_none _ hu2S, mkReal, mkParty, hcmdF]
          cases agmwExtractMulShare _ <;> rfl
        | some _ =>
          obtain ⟨hlt1, hd1, _, hs1, _⟩ := agmw_extractMulShare_some hu1S
          obtain ⟨hlt2, hd2, _, hs2, _⟩ := agmw_extractMulShare_some hu2S
          have hS1 : agmwSimCommit i (agmwSlotShare w) sS.hm =
              sS.hm.setBankBit i (agmwSlotShare w) false :=
            agmw_stepInput_commit_eq ((hI.hm_cap i) ▸ agmwSlotShare_lt hw)
              (opt_none_of_isSome_false (by rw [hI.b_share, hnsc]))
          let p' := { sS.party i with
            shareCommitted := Function.update (sS.party i).shareCommitted w true }
          let hm2 := agmwSetBankOpened (sS.hm.setBankBit i (agmwSlotShare w) false)
            i (agmwLinAnd w) false
          have hInv' : Inv c C (⟨Function.update sS.party i p', hm2⟩, sF) :=
            hI.of_upd_wire (hI.not_ready0_of_not_shCom hnsc) rfl
              (fun k => (bank_setOpened_cap ..).trans ((bank_cap_set ..).trans (hI.hm_cap k)))
              (fun k id b hb => bank_bits_false_set hI.hm_bits_false i _ k id b
                ((bank_setOpened_bits ..) ▸ hb))
              (fun k w' r => (bank_setOpened_ne _ i k false
                (agmwLinAnd_ne_linOpen w w' r).symm).trans (by rw [bank_opened_set]))
              (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => Function.update_of_ne h _ _)
              (fun _ => hst) (fun _ => ⟨_, hcmdS, hcmdF, hdeps⟩) (fun _ _ => ⟨hd1, hd2⟩)
              (slotOcc_setShare hI.b_occ (fun k => bank_setOpened_bits ..) (fun _ => rfl)
                rfl rfl (fun _ => rfl))
              (fun k m =>
                (agmw_upd_pt sS.party i p' (fun p => mulReq p m) rfl k).symm ▸ hI.m_req k m)
              hI.m_shares_req
          refine stepOK_net_det (sS' := ⟨Function.update sS.party i p', hm2⟩) (sF' := sF)
            (by simp [hc, agmwSimNet, hi, hg, hcmdS, hu1S, hu2S, hS1, agmwSimRun_pure, p', hm2])
            (fun ω => ?_) hInv'
          set f := coinAt ω
          simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte,
            show (mkParty c sS.party sF f i).wireCmd w = some (.gate (.and w₁ w₂)) from hcmdF,
            mkHM_extractMulShare_some (c := c) (iv := sF.inputVal) f hlt1 hd1 (by simp [hs1]),
            mkHM_extractMulShare_some (c := c) (iv := sF.inputVal) f hlt2 hd2 (by simp [hs2]),
            mkReal]
          exact finishAnd_body_real hI hw hst hnsc hcmdS
            (hdeps w₁ (by simp [AuthGMWWireOp.deps])) (hdeps w₂ (by simp [AuthGMWWireOp.deps]))
            hd1 hd2 (by simp [hs1]) (by simp [hs2]) f

private theorem finalizeWire_inv {c : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w : ℕ} {op : AuthGMWWireOp 2} {v : Bool} (hw : w < c) (hnr0 : (sS.party 0).ready w = false)
    (hsc0 : (sS.party 0).shareCommitted w = true) (hsc1 : (sS.party 1).shareCommitted w = true)
    (hcS0 : (sS.party 0).wireCmd w = some op) (hcS1 : (sS.party 1).wireCmd w = some op)
    (hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true) (hv : sF.evalWireOp w op = some v) :
    Inv c C ({ sS with party := agmwSetReady C w sS.party },
      { sF with wires := fun w' => if w' = w then some v else sF.wires w' }) := by
  have hall : ∀ k : Fin 2, k ∉ C := fun k => by fin_cases k <;> assumption
  let pt' := agmwSetReady C w sS.party
  let sF' : AuthGMWState 2 := { sF with wires := fun w' => if w' = w then some v else sF.wires w' }
  have hev_eq : ∀ w' (op' : AuthGMWWireOp 2), (∀ u ∈ op'.deps, (sS.party 0).ready u = true) →
      sF'.evalWireOp w' op' = sF.evalWireOp w' op' := fun w' op' hd =>
    evalWireOp_congr (fun _ => rfl) fun u hu => by
      simp [sF', show u ≠ w from fun e => Bool.noConfusion (hnr0.symm.trans (e ▸ hd u hu))]
  have hro' : readyOp pt' = Function.update (readyOp sS.party) w (some op) :=
    readyOp_setReady h0 hcS0
  refine { hI with
    f_ready := fun k w' => by
      by_cases hw' : w' = w <;>
        simp [agmwSetReady, hall k, hw',
          show (sS.party k).ready w' = (sF.wires w').isSome from hI.f_ready k w']
    f_opened := fun k w' => by simpa [agmwSetReady, hall k] using hI.f_opened k w'
    f_opened_wire := fun k w' ho => by
      by_cases hw' : w' = w <;> simp [hw', hI.f_opened_wire k w' ho]
    f_aborted := fun k => by simpa [agmwSetReady, hall k] using hI.f_aborted k
    f_ready_eval := fun w' hr => by
      by_cases hw' : w' = w
      · subst hw'
        exact ⟨op, v, by simp [agmwSetReady, h0, hcS0], by simp [agmwSetReady, h1, hcS1],
          by simp, (hev_eq w' op hdeps).trans hv⟩
      · have hr0 : (sS.party 0).ready w' = true := by simpa [agmwSetReady, h0, hw'] using hr
        obtain ⟨op', v', c0, c1, hv', hev'⟩ := hI.f_ready_eval w' hr0
        dsimp only at c0 c1 hv'
        obtain ⟨_, c0', _, hd'⟩ :=
          hI.p_started_cmd 0 w' (hI.p_shCom_started 0 w' (hI.p_ready_lt 0 w' hr0).2)
        cases c0 ▸ c0'
        exact ⟨op', v', by simp [agmwSetReady, h0, c0], by simp [agmwSetReady, h1, c1],
          by simp [hw', hv'], (hev_eq w' op' hd').trans hev'⟩
    p_ready_lt := fun k w' hr => by
      by_cases hw' : w' = w
      · subst hw'
        fin_cases k <;> simp [agmwSetReady, h0, h1, hw, hsc0, hsc1]
      · simpa [agmwSetReady, hall k, hw'] using
          hI.p_ready_lt k w' (by simpa [agmwSetReady, hall k, hw'] using hr)
    p_shCom_started := fun k w' hs => by
      simpa [agmwSetReady, hall k] using
        hI.p_shCom_started k w' (by simpa [agmwSetReady, hall k] using hs)
    p_started_cmd := fun k w' hs =>
      let ⟨op', hc, hfc, hd⟩ := hI.p_started_cmd k w' (by simpa [agmwSetReady, hall k] using hs)
      ⟨op', by simpa [agmwSetReady, hall k] using hc, hfc, fun u hu => by
        by_cases huw : u = w <;>
          simp [agmwSetReady, h0, huw, show (sS.party 0).ready u = true from hd u hu]⟩
    p_shCom_and := fun k w' hs ha => hI.p_shCom_and k w'
      (by simpa [agmwSetReady, hall k] using hs) (by simpa [agmwSetReady, hall k] using ha)
    p_openStarted := fun k w' r ho =>
      let ⟨a, b, d⟩ := hI.p_openStarted k w' r (by simpa [agmwSetReady, hall k] using ho)
      ⟨by by_cases hw' : w' = w <;>
          simp [agmwSetReady, hall k, hw', show (sS.party k).ready w' = true from a],
        b, by simpa [agmwSetReady, hall k] using d⟩
    p_openSent := fun k w' r ho => by
      simpa [agmwSetReady, hall k] using
        hI.p_openSent k w' r (by simpa [agmwSetReady, hall k] using ho)
    p_openLin := fun k w' r => by simpa [agmwSetReady, hall k] using hI.p_openLin k w' r
    b_occ := fun k id =>
      (hI.b_occ k id).trans (by simp [slotOcc, isStartedAnd, agmwSetReady, hall k])
    m_req := fun k m => (hI.m_req k m).trans (by simp [mulReq, agmwSetReady, hall k])
    dag := by
      obtain ⟨d, hlt, hd⟩ := hI.dag
      have hfilt : (Finset.univ.filter fun u : Fin c => (pt' 0).ready u.val) =
          insert ⟨w, hw⟩ (Finset.univ.filter fun u : Fin c => (sS.party 0).ready u.val) :=
        Finset.ext fun u => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            pt', agmwSetReady, ite_eq_right h0, Fin.ext_iff]
          by_cases hu : u.val = w <;> simp [hu]
      have hrc : readyCard c pt' = readyCard c sS.party + 1 := by
        rw [readyCard, hfilt, Finset.card_insert_of_notMem (by simp [hnr0]), readyCard]
      refine ⟨Function.update d w (readyCard c sS.party), fun w' hr => ?_, fun w' op' hro => ?_⟩
      · change _ < readyCard c pt'
        rw [hrc]
        by_cases hw' : w' = w <;>
          [simp [hw'];
           exact Function.update_of_ne hw' .. ▸
             Nat.lt_succ_of_lt (hlt w' (by simpa [agmwSetReady, h0, hw'] using hr))]
      · change readyOp pt' w' = some op' at hro
        rw [hro'] at hro
        by_cases hw' : w' = w
        · rcases Option.some.inj (by simpa [hw'] using hro) with rfl
          intro u hu
          have hru := hdeps u hu
          update_simp [show u ≠ w from fun e => by cases (e ▸ hnr0) ▸ hru]
          exact hlt u hru
        · rw [Function.update_of_ne hw'] at hro
          intro u hu
          have hru := hI.readyOp_isSome u ▸ hI.readyOp_closed hro u hu
          update_simp [hw', show u ≠ w from fun e => by cases (e ▸ hnr0) ▸ hru]
          exact hd w' op' hro u hu }

private theorem step_finalizeWire {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (op : AuthGMWWireOp 2) :
    StepOK cap κ C (.inr (.inr (.inl (.finalizeWire w op)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hall : ∀ k : Fin 2, k ∉ C := fun k => by fin_cases k <;> assumption
  have hcan : ∀ f i, agmwCanFinalizePure c i (mkParty c sS.party sF f i)
      (mkHM c sS sF.inputVal f) w op = agmwCanFinalizePure c i (sS.party i) sS.hm w op :=
    fun f i => by
      have hp := mkHM_pubEq c sS sF.inputVal f
      have hb := hp.bank_eq (1 - i)
      simp only [agmwBank] at hb
      have hpeer : agmwCheckPeerPure i (mkHM c sS sF.inputVal f) w op =
          agmwCheckPeerPure i sS.hm w op := by
        dsimp only [agmwCheckPeerPure]
        rcases agmwAsAnd op with _ | ⟨w₁, w₂⟩
        · rcases agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩
          · refine congrArg (fun z => decide (z = _)) ?_
            dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd,
              HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
            rw [hp.cap_eq, hb.comDeliv_eq, hb.aborted_eq]
            split_ifs <;> rfl
          · dsimp only
            rw [mulPubEq_queryOpen_eq hp]
        · rw [mulPubEq_queryOpen_eq hp]
          refine congrArg (fun z => decide (z = _) && _) ?_
          dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
          rw [hp.cap_eq, hp.and_eq, hb.aborted_eq]
          cases sS.hm.hcomAnd.andSlots (1 - i) (agmwSlotLocAnd w) <;> dsimp only <;>
            split_ifs <;> rfl
      dsimp only [agmwCanFinalizePure, agmwFinalizeGuard, mkParty]
      rw [hpeer]
      by_cases hsc : (sS.party i).shareCommitted w = true
      · obtain ⟨_, hcS, hcF, _⟩ := hI.p_started_cmd i w (hI.p_shCom_started i w hsc)
        dsimp only at hcS hcF
        simp only [hsc, hcS, hcF]
      · simp [hsc]
  cases hok : agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op &&
      agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, h0, h1, hok, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, h0, h1, hcan, hok, mkReal]) hI
  | true =>
    obtain ⟨hok0, hok1⟩ := Bool.and_eq_true _ _ ▸ hok
    have hgd {i} (hi' : agmwCanFinalizePure c i (sS.party i) sS.hm w op = true) := by
      dsimp only [agmwCanFinalizePure] at hi'
      split_ifs at hi' with hg
      simpa [agmwFinalizeGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hg
    obtain ⟨⟨⟨⟨hw, hab0⟩, hnr0⟩, hsc0⟩, hcS0⟩ := hgd hok0
    obtain ⟨⟨⟨_, _⟩, hsc1⟩, hcS1⟩ := hgd hok1
    obtain ⟨_, hc0', hcF0, hdeps⟩ := hI.p_started_cmd 0 w (hI.p_shCom_started 0 w hsc0)
    obtain ⟨_, hc1', hcF1, _⟩ := hI.p_started_cmd 1 w (hI.p_shCom_started 1 w hsc1)
    cases (hcS0 ▸ hc0')
    cases (hcS1 ▸ hc1')
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (by
      rw [AuthGMWState.evalWireOp_isSome_iff_deps]
      rcases op with owner | _
      · fin_cases owner <;> [exact hI.f_inVal_some 0 w hcF0; exact hI.f_inVal_some 1 w hcF1]
      · exact fun u hu => hI.f_ready 0 u ▸ hdeps u hu : (sF.evalWireOp w op).isSome = true)
    let sF' : AuthGMWState 2 :=
      { sF with wires := fun w' => if w' = w then some v else sF.wires w' }
    have hdel : (sF.onBackdoor (.deliverWire w op)).2 = sF' := by
      rw [AuthGMWState.onBackdoor, ite_eq_left ⟨hI.f_cap ▸ hw, hI.f_cap ▸
        (AuthGMWWireOp.inBounds_iff_deps c op).mpr fun u hu => (hI.p_ready_lt 0 u (hdeps u hu)).1,
        congrArg (!·) ((hI.f_aborted 0).symm.trans hab0),
        by simp [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none,
          ← hI.f_ready 0 w, hnr0], fun k => by fin_cases k <;> assumption⟩, hv]
    let pt' := agmwSetReady C w sS.party
    refine stepOK_net_det (sS' := { sS with party := pt' }) (sF' := sF') (by
      simp only [hc, agmwSimNet, h0, h1, and_self, ↓reduceIte, hok, agmwSubmitCorruptVote,
        agmwSimRun_bind, agmwSimRun_pure, agmwSimRun_back, PMF.pure_bind, hdel, pt']) (fun ω => ?_)
      (finalizeWire_inv h0 h1 hI hw hnr0 hsc0 hsc1 hcS0 hcS1 hdeps hv)
    set f := coinAt ω
    have hacc : ∀ u, (sS.party 0).ready u = true →
        bhAcc c pt' sF.inputVal f u = bhAcc c sS.party sF.inputVal f u := fun u hu => by
      dsimp only [bhAcc]
      rw [readyOp_setReady h0 hcS0]
      exact readySharesFuel_update_of_isSome (by simp [readyOp, hnr0])
        (fun _ _ => hI.readyOp_closed) c u (hI.readyOp_isSome u ▸ hu)
    have hsh : ∀ k, bhShare c pt' sF.inputVal f k = bhShare c sS.party sF.inputVal f k :=
      fun k => funext fun w' => by
        dsimp only [bhShare, pt', agmwSetReady]
        simp only [ite_eq_right (hall k)]
        by_cases hsc : (sS.party k).shareCommitted w' = true
        · simp only [ite_eq_left hsc]
          obtain ⟨op', hc, _, hd⟩ := hI.p_started_cmd k w' (hI.p_shCom_started k w' hsc)
          exact hc ▸ evalShareI_congr rfl (fun u hu => hacc u (hd u hu)) fun _ => ⟨rfl, rfl⟩
        · simp only [ite_eq_right hsc]
    have hhm : mkHM c { sS with party := pt' } sF.inputVal f = mkHM c sS sF.inputVal f :=
      hI.mkHM_congr_party f rfl hacc (fun k w' _ => congrFun (hsh k) w')
        (fun k _ _ => by simp [pt', agmwSetReady, hall k])
        (fun k _ _ => by simp [pt', agmwSetReady, hall k])
    simp only [hc, agmwRealNetStep, ite_eq_right h0, ite_eq_right h1, hcan, hok, ↓reduceIte,
      mkReal]
    refine Prod.ext (funext fun k => ?_) hhm.symm
    simp only [agmwSetReady, ite_eq_right (hall k), mkParty, pt', sF']
    refine AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl
      (funext fun w' => by
        by_cases hw' : w' = w
        · cases ho : sF.opened w k <;> [simp [hw', ho];
            exact absurd (hI.f_opened_wire k w ho) (by simp [← hI.f_ready 0, hnr0])]
        · simp [hw']) rfl

/-! ### Outer-network steps: `startOpen`, `sendOpen`, `finalizeOpen`, `abort` -/

private theorem step_startOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.startOpen i w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hgR : ∀ f, agmwStartOpenGuard c (mkParty c sS.party sF f i) w r =
      agmwStartOpenGuard c (sS.party i) w r := fun _ => rfl
  cases hg : agmwStartOpenGuard c (sS.party i) w r with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, hi, hg, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, hi, hgR, hg, mkReal]) hI
  | true =>
    obtain ⟨⟨⟨⟨hw, _⟩, hr⟩, hz⟩, hnos⟩ := by
      simpa [agmwStartOpenGuard, Bool.not_eq_true'] using hg
    have hq : sF.onBackdoor (.queryOpen w r) =
        (.openStatus (fun k => sF.openVote w r k) (sF.opened w r) sF.aborted, sF) := by
      simp [AuthGMWState.onBackdoor, show sF.cap = c from hI.f_cap, hw]
    cases hov : sF.openVote w r i with
    | false =>
      exact stepOK_net_det (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte,
            agmwSimRun_bind, agmwSimRun_back, PMF.pure_bind, hq, agmwOpenVote, hov,
            Bool.false_eq_true, agmwSimRun_pure])
        (fun _ => by simp [hc, agmwRealNetStep, hi, mkReal, mkParty, hov]) hI
    | true =>
      have hrn : (sS.hm.mulSlots (agmwMulPad w r)).req i = none :=
        (hI.m_req_pad i w r).trans (by simp [hnos])
      have hshn := hI.shares_none_of_req_none hrn
      have hcap : sS.hm.cap = 6 * c + 1 := hI.hm_cap 0
      let hm' := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2
      have hhm' : hm' = sS.hm.setMul (agmwMulPad w r) { sS.hm.mulSlots (agmwMulPad w r) with
          req := Function.update (sS.hm.mulSlots (agmwMulPad w r)).req i
            (some (agmwSpecPad w r)) } :=
        agmw_stepInput_reqMul_eq (hcap ▸ agmwMulPad_lt hw r) (hcap ▸ agmwSpecPad_inBounds hw r) hrn
      let p' := { sS.party i with openStarted := agmwUpd2 (sS.party i).openStarted w r true }
      let pt' := Function.update sS.party i p'
      have hms : ∀ m, (hm'.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
          (hm'.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
          (hm'.mulSlots m).delivered = (sS.hm.mulSlots m).delivered := fun m => by
        rw [hhm']
        by_cases hm : m = agmwMulPad w r <;> simp [HComMulState.setMul, hm]
      have hInv' : Inv c C (⟨pt', hm'⟩, sF) :=
        inv_same_wire_upd hI (hcor := hhm' ▸ rfl)
          (hcap := fun k => show (agmwBank hm' k).cap = 6 * c + 1 from hhm' ▸ hI.hm_cap k)
          (hbf := fun k id b hb =>
            hI.hm_bits_false k id b (by simpa [hhm', agmwBank, HComMulState.setMul] using hb))
          (hms := hms)
          (hp_os := fun k w' r' ho => by
            rw [agmw_upd_pt sS.party i p' AGMWPartyState.zeroCommitted rfl k]
            rcases eq_or_ne k i with rfl | hk
            · by_cases hwr : w' = w ∧ r' = r <;>
                [exact hwr.1 ▸ hwr.2 ▸ ⟨hr, hov, hz⟩;
                 exact hI.p_openStarted k w' r'
                   (by simpa [pt', p', agmwUpd2_of_ne _ _ hwr] using ho)]
            · exact hI.p_openStarted k w' r' (by simpa [pt', hk] using ho))
          (hp_sent := fun k w' r' ho => by
            obtain ⟨a, b, d⟩ := hI.p_openSent k w' r'
              (agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k ▸ ho)
            refine ⟨a, ?_, d⟩
            rcases eq_or_ne k i with rfl | hk
            · by_cases hwr : w' = w ∧ r' = r <;>
                [simp [p', hwr.1, hwr.2, agmwUpd2_self];
                 simpa [pt', p', agmwUpd2_of_ne _ _ hwr] using b]
            · simpa [pt', hk] using b)
          (hp_ol := fun k w' r' => hhm' ▸
            (agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k).symm ▸ hI.p_openLin k w' r')
          (hb_occ := slotOcc_congr_upd hI.b_occ (fun k => congrArg HComState.bits (hhm' ▸ rfl))
            rfl rfl rfl rfl (fun m => (hms m).2.1))
          (hm_req := m_req_of_mulCases
            (fun k w' => by
              rw [hhm', mulReq_ab, HComMulState.setMul]
              simpa [pt', p', mulAB_ne_pad,
                agmw_upd_pt sS.party i p' AGMWPartyState.started rfl k,
                agmw_upd_pt sS.party i p' AGMWPartyState.wireCmd rfl k] using (hI.m_req_ab k w'))
            (fun k w' => by
              rw [hhm', mulReq_ba, HComMulState.setMul]
              simpa [pt', p', mulBA_ne_pad,
                agmw_upd_pt sS.party i p' AGMWPartyState.started rfl k,
                agmw_upd_pt sS.party i p' AGMWPartyState.wireCmd rfl k] using (hI.m_req_ba k w'))
            (fun k w' r' => by
              rw [hhm', mulReq_pad, HComMulState.setMul]
              have hm := hI.m_req_pad k w' r'
              dsimp only at hm
              rcases eq_or_ne k i with rfl | hk <;> by_cases hwr : w' = w ∧ r' = r
              · simp [p', hwr.1, hwr.2, agmwUpd2_self]
              · simpa [p', mulPad_ne hwr, agmwUpd2_of_ne _ _ hwr] using hm
              · simpa [p', hk, hwr.1, hwr.2] using (hwr.1 ▸ hwr.2 ▸ hm)
              · simpa [p', hk, mulPad_ne hwr] using hm))
          (hm_sr := fun m hs => hhm'.symm ▸ by
            simpa [HComMulState.setMul, show m ≠ agmwMulPad w r from
              fun e => Bool.noConfusion ((e ▸ hshn).symm ▸ hs)] using hI.m_shares_req m hs)
      refine stepOK_net_det (sS' := ⟨pt', hm'⟩) (sF' := sF)
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, PMF.pure_bind, hq, agmwOpenVote, hov, agmwSimRun_pure, pt', p', hm'])
        (fun ω => ?_) hInv'
      set f := coinAt ω
      obtain ⟨hsh, hhmP⟩ := mkHM_congr_upd c sS.party i p' hm' sF.inputVal f rfl rfl rfl rfl
      simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg,
        show (mkParty c sS.party sF f i).openVote w r = true from hov, Bool.and_self, ↓reduceIte,
        mkReal]
      exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm)
        ((mkHM_reqMul hshn (hI.out_none_of_shares_none hshn)).trans hhmP.symm)

private theorem sendOpen_inv {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) {w : ℕ} {r : Fin 2}
    (hos : (sS.party (1 - r)).openStarted w r = true)
    (hd : (sS.hm.mulSlots (agmwMulPad w r)).delivered (1 - r) = true) (d : Bool) :
    Inv c C (agmwSimSendOpenState w r d sS, sF) := by
  set s : Fin 2 := 1 - r
  let p' := { sS.party s with openSent := agmwUpd2 (sS.party s).openSent w r true }
  let pt' := Function.update sS.party s p'
  change Inv c C (⟨pt', agmwSetBankOpened sS.hm s (agmwLinOpen w r) d⟩, sF)
  refine inv_same_wire_open hI
    (hcap := fun k => (bank_setOpened_cap ..).trans (hI.hm_cap k))
    (hbf := fun k id b hb => hI.hm_bits_false k id b ((bank_setOpened_bits ..) ▸ hb))
    (hm_keep := ⟨rfl, fun k => bank_setOpened_bits ..⟩)
    (hf_op := fun k w' =>
      (agmw_upd_pt sS.party s p' AGMWPartyState.opened rfl k).symm ▸ hI.f_opened k w')
    (hf_opw := hI.f_opened_wire)
    (hp_sent := fun k w' r' ho => by
      rw [agmw_upd_pt sS.party s p' AGMWPartyState.openStarted rfl k]
      rcases eq_or_ne k s with rfl | hk
      · by_cases hwr : w' = w ∧ r' = r <;>
          [exact hwr.1 ▸ hwr.2 ▸ ⟨rfl, hos, hd⟩;
           exact hI.p_openSent s w' r' (by simpa [pt', p', agmwUpd2_of_ne _ _ hwr] using ho)]
      · exact hI.p_openSent k w' r' (by simpa [pt', hk] using ho))
    (hp_ol := fun k w' r' => by
      rcases eq_or_ne k s with rfl | hk
      · by_cases hwr : w' = w ∧ r' = r
        · rcases hwr with ⟨rfl, rfl⟩
          simp [p', agmwBank, agmwSetBankOpened, agmwUpd2_self]
        · rw [bank_setOpened_ne _ _ _ _ (fun e => hwr (agmwLinOpen_inj e))]
          simpa [pt', p', agmwUpd2_of_ne _ _ hwr] using hI.p_openLin s w' r'
      · simpa [pt', agmwBank, agmwSetBankOpened, hk] using hI.p_openLin k w' r')

private theorem sendOpen_pt {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) {w : ℕ} {r : Fin 2}
    (hsC : (1 - r) ∉ C) (hg : agmwSendOpenGuard c (sS.party (1 - r)) w r = true)
    (hsc : (sS.party (1 - r)).shareCommitted w = true)
    (hnsent : (sS.party (1 - r)).openSent w r = false)
    (hlt : agmwMulPad w r < sS.hm.cap)
    (hd : (sS.hm.mulSlots (agmwMulPad w r)).delivered (1 - r) = true)
    (hshS : (sS.hm.mulSlots (agmwMulPad w r)).shares.isSome = true)
    (hmLt : agmwMulPad w r < 6 * c + 1) (ω : Coins c) (u : Bool) :
    let f' := coinAt (Function.update ω ⟨agmwMulPad w r, hmLt⟩ u)
    let d := bhShare c sS.party sF.inputVal (coinAt ω) (1 - r) w ^^ u
    agmwRealNetStep c C (.sendOpen w r) (mkParty c sS.party sF f') (mkHM c sS sF.inputVal f') =
      mkReal c (agmwSimSendOpenState w r d sS, sF) ω := by
  set s : Fin 2 := 1 - r
  set iv := sF.inputVal
  set f' := coinAt (Function.update ω ⟨agmwMulPad w r, hmLt⟩ u)
  set f := coinAt ω
  set d := bhShare c sS.party iv f s w ^^ u
  set sS' := agmwSimSendOpenState w r d sS
  have hacc_s : bhAcc c sS'.party iv f = bhAcc c sS.party iv f := by
    simp only [bhAcc, show readyOp sS'.party = readyOp sS.party from funext fun w' => by
      by_cases h0 : (0 : Fin 2) = 1 - r <;> simp [readyOp, sS', agmwSimSendOpenState, h0]]
  have hacc_eq : bhAcc c sS'.party iv f = bhAcc c sS.party iv f' :=
    hacc_s.trans (bhAcc_update_pad sS.party iv ω r hmLt u).symm
  have hsh_eq : ∀ k, bhShare c sS'.party iv f k = bhShare c sS.party iv f' k := fun k =>
    funext fun w' => by
      rw [show bhShare c sS.party iv f' k w' = bhShare c sS.party iv f k w' from
        bhShare_update_pad sS.party iv ω r hmLt u k w']
      dsimp only [bhShare]
      rw [hacc_s]
      by_cases hk : k = 1 - r <;> simp [sS', agmwSimSendOpenState, hk]
  have hpad_eq : ∀ w' r', bhPad c sS' iv f w' r' = bhPad c sS iv f' w' r' := fun w' r' => by
    by_cases hwr : w' = w ∧ r' = r
    · rcases hwr with ⟨rfl, rfl⟩
      have h1 : bhPad c sS iv f' w' r' = u := by simp [bhPad, s, hnsent, f', coinAt_update_self]
      have h2 : bhPad c sS' iv f w' r' = (bhShare c sS.party iv f s w' ^^ d) := by
        dsimp only [bhPad]
        rw [show (1 - r') = s from rfl, congrFun (hsh_eq s) w', bhShare_update_pad]
        simp [sS', agmwSimSendOpenState, s, f, agmwUpd2_self, agmwBank, agmwSetBankOpened]
      cases bhShare c sS.party iv f s w' <;> cases u <;> simp [h1, h2, d]
    · have hos' : (sS'.party (1 - r')).openSent w' r' = (sS.party (1 - r')).openSent w' r' := by
        by_cases hk : (1 - r') = s <;>
          simp [sS', agmwSimSendOpenState, show (1 - r) = s from rfl, hk, agmwUpd2_of_ne _ _ hwr]
      simp only [bhPad, hos', congrFun (hsh_eq _) w',
        show sS'.hm = agmwSetBankOpened sS.hm s (agmwLinOpen w r) d from rfl,
        bank_setOpened_ne _ _ _ _ fun e => hwr (agmwLinOpen_inj e),
        coinAt_update_ne ω hmLt u (mulPad_ne hwr), f', f]
  have hmul_eq : ∀ m, bhMulShares c sS' iv f m = bhMulShares c sS iv f' m := fun m => by
    rcases mul_cases m with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', r', rfl⟩
    · simp only [bhMulShares, show agmwMulAB w' % 4 = 0 from Nat.mul_mod_right 4 w', hacc_eq]
      simp [sS', agmwSimSendOpenState, agmwSetBankOpened, f', f,
        coinAt_update_ne ω hmLt u mulAB_ne_pad]
    · simp only [bhMulShares, show agmwMulBA w' % 4 = 1 from Nat.mul_add_mod 4 w' 1, hacc_eq]
      simp [sS', agmwSimSendOpenState, agmwSetBankOpened, f', f,
        coinAt_update_ne ω hmLt u mulBA_ne_pad]
    · rw [bhMulShares_pad, bhMulShares_pad, hpad_eq]
  have hsb_eq : ∀ k id, bhSlotBit c sS' iv f k id = bhSlotBit c sS iv f' k id := fun k id => by
    simp only [bhSlotBit, hsh_eq, hacc_eq, hmul_eq]
    by_cases hk : k = 1 - r <;> simp [sS', agmwSimSendOpenState, hk]
  have hout : (sS.hm.mulSlots (agmwMulPad w r)).outCommitted s = true := by
    obtain ⟨o0, o1⟩ := hI.m_deliv_out _ s hd
    fin_cases r <;> assumption
  have hbsh : (agmwBank (mkHM c sS iv f') s).bits (agmwSlotShare w) =
      some (bhShare c sS.party iv f s w) := by
    rw [mkHM_bits, hI.b_share, hsc, bhSlotBit_share, bhShare_update_pad]
    rfl
  have hbp : (agmwBank (mkHM c sS iv f') s).bits (agmwSlotPad w r) = some u := by
    rw [← mulOutSlot_pad, mkHM_bits, hI.b_mulOut, hout, bhSlotBit_mulOut, bhMulShares_pad]
    simp [agmwPickShare, bhPad, s, hnsent, f', coinAt_update_self]
  have hall : (agmwBank (mkHM c sS iv f') s).allCommitted (agmwLinOpen w r) = true := by
    simp [HComState.allCommitted, agmwLinOpen, hbsh, hbp]
  have hx : xorBits (agmwBank (mkHM c sS iv f') s).bits (agmwLinOpen w r) = d := by
    simp [xorBits, agmwLinOpen, hbsh, hbp, d]
  have hmR := mkHM_extractMulShare_some (c := c) (iv := iv) f' hlt hd hshS
  simp only [agmwRealNetStep, show (1 - r) = s from rfl, ite_eq_right hsC,
    show agmwSendOpenGuard c (mkParty c sS.party sF f' s) w r = true from hg, ↓reduceIte,
    hmR, agmw_stepInput_openLin_eq hall, hx, mkReal]
  refine Prod.ext (mkParty_upd (fun k _ => hsh_eq k) (hsh_eq s).symm) ?_
  · refine hm_ext rfl (fun k => ?_) rfl (fun m => congrArg (fun x =>
      { sS.hm.mulSlots m with shares := if (sS.hm.mulSlots m).shares.isSome = true then some x
        else none }) (hmul_eq m).symm)
    dsimp only [sS', iv, f, f'] at hsb_eq ⊢
    have hr : 1 - r = s := rfl
    simp only [mkHM, hsb_eq]
    simp only [agmwBank, agmwSimSendOpenState, agmwSetBankOpened, hr]
    by_cases hk : k = s
    · subst hk; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne hk]; rfl

private theorem step_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.sendOpen w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  set s : Fin 2 := 1 - r
  have hs : (1 - r) = s := rfl
  have hrC : r ∉ C := by fin_cases r <;> assumption
  have hsC : s ∉ C := by fin_cases r <;> assumption
  have hgR : ∀ f, agmwSendOpenGuard c (mkParty c sS.party sF f s) w r =
      agmwSendOpenGuard c (sS.party s) w r := fun _ => rfl
  cases hg : agmwSendOpenGuard c (sS.party s) w r with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, hs, hsC, hg, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, hs, hsC, hgR, hg, mkReal]) hI
  | true =>
    cases hmS : agmwExtractMulShare (sS.hm.stepInput s (.queryMul (agmwMulPad w r))).1 with
    | none =>
      exact stepOK_net_det (by simp [hc, agmwSimNet, hs, hsC, hg, hmS, agmwSimRun_pure])
        (fun _ => by
          simp [hc, agmwRealNetStep, hs, hsC, hgR, hg,
            mkHM_extractMulShare_none _ hmS, mkReal]) hI
    | some _ =>
      have hg' := hg
      simp only [agmwSendOpenGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
      obtain ⟨⟨⟨hw, _⟩, hos⟩, hnsent⟩ := hg'
      have hsc := (hI.p_ready_lt s w (hI.p_openStarted s w r hos).1).2
      obtain ⟨hlt, hd, _, hshS, _⟩ := agmw_extractMulShare_some hmS
      have hmLt : agmwMulPad w r < 6 * c + 1 := agmwMulPad_lt hw r
      have hId : Machine.closeEval
          (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
            (.inr (.inr (.inl (.sendOpen w r))))).run (sS, sF)) =
          unifBool.eval.map fun d =>
            ((.inr (.inl .ack) : AGMWRealR), (agmwSimSendOpenState w r d sS, sF)) := by
        have hrun : agmwSimRun cap C (agmwSimNet c C (.sendOpen w r) sS) sF =
            unifBool.eval.map fun d => (agmwSimSendOpenState w r d sS, sF) := by
          simp only [agmwSimNet, hs, ite_eq_right hsC, ite_eq_right hrC, hg, hmS, ↓reduceIte,
            agmwSimRun_bind, agmwSimRun_sample, agmwSimRun_pure, PMF.bind_map, Function.comp_def]
          rfl
        refine (closeEval_authGMW2Ideal_net cap κ C (.sendOpen w r) sS sF).trans ?_
        rw [hc, hrun, PMF.map_comp]
        rfl
      refine ⟨?_, fun y hy => ?_⟩
      · let stepReal := fun ω : Coins c => PMF.pure ((.inr (.inl .ack) : AGMWRealR),
          agmwRealNetStep c C (.sendOpen w r) (mkParty c sS.party sF (coinAt ω))
            (mkHM c sS sF.inputVal (coinAt ω)))
        have hL1 := congrArg (PMF.bind (PMF.uniformOfFintype (Coins c)))
          (funext fun ω => closeEval_authGMW2Real_net cap κ C (.sendOpen w r) _ _ :
            (fun ω => Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
              (.inr (.inr (.inl (.sendOpen w r))))).run (mkReal c (sS, sF) ω))) = stepReal)
        have hL2 : ∀ ω : Coins c, (PMF.uniformOfFintype Bool).bind (fun u =>
              stepReal (Function.update ω ⟨agmwMulPad w r, hmLt⟩ u)) =
            unifBool.eval.bind fun d =>
              PMF.pure ((.inr (.inl .ack) : AGMWRealR),
                mkReal c (agmwSimSendOpenState w r d sS, sF) ω) := fun ω => by
          rw [← eval_unifBool]
          simp only [stepReal, fun u =>
            sendOpen_pt hI hsC hg hsc hnsent hlt hd (by simp [hshS]) hmLt ω u]
          exact eval_unifBool_bind_xor_left (bhShare c sS.party sF.inputVal (coinAt ω) (1 - r) w)
            (fun d => PMF.pure ((.inr (.inl .ack) : AGMWRealR),
              mkReal c (agmwSimSendOpenState w r d sS, sF) ω))
        have hL3 : (PMF.uniformOfFintype (Coins c)).bind stepReal =
            unifBool.eval.bind fun d => (PMF.uniformOfFintype (Coins c)).bind fun ω =>
              PMF.pure ((.inr (.inl .ack) : AGMWRealR),
                mkReal c (agmwSimSendOpenState w r d sS, sF) ω) := by
          rw [Cslib.Probability.PMF.bind_uniformOfFintype_update (ι := Fin (6 * c + 1)) (γ := Bool)
            ⟨agmwMulPad w r, hmLt⟩ stepReal]
          pmf_hoist (PMF.uniformOfFintype (Coins c))
          simp_rw [hL2]
        refine (PMF.bind_map _ _ _).trans (hL1.trans (hL3.trans ?_))
        have hId' := (congrFun (congrArg PMF.bind hId)
          (fun y => (kernel c y.2).map (y.1, ·))).trans (PMF.bind_map _ _ _)
        exact (hId'.trans (congrArg (PMF.bind _) (funext fun d => PMF.map_comp _ _ _))).symm
      · obtain ⟨d, _, hd'⟩ := (PMF.mem_support_map_iff _ _ _).mp
          (show (y : AGMWRealR × AGMWIdealState) ∈ _ from hId ▸ hy)
        exact (congrArg Prod.snd hd') ▸ sendOpen_inv hI hos hd d

private theorem step_finalizeOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.finalizeOpen w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hrC : r ∉ C := by fin_cases r <;> assumption
  have hsC : (1 - r) ∉ C := by fin_cases r <;> assumption
  have hgeq : ∀ f, agmwFinalizeOpenGuard c (mkParty c sS.party sF f r) w r =
      agmwFinalizeOpenGuard c (sS.party r) w r := fun _ => by
    have := hI.f_opened r w
    have := hI.f_opened_wire r w
    cases h0' : sF.opened w r <;> cases h1' : sF.wires w <;> cases h2' : (sS.party r).opened w <;>
      simp_all [agmwFinalizeOpenGuard, mkParty]
  cases hg : agmwFinalizeOpenGuard c (sS.party r) w r with
  | false =>
    exact stepOK_net_det (by simp [hc, agmwSimNet, hrC, hg, agmwSimRun_pure])
      (fun _ => by simp [hc, agmwRealNetStep, hrC, hgeq, hg, mkReal]) hI
  | true =>
    cases hmS : agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1 with
    | none =>
      exact stepOK_net_det (by simp [hc, agmwSimNet, hrC, hg, hmS, agmwSimRun_pure]) (fun _ => by
        simp [hc, agmwRealNetStep, hrC, hgeq, hg, mkHM_extractMulShare_none _ hmS, mkReal]) hI
    | some _ =>
      cases hoS : agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1 with
      | none =>
        refine stepOK_net_det (by simp [hc, agmwSimNet, hrC, hg, hmS, hoS, agmwSimRun_pure])
          (fun ω => ?_) hI
        simp only [hc, agmwRealNetStep, ite_eq_right hrC, hgeq, hg, ↓reduceIte,
          (congrArg agmwExtractOpened (mulPubEq_queryOpen_eq
            (mkHM_pubEq c sS sF.inputVal (coinAt ω)) r (agmwLinOpen w r))).trans hoS, mkReal]
        cases agmwExtractMulShare _ <;> rfl
      | some d =>
        obtain ⟨⟨⟨hw, hab⟩, hos_r⟩, _⟩ := by
          simpa [agmwFinalizeOpenGuard, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] using hg
        obtain ⟨hr, hov_r, _⟩ := hI.p_openStarted r w r hos_r
        have hr0 : (sS.party 0).ready w = true := (hI.ready_eq r w).symm.trans hr
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hI.f_ready 0 w ▸ hr0)
        have hopd : (agmwBank sS.hm (1 - r)).opened (agmwLinOpen w r) = some d := by
          dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
            HCom2State.stepInput, HComState.stepReceiver, agmwBank, agmwExtractOpened] at hoS ⊢
          rcases h : (sS.hm.hcomAnd.hcom.bank (1 - r)).opened (agmwLinOpen w r) with _ | v' <;>
            split_ifs at hoS <;> simp_all [HComOutput.toAnd, HComAndOutput.toMul]
        have hsent : (sS.party (1 - r)).openSent w r = true :=
          (hI.p_openLin (1 - r) w r).symm.trans (by simp [hopd])
        have hov_s := (hI.p_openStarted (1 - r) w r (hI.p_openSent _ w r hsent).2.1).2.1
        obtain ⟨hlt, hd, _, hshS, _⟩ := agmw_extractMulShare_some hmS
        let sF' : AuthGMWState 2 :=
          { sF with opened := fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r' }
        have hdel : (sF.onBackdoor (.deliverOpen w r)).2 = sF' := by
          rw [AuthGMWState.onBackdoor, ite_eq_left ⟨hI.f_cap ▸ hw,
            congrArg (!·) ((hI.f_aborted r).symm.trans hab), Option.isSome_iff_exists.mpr ⟨v, hv⟩,
            fun k => by fin_cases r <;> fin_cases k <;> assumption⟩]
        let p' := { sS.party r with opened := Function.update (sS.party r).opened w (some false) }
        let pt' := Function.update sS.party r p'
        have hInv' : Inv c C (⟨pt', sS.hm⟩, sF') :=
          inv_same_wire_open hI (hcap := hI.hm_cap) (hbf := hI.hm_bits_false)
            (hm_keep := ⟨rfl, fun _ => rfl⟩)
            (hf_op := fun k w' => by
              by_cases hk : k = r <;> by_cases hw' : w' = w <;>
                simp [p', sF', hk, hw', hI.f_opened])
            (hf_opw := fun k w' ho => by
              by_cases hwk : w' = w ∧ k = r <;> simp_all [sF', hI.f_opened_wire k w'])
            (hp_sent := fun k w' r' ho => (agmw_upd_pt sS.party r p' AGMWPartyState.openStarted
              rfl k).symm ▸ hI.p_openSent k w' r'
              (agmw_upd_pt sS.party r p' AGMWPartyState.openSent rfl k ▸ ho))
            (hp_ol := fun k w' r' => (agmw_upd_pt sS.party r p' AGMWPartyState.openSent
              rfl k).symm ▸ hI.p_openLin k w' r')
        refine stepOK_net_det (sS' := ⟨pt', sS.hm⟩) (sF' := sF') (by
          simp only [hc, agmwSimNet, ite_eq_right hrC, ite_eq_right hsC, hg, ↓reduceIte,
            hmS, hoS, agmwSimRun_bind, agmwSimRun_pure, agmwSimRun_back, PMF.pure_bind, hdel,
            pt', p']) (fun ω => ?_) hInv'
        set f := coinAt ω
        obtain ⟨hsh, hhm⟩ := mkHM_congr_upd c sS.party r p' sS.hm sF.inputVal f rfl rfl rfl rfl
        have hmR : agmwExtractMulShare ((mkHM c sS sF.inputVal f).stepInput r
            (.queryMul (agmwMulPad w r))).1 =
            some (bhShare c sS.party sF.inputVal f (1 - r) w ^^ d) := by
          rw [mkHM_extractMulShare_some f hlt hd (by simp [hshS]), bhMulShares_pad]
          simp [agmwPickShare, bhPad, hsent, hopd]
        have hoR : _ := (congrArg agmwExtractOpened
          (mulPubEq_queryOpen_eq (mkHM_pubEq c sS sF.inputVal f) r (agmwLinOpen w r))).trans hoS
        have hrec : (bhShare c sS.party sF.inputVal f r w ^^
            (d ^^ (bhShare c sS.party sF.inputVal f (1 - r) w ^^ d))) = v := by
          have hx := inv_acc_xor hI f w v hv
          rw [hI.share_of_ready f r hr0, hI.share_of_ready f (1 - r) hr0, ← hx]
          set a := bhAcc c sS.party sF.inputVal f w
          fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self,
            agmwPickShare, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
            cases a.1 <;> cases a.2 <;> cases d <;> rfl
        simp only [hc, agmwRealNetStep, ite_eq_right hrC, hgeq, hg, ↓reduceIte, hmR, hoR, mkReal]
        refine Prod.ext (funext fun k => ?_) hhm.symm
        by_cases hk : k = r
        · subst hk
          simp only [Function.update_self, mkParty, pt', p', sF', hrec]
          exact AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl
            (funext fun w' => by
              by_cases hw' : w' = w <;>
                [simp [hw', show sF.wires w = some v from hv]; simp [hw']]) rfl
        · simp only [Function.update_of_ne hk, mkParty, pt', sF']
          exact AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl
            (funext fun w' => by simp [hk]) rfl

private theorem step_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) :
    StepOK cap κ C (.inr (.inr (.inl .abort))) (sS, sF) := by
  set c := cap κ
  have hall : ∀ k : Fin 2, k ∉ C := fun k => by fin_cases k <;> assumption
  let pt' := agmwSetAbort C sS.party
  have hpt : ∀ k, pt' k = { sS.party k with aborted := true } := fun k => by
    simp [pt', agmwSetAbort, hall k]
  have hInv' : Inv c C (⟨pt', sS.hm⟩, { sF with aborted := true }) :=
    hI.of_same_wire rfl hI.hm_cap hI.hm_bits_false rfl rfl rfl rfl rfl
      (fun k => by simp [hpt]) (fun k => by simp [hpt])
      (fun k => by simp [hpt]) (fun k => by simp [hpt])
      (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun k w => by simpa [hpt] using hI.f_opened k w) hI.f_opened_wire (fun k => by simp [hpt])
      (fun k w r ho => by simpa [hpt] using hI.p_openStarted k w r (by simpa [hpt] using ho))
      (fun k w r ho => by simpa [hpt] using hI.p_openSent k w r (by simpa [hpt] using ho))
      (fun k w r => by simpa [hpt] using hI.p_openLin k w r)
      (slotOcc_congr_same hI.b_occ (fun _ => rfl) (fun k => by simp [hpt]) (fun k => by simp [hpt])
        (fun k => by simp [hpt]) (fun k => by simp [hpt]) (fun _ => rfl))
      (fun k m => (hI.m_req k m).trans (by simp [mulReq, hpt])) hI.m_shares_req
  refine stepOK_net_det (sS' := ⟨pt', sS.hm⟩) (sF' := { sF with aborted := true })
    (by simp only [agmwSimNet, h0, false_and, ↓reduceIte, agmwSimRun_bind, agmwSimRun_back,
      agmwSimRun_pure, PMF.pure_bind, AuthGMWState.onBackdoor, pt']) (fun ω => ?_) hInv'
  obtain ⟨hsh, hhm⟩ := mkHM_congr_same_wire (c := c) (pt₁ := pt') (pt₂ := sS.party)
    (hm := sS.hm) (iv := sF.inputVal) (f := coinAt ω)
    (fun k => by simp [hpt]) (fun k => by simp [hpt]) (by simp [hpt]) (fun k => by simp [hpt])
  refine Prod.ext (funext fun k => ?_) hhm.symm
  simp only [agmwRealNetStep, agmwSetAbort, ite_eq_right (hall k), mkParty, mkReal, pt']
  exact AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl rfl rfl

/-! ### Top-level both-honest simulation theorem -/

private theorem step_all (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ) (sI : AGMWIdealState)
    (hI : Inv (cap κ) C sI) : StepOK cap κ C q sI := by
  have hall : ∀ k : Fin 2, k ∉ C := fun k => by fin_cases k <;> assumption
  rcases sI with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | (⟨i, x⟩ | bq)
  · exact step_party (hall i) hI x
  · exact stepOK_det (closeEval_authGMW2Ideal_routedParty ..)
      (fun _ => closeEval_authGMW2Real_routedParty ..) hI
  · cases nq with
    | initZero i => exact step_initZero (hall i) hI
    | startWire i w op => exact step_startWire (hall i) hI w op
    | finishAndShare i w => exact step_finishAnd (hall i) hI w
    | finalizeWire w op => exact step_finalizeWire h0 h1 hI w op
    | startOpen i w r => exact step_startOpen (hall i) hI w r
    | sendOpen w r => exact step_sendOpen h0 h1 hI w r
    | finalizeOpen w r => exact step_finalizeOpen h0 h1 hI w r
    | abort => exact step_abort h0 h1 hI
  · refine stepOK_det (r := .inr (.inr (.inl none)))
      ((closeEval_authGMW2Ideal_subNet cap κ C (.inl (i, x)) sS sF).trans (by
        simp only [routedPure_inl, ite_eq_right (hall i)]
        rfl))
      (fun _ => (closeEval_authGMW2Real_subNet_inl cap κ C i x _ _).trans (by
        simp only [ite_eq_right (hall i)]
        rfl)) hI
  · exact step_backdoor h0 h1 hI bq

/-- Exact zero-error information-theoretic `PMF` execution equality between the `fHComMul`-hybrid
protocol `authGMW2Protocol cap` (with `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) when both parties are honest (`0 ∉ C ∧ 1 ∉ C`), in this library's
call-bounded, static-corruption, pull-based UC port model, as an intermediate step toward #1212. -/
theorem eval_exec_authGMW2_bothHonest (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (authGMW2Protocol cap κ C))
    (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C) (Inv (cap κ) C)
    (kernel (cap κ)) (fun q s hs => (step_all cap κ h0 h1 q s hs).1)
    (fun q s hs => (step_all cap κ h0 h1 q s hs).2) ?_ ?_ (Z κ z)
  · change PMF.pure ((fun _ => {}), HComMulState.init (6 * cap κ + 1) C) =
      (PMF.pure (AGMWSimState.init (cap κ) C, ({ cap := cap κ } : AuthGMWState 2))).bind
        (kernel (cap κ))
    rw [PMF.pure_bind]
    have h0eq : mkReal (cap κ) (AGMWSimState.init (cap κ) C, { cap := cap κ }) =
        fun _ => ((fun _ => {}), HComMulState.init (6 * cap κ + 1) C) := funext fun _ =>
      Prod.ext (funext fun _ =>
        AGMWPartyState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (hm_ext rfl (fun _ => HComState.ext rfl rfl rfl rfl rfl rfl) rfl (fun _ => rfl))
    dsimp only [kernel]
    rw [h0eq]
    exact (PMF.bind_const _ _).symm
  · exact fun s hs => (Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ hs)) ▸ Inv.init (cap κ) C

end Cslib.Crypto.Protocols.UC
