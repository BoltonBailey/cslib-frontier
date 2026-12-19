/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.BothHonestBack
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.HComMulSound
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap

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

/-! ### Local `simp` normalization and small helpers -/

private theorem slotShare_inj {w₁ w₂ : ℕ} :
    agmwSlotShare w₁ = agmwSlotShare w₂ ↔ w₁ = w₂ :=
  show 6 * w₁ + 1 = 6 * w₂ + 1 ↔ w₁ = w₂ by omega

private theorem mulPad_inj {w₁ w₂ : ℕ} {r₁ r₂ : Fin 2} :
    agmwMulPad w₁ r₁ = agmwMulPad w₂ r₂ ↔ w₁ = w₂ ∧ r₁ = r₂ := by
  have := r₁.isLt
  have := r₂.isLt
  dsimp only [agmwMulPad]
  exact ⟨fun h => ⟨by omega, Fin.ext (by omega)⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem slotZero_ne_share {w : ℕ} : agmwSlotZero ≠ agmwSlotShare w :=
  show 0 ≠ 6 * w + 1 by omega

private theorem slotShare_ne_zero {w : ℕ} : agmwSlotShare w ≠ agmwSlotZero := slotZero_ne_share.symm

private theorem slotZero_ne_locAnd {w : ℕ} : agmwSlotZero ≠ agmwSlotLocAnd w :=
  show 0 ≠ 6 * w + 2 by omega

private theorem slotLocAnd_ne_zero {w : ℕ} : agmwSlotLocAnd w ≠ agmwSlotZero :=
  slotZero_ne_locAnd.symm

private theorem slotShare_ne_locAnd {w₁ w₂ : ℕ} :
    agmwSlotShare w₁ ≠ agmwSlotLocAnd w₂ :=
  show 6 * w₁ + 1 ≠ 6 * w₂ + 2 by omega

private theorem slotLocAnd_ne_share {w₁ w₂ : ℕ} :
    agmwSlotLocAnd w₁ ≠ agmwSlotShare w₂ := slotShare_ne_locAnd.symm

private theorem mulAB_ne_ba {w₁ w₂ : ℕ} : agmwMulAB w₁ ≠ agmwMulBA w₂ :=
  show 4 * w₁ ≠ 4 * w₂ + 1 by omega

private theorem mulAB_ne_pad {w₁ w₂ : ℕ} {r : Fin 2} : agmwMulAB w₁ ≠ agmwMulPad w₂ r :=
  have := r.isLt
  show 4 * w₁ ≠ 4 * w₂ + 2 + r.val by omega

private theorem mulBA_ne_pad {w₁ w₂ : ℕ} {r : Fin 2} : agmwMulBA w₁ ≠ agmwMulPad w₂ r :=
  have := r.isLt
  show 4 * w₁ + 1 ≠ 4 * w₂ + 2 + r.val by omega

private theorem agmwUpd2_apply {α : Type} (f : ℕ → Fin 2 → α) (w w' : ℕ) (r r' : Fin 2) (v : α) :
    agmwUpd2 f w r v w' r' = if w' = w ∧ r' = r then v else f w' r' := by
  by_cases h : w' = w ∧ r' = r
  · rw [ite_eq_left h, h.1, h.2, agmwUpd2_self]
  · rw [ite_eq_right h, agmwUpd2_of_ne f v h]

attribute [local simp]
  slotOcc_zero slotOcc_share slotOcc_locAnd slotOcc_mulOut
  bhSlotBit_share bhSlotBit_locAnd bhSlotBit_mulOut
  bhMulShares_pad coinAt_update_self
  mulOutSlot_ne_zero mulOutSlot_ne_share mulOutSlot_ne_locAnd
  slotShare_inj
  slotZero_ne_share slotShare_ne_zero slotZero_ne_locAnd slotLocAnd_ne_zero
  slotShare_ne_locAnd slotLocAnd_ne_share agmwUpd2_apply

private theorem upd_agmwUpd2_eq {α : Type} {pt : Fin 2 → AGMWPartyState} {i k : Fin 2}
    {p' : AGMWPartyState} {f : AGMWPartyState → ℕ → Fin 2 → α} {w w' : ℕ} {r r' : Fin 2} {v : α}
    (hf : f p' = agmwUpd2 (f (pt i)) w r v) :
    f (Function.update pt i p' k) w' r' =
      if k = i ∧ w' = w ∧ r' = r then v else f (pt k) w' r' := by
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self, hf, agmwUpd2_apply]
    simp only [true_and]
  · rw [Function.update_of_ne hk, ite_eq_right fun h => hk h.1]

private theorem agmwSetReady_of_notMem {C : Finset (Fin 2)} {w : ℕ} {pt : Fin 2 → AGMWPartyState}
    {k : Fin 2} (hk : k ∉ C) :
    agmwSetReady C w pt k = { pt k with ready := Function.update (pt k).ready w true } := by
  simp only [agmwSetReady, ite_eq_right hk]

private theorem stepInput_reqMul_corrupt (hm : HComMulState) (i : Fin 2) (m : ℕ) (sp : MulSpec) :
    (hm.stepInput i (.reqMul m sp)).2.corrupt = hm.corrupt := by
  dsimp only [HComMulState.stepInput]
  split <;> rfl

private theorem stepInput_reqMul_mulSlot (hm : HComMulState) (i : Fin 2) (m m' : ℕ)
    (sp : MulSpec) :
    ((hm.stepInput i (.reqMul m sp)).2.mulSlots m').shares = (hm.mulSlots m').shares ∧
      ((hm.stepInput i (.reqMul m sp)).2.mulSlots m').outCommitted =
        (hm.mulSlots m').outCommitted ∧
      ((hm.stepInput i (.reqMul m sp)).2.mulSlots m').delivered =
        (hm.mulSlots m').delivered := by
  dsimp only [HComMulState.stepInput]
  split
  · rcases eq_or_ne m' m with rfl | h
    · simp only [HComMulState.setMul, Function.update_self, and_self]
    · simp only [HComMulState.setMul, Function.update_of_ne h, and_self]
  · exact ⟨rfl, rfl, rfl⟩

private theorem stepInput_reqMul_req {hm : HComMulState} (i : Fin 2) (m : ℕ) (sp : MulSpec)
    (hlt : m < hm.cap) (hib : sp.inBounds hm.cap = true) (hrn : (hm.mulSlots m).req i = none)
    (m' : ℕ) (k : Fin 2) :
    ((hm.stepInput i (.reqMul m sp)).2.mulSlots m').req k =
      if m' = m ∧ k = i then some sp else (hm.mulSlots m').req k := by
  rw [agmw_stepInput_reqMul_eq hlt hib hrn]
  by_cases hm' : m' = m <;> by_cases hk : k = i <;> simp [HComMulState.setMul, hm', hk]

private theorem inv_ready_shCom {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (k : Fin 2) {u : ℕ}
    (hu : (sS.party 0).ready u = true) : (sS.party k).shareCommitted u = true :=
  (hI.p_ready_lt k u ((hI.ready_eq k u).trans hu)).2

private theorem inv_shCom_cmd {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) {k : Fin 2} {w : ℕ}
    (hsc : (sS.party k).shareCommitted w = true) :
    ∃ op, (sS.party k).wireCmd w = some op ∧ sF.wireCmd w k = some op ∧
      ∀ u ∈ op.deps, (sS.party 0).ready u = true :=
  hI.p_started_cmd k w (hI.p_shCom_started k w hsc)

private theorem mkParty_wireCmd (c : ℕ) (pt : Fin 2 → AGMWPartyState) (sF : AuthGMWState 2)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) : (mkParty c pt sF f i).wireCmd w = sF.wireCmd w i := rfl

private theorem agmw_upd_pt {β : Type} (f : Fin 2 → AGMWPartyState) (i : Fin 2)
    (a : AGMWPartyState) (g : AGMWPartyState → β) (h : g a = g (f i)) (k : Fin 2) :
    g (Function.update f i a k) = g (f k) := by
  by_cases hk : k = i <;> simp [hk, h]

private theorem agmw_extractMulShare_some {hm : HComMulState} {i : Fin 2} {mId : ℕ} {b : Bool}
    (h : agmwExtractMulShare (hm.stepInput i (.queryMul mId)).1 = some b) :
    mId < hm.cap ∧ (hm.mulSlots mId).delivered i = true ∧
      ∃ uv, (hm.mulSlots mId).shares = some uv ∧ agmwPickShare i uv = b := by
  dsimp only [HComMulState.stepInput] at h
  by_cases hlt : mId < hm.cap
  · by_cases hd : (hm.mulSlots mId).delivered i = true
    · simp only [hlt, hd, ↓reduceIte] at h
      rcases hs : (hm.mulSlots mId).shares with _ | ⟨u, v⟩
      · simp [hs, agmwExtractMulShare] at h
      · exact ⟨hlt, hd, (u, v), rfl, by simpa [hs, agmwExtractMulShare, agmwPickShare] using h⟩
    · simp only [hlt, ↓reduceIte, ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractMulShare] at h
  · simp [hlt, agmwExtractMulShare] at h

private theorem simCommit_eq_setBankBit {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (i : Fin 2) {id : ℕ}
    (hlt : id < 6 * c + 1) (hocc : slotOcc sS.party sS.hm i id = false) :
    agmwSimCommit i id sS.hm = sS.hm.setBankBit i id false :=
  agmw_stepInput_commit_eq (hI.hm_cap i ▸ hlt) (by
    cases h : (agmwBank sS.hm i).bits id with
    | none => rfl
    | some _ => simp [← hI.b_occ, h] at hocc)

private theorem mkHM_stepInput_commit {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) {id : ℕ} (b : Bool)
    (hlt : id < 6 * c + 1) (hocc : slotOcc sS.party sS.hm i id = false) :
    ((mkHM c sS iv f).stepInput i (.commit id b)).2 = (mkHM c sS iv f).setBankBit i id b :=
  agmw_stepInput_commit_eq (hI.hm_cap i ▸ hlt) (by simp [mkHM_bits, hI.b_occ, hocc])

private theorem mkHM_bits_of_occ {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) {id : ℕ} (hocc : slotOcc sS.party sS.hm i id = true) :
    (agmwBank (mkHM c sS iv f) i).bits id = some (bhSlotBit c sS iv f i id) := by
  simp [mkHM_bits, hI.b_occ, hocc]

private theorem mkHM_set_bit_occ {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) {id₀ id : ℕ} {b : Bool} (hne : id ≠ id₀)
    (hocc : slotOcc sS.party sS.hm i id = true) :
    (agmwBank ((mkHM c sS iv f).setBankBit i id₀ b) i).bits id =
      some (bhSlotBit c sS iv f i id) := by
  rw [← mkHM_bits_of_occ hI iv f i hocc]
  simp [agmwBank, HComMulState.setBankBit, hne]

private theorem mkHM_set_bit_self {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} (i : Fin 2) (id : ℕ) (b : Bool) :
    (agmwBank ((mkHM c sS iv f).setBankBit i id b) i).bits id = some b := by
  simp [agmwBank, HComMulState.setBankBit]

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
    (hcor : hm'.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hp_base : p'.wireCmd = (sS.party i).wireCmd ∧ p'.started = (sS.party i).started ∧
      p'.shareCommitted = (sS.party i).shareCommitted ∧ p'.ready = (sS.party i).ready ∧
      p'.opened = (sS.party i).opened ∧ p'.aborted = (sS.party i).aborted)
    (hms : ∀ m, (hm'.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (hm'.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (hm'.mulSlots m).delivered = (sS.hm.mulSlots m).delivered)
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
    (agmw_upd_pt sS.party i p' _ hp_base.1) (agmw_upd_pt sS.party i p' _ hp_base.2.1)
    (agmw_upd_pt sS.party i p' _ hp_base.2.2.1) (agmw_upd_pt sS.party i p' _ hp_base.2.2.2.1) hms
    (fun k w => (agmw_upd_pt sS.party i p' AGMWPartyState.opened hp_base.2.2.2.2.1 k).symm ▸
      hI.f_opened k w)
    hI.f_opened_wire
    (fun k => (agmw_upd_pt sS.party i p' AGMWPartyState.aborted hp_base.2.2.2.2.2 k).trans
      (hI.f_aborted k))
    hp_os hp_sent hp_ol hb_occ hm_req hm_sr

private theorem inv_same_wire_open {c : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimState} {sF sF' : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {i : Fin 2} {p' : AGMWPartyState} {hm' : HComMulState}
    (hcor : hm'.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hf_base : sF'.cap = sF.cap ∧ sF'.wireCmd = sF.wireCmd ∧ sF'.inputVal = sF.inputVal ∧
      sF'.wires = sF.wires ∧ sF'.openVote = sF.openVote ∧ sF'.aborted = sF.aborted)
    (hp_keep : p'.wireCmd = (sS.party i).wireCmd ∧ p'.started = (sS.party i).started ∧
      p'.shareCommitted = (sS.party i).shareCommitted ∧ p'.ready = (sS.party i).ready ∧
      p'.zeroCommitted = (sS.party i).zeroCommitted ∧ p'.openStarted = (sS.party i).openStarted ∧
      p'.aborted = (sS.party i).aborted)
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
    (agmw_upd_pt sS.party i p' _ hp_keep.1) (agmw_upd_pt sS.party i p' _ hp_keep.2.1)
    (agmw_upd_pt sS.party i p' _ hp_keep.2.2.1) (agmw_upd_pt sS.party i p' _ hp_keep.2.2.2.1)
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
    readyOp (agmwSetReady C w pt) = Function.update (readyOp pt) w (some op) := funext fun w' => by
  by_cases hw' : w' = w <;> simp [readyOp, agmwSetReady_of_notMem h0, hw', hc0]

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

private theorem mkParty_upd {c : ℕ} {pt : Fin 2 → AGMWPartyState} {sF sF' : AuthGMWState 2}
    {f f' : ℕ → Bool} {i : Fin 2} {p' q' : AGMWPartyState}
    (hsh_ne : ∀ k, k ≠ i →
      bhShare c (Function.update pt i p') sF'.inputVal f k = bhShare c pt sF.inputVal f' k)
    (hsh_i : q'.share = bhShare c (Function.update pt i p') sF'.inputVal f i)
    (hcmd : q'.wireCmd = fun w => sF'.wireCmd w i) (hiv : q'.inputVal = fun w => sF'.inputVal w i)
    (hov : q'.openVote = fun w r => sF'.openVote w r i) (hzc : q'.zeroCommitted = p'.zeroCommitted)
    (hst : q'.started = p'.started) (hsc : q'.shareCommitted = p'.shareCommitted)
    (hrd : q'.ready = p'.ready) (hos : q'.openStarted = p'.openStarted)
    (hsn : q'.openSent = p'.openSent)
    (hop : q'.opened = fun w => if sF'.opened w i then sF'.wires w else none)
    (hab : q'.aborted = p'.aborted)
    (hf_cmd : sF'.wireCmd = sF.wireCmd) (hf_iv : sF'.inputVal = sF.inputVal)
    (hf_ov : sF'.openVote = sF.openVote)
    (hop_ne : ∀ k, k ≠ i → (fun w => if sF.opened w k then sF.wires w else none) =
      (fun w => if sF'.opened w k then sF'.wires w else none)) :
    Function.update (mkParty c pt sF f') i q' = mkParty c (Function.update pt i p') sF' f := by
  funext k
  by_cases hk : k = i
  · simp only [hk, Function.update_self, mkParty]
    exact AGMWPartyState.ext hcmd hiv hov hzc hst hsc hsh_i hrd hos hsn hop hab
  · simp only [Function.update_of_ne hk, mkParty]
    exact AGMWPartyState.ext (by simp [hf_cmd]) (by simp [hf_iv]) (by simp [hf_ov])
      rfl rfl rfl (hsh_ne k hk).symm rfl rfl rfl (hop_ne k hk) rfl

private theorem bhShare_update_pt {c : ℕ} {pt : Fin 2 → AGMWPartyState} {sF : AuthGMWState 2}
    {f : ℕ → Bool} {i : Fin 2} {p' : AGMWPartyState} {w : ℕ} {sh : Bool}
    (hsh_ne : ∀ k w', ¬ (k = i ∧ w' = w) →
      bhShare c (Function.update pt i p') sF.inputVal f k w' = bhShare c pt sF.inputVal f k w')
    (hsh_w : bhShare c (Function.update pt i p') sF.inputVal f i w = sh) :
    Function.update (bhShare c pt sF.inputVal f i) w sh =
      bhShare c (Function.update pt i p') sF.inputVal f i := funext fun w' =>
  if hw' : w' = w then by simp [hw', hsh_w]
  else (Function.update_of_ne hw' ..).trans (hsh_ne i w' fun e => hw' e.2).symm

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
  rcases slot_cases id with rfl | ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨m, rfl⟩ <;>
    simp [hz, hsc, hia, hout, hne_out]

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
    (fun k => by simp [agmw_upd_pt pt i p' AGMWPartyState.zeroCommitted hz k])
    (fun k w' => by by_cases hk : k = i <;> by_cases hw' : w' = w <;> simp [hk, hw', hsc])
    (fun k w' => by by_cases hk : k = i <;> simp [hk, hia])
    (fun m => by simp)

private theorem mkReal_upd_wire_ctx {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimState}
    {sF : AuthGMWState 2} (hI : Inv c C (sS, sF)) {i : Fin 2} {w : ℕ} {p' : AGMWPartyState}
    (hnr0 : (sS.party 0).ready w = false) (hnsc : (sS.party i).shareCommitted w = false)
    (hcmd : ∀ w', w' ≠ w → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hcmd_st : ∀ w', (sS.party i).started w' = true → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hsc_ne : ∀ w', w' ≠ w → p'.shareCommitted w' = (sS.party i).shareCommitted w')
    (f : ℕ → Bool) (hrd : p'.ready = (sS.party i).ready)
    (hos : p'.openSent = (sS.party i).openSent) :
    let pt' := Function.update sS.party i p'
    bhAcc c pt' sF.inputVal f = bhAcc c sS.party sF.inputVal f ∧
      (∀ k w', ¬ (k = i ∧ w' = w) →
        bhShare c pt' sF.inputVal f k w' = bhShare c sS.party sF.inputVal f k w') ∧
      mkHM c ⟨pt', sS.hm⟩ sF.inputVal f = mkHM c sS sF.inputVal f := by
  let pt' := Function.update sS.party i p'
  have hro : readyOp pt' = readyOp sS.party := funext fun w' => by
    dsimp only [readyOp]
    rw [agmw_upd_pt sS.party i p' AGMWPartyState.ready hrd 0]
    rcases eq_or_ne w' w with rfl | hw'
    · simp [hnr0]
    · by_cases h0 : (0 : Fin 2) = i <;> simp [pt', h0, hcmd w' hw']
  have hacc : bhAcc c pt' sF.inputVal f = bhAcc c sS.party sF.inputVal f := by
    simp only [bhAcc, hro]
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
      rcases eq_or_ne k i with rfl | hk
      · simp [hcmd_st w' hs]
      · simp [hk])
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
    cases hv.symm.trans hv'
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
    · fin_cases owner <;> simp_all [AuthGMWState.evalWireOp, evalShareI, agmwAsAnd, agmwLocalShare]
    · simp_all [AuthGMWState.evalWireOp, evalShareI, agmwAsAnd, agmwLocalShare]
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
      exact ⟨trivial, AGMWPartyState.ext rfl rfl (funext fun w' => funext fun r' => by simp)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · simp only [ite_eq_right hg]
      exact ⟨trivial, trivial⟩
  | queryWire w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap, hI.f_ready i w, hI.f_aborted i]
    split_ifs <;> exact ⟨rfl, rfl⟩
  | queryOpen w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput, mkParty]
    rw [hI.f_cap, hI.f_aborted i]
    have hws := hI.f_opened_wire i w
    by_cases ho : sF.opened w i = true <;> by_cases hw : w < c <;>
      by_cases ha : sF.aborted = true <;> simp [ho, hw, ha, hws]

private theorem step_party {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (x : AuthGMWInput 2) : StepOK cap κ C (.inl (i, x)) (sS, sF) := by
  set c := cap κ
  set sF' := (sF.onInput i x).2
  have hsame_iv (k : Fin 2) (w : ℕ) (hst : (sS.party k).started w = true) :
      sF'.inputVal w k = sF.inputVal w k := by
    obtain ⟨_, _, hc, _⟩ := hI.p_started_cmd k w hst
    cases x with
    | commitInput w₀ owner b =>
      dsimp only [sF', AuthGMWState.onInput]
      by_cases h1 : w₀ < sF.cap ∧ (sF.wireCmd w₀ i).isNone = true
      · simp only [ite_eq_left h1]
        by_cases ho : i = owner
        · simp only [ite_eq_left ho]
          exact ite_eq_right fun h3 => absurd h1.2
            (by simp [← h3.1, ho, ← h3.2, show sF.wireCmd w k = some _ from hc])
        · simp only [ite_eq_right ho]
      · simp only [ite_eq_right h1]
    | gate _ _ | openTo _ _ | queryWire _ | queryOpen _ =>
      dsimp only [sF', AuthGMWState.onInput]
      split_ifs <;> rfl
  have hacc (f : ℕ → Bool) : bhAcc c sS.party sF'.inputVal f = bhAcc c sS.party sF.inputVal f :=
    funext fun w => readySharesFuel_congr rfl (fun w' k hro =>
      hsame_iv k w' (hI.p_shCom_started k w' (inv_ready_shCom hI k (hI.readyOp_isSome w' ▸ hro))))
      (fun _ _ _ _ => ⟨rfl, rfl⟩) c w
  have hsh (f : ℕ → Bool) (k : Fin 2) :
      bhShare c sS.party sF'.inputVal f k = bhShare c sS.party sF.inputVal f k :=
    funext fun w => by
      simp only [bhShare, hacc f]
      split_ifs with hsc
      · rcases (sS.party k).wireCmd w with _ | _ <;>
          [rfl; exact evalShareI_congr (hsame_iv k w (hI.p_shCom_started k w hsc))
            (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)]
      · rfl
  obtain ⟨hcap, hwires, hopened, hab, _, _, _, _, hcmd_mono⟩ := AuthGMWState.onInput_frame i x sF
  refine stepOK_det (sI' := (sS, sF')) (r := (sF.onInput i x).1)
    ((closeEval_authGMW2Ideal_party cap κ C i x sS sF).trans (by rw [ite_eq_right hi]))
    (fun ω => (closeEval_authGMW2Real_party cap κ C i x _ _).trans ?_)
    { hI with
      f_cap := hcap.trans hI.f_cap
      f_inVal_some := party_inVal_some i x hI.f_inVal_some
      f_ready := fun k w => hwires.symm ▸ hI.f_ready k w
      f_opened := fun k w => hopened.symm ▸ hI.f_opened k w
      f_opened_wire := fun k w ho => hwires.symm ▸ hI.f_opened_wire k w (hopened ▸ ho)
      f_aborted := fun k => hab.symm ▸ hI.f_aborted k
      f_ready_eval := fun w hr =>
        let ⟨op, v, c0, c1, hv, hev⟩ := hI.f_ready_eval w hr
        ⟨op, v, c0, c1, hwires ▸ hv, (evalWireOp_congr (fun k =>
          hsame_iv k w (hI.p_shCom_started k w (inv_ready_shCom hI k hr)))
          (fun u _ => congrFun hwires u)).trans hev⟩
      p_started_cmd := fun k w hs =>
        let ⟨op, hc, hfc, hd⟩ := hI.p_started_cmd k w hs
        ⟨op, hc, hcmd_mono w k op hfc, hd⟩
      p_openStarted := fun k w r ho =>
        let ⟨hr, hov, hz⟩ := hI.p_openStarted k w r ho
        ⟨hr, by
          cases x <;> dsimp only [sF', AuthGMWState.onInput] <;> split_ifs <;>
            dsimp only <;> first | exact hov | (split_ifs <;> first | rfl | exact hov),
          hz⟩ }
  obtain ⟨ho, hp⟩ := party_onInput_eq hI i x (coinAt ω) (hsh (coinAt ω))
  simp only [show cap κ = c from rfl, ite_eq_right hi, mkReal, ho, hp, sF',
    hI.mkHM_congr_party (coinAt ω) rfl (fun u _ => congrFun (hacc _) u)
      (fun k w _ => congrFun (hsh _ k) w) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  rfl

/-! ### Outer-network steps: `initZero`, `startWire`, `finishAndShare`, `finalizeWire` -/

private theorem step_initZero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF)) :
    StepOK cap κ C (.inr (.inr (.inl (.initZero i)))) (sS, sF) := by
  set c := cap κ
  cases hz : (sS.party i).zeroCommitted with
  | true =>
    exact stepOK_net_det (by simp only [agmwSimNet, ite_eq_right hi, hz, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, agmwSimRun_pure])
      (fun _ => by simp only [agmwRealNetStep, ite_eq_right hi, mkParty, hz, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | false =>
    have hS1 := simCommit_eq_setBankBit hI i (agmwSlotZero_lt c) (by simp [hz])
    let p' := { sS.party i with zeroCommitted := true }
    let pt' := Function.update sS.party i p'
    let hm' := sS.hm.setBankBit i agmwSlotZero false
    have hInv' : Inv c C (⟨pt', hm'⟩, sF) :=
      inv_same_wire_upd hI rfl (fun k => (bank_cap_set ..).trans (hI.hm_cap k))
        (bank_bits_false_set hI.hm_bits_false i _) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ => ⟨rfl, rfl, rfl⟩)
        (hp_os := fun k w r ho => by
          obtain ⟨a, b, d⟩ := hI.p_openStarted k w r
            (agmw_upd_pt sS.party i p' AGMWPartyState.openStarted rfl k ▸ ho)
          refine ⟨a, b, ?_⟩
          by_cases hk : k = i <;> [simp [p', hk]; simpa [pt', hk] using d])
        (hp_sent := fun k w r ho => (agmw_upd_pt sS.party i p' AGMWPartyState.openStarted
          rfl k).symm ▸ hI.p_openSent k w r (agmw_upd_pt sS.party i p' AGMWPartyState.openSent
            rfl k ▸ ho))
        (hp_ol := fun k w r => (congrArg Option.isSome (congrFun (bank_opened_set ..) _)).trans
          ((agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k).symm ▸ hI.p_openLin k w r))
        (hb_occ := slotOcc_setBit hI.b_occ (fun _ => rfl) (fun _ => rfl)
          (fun k => by by_cases hk : k = i <;> simp [p', hk])
          (fun k _ => by simp [agmw_upd_pt sS.party i p' AGMWPartyState.shareCommitted rfl k])
          (fun k w' => by simp [agmw_upd_pt sS.party i p' (fun p => isStartedAnd p w') rfl k])
          (fun m => by simp))
        (hm_req := fun k m =>
          (agmw_upd_pt sS.party i p' (fun p => mulReq p m) rfl k).symm ▸ hI.m_req k m)
        (hm_sr := hI.m_shares_req)
    refine stepOK_net_det (sS' := ⟨pt', hm'⟩) (sF' := sF)
      (by simp only [agmwSimNet, ite_eq_right hi, hz, Bool.not_false, ↓reduceIte, hS1, pt', p', hm',
        agmwSimRun_pure]) (fun ω => ?_) hInv'
    set f := coinAt ω
    obtain ⟨hsh, hhmP⟩ := mkHM_congr_upd c sS.party i p' sS.hm sF.inputVal f rfl rfl rfl rfl
    simp only [show cap κ = c from rfl, agmwRealNetStep, ite_eq_right hi,
      show (mkParty c sS.party sF f i).zeroCommitted = false from hz,
      Bool.not_false, ↓reduceIte, mkReal]
    rw [mkHM_stepInput_commit hI sF.inputVal f i false (agmwSlotZero_lt c) (by simp [hz]),
      ← hhmP, mkHM_setBankBit (sS := ⟨pt', sS.hm⟩) (bhSlotBit_zero ..)]
    exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl) rfl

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
  have hnsc : (sS.party i).shareCommitted w = false := hI.not_shCom_of_not_started hns
  have hoccL : slotOcc sS.party sS.hm i (agmwSlotLocAnd w) = false := by simp [isStartedAnd, hns]
  have hS1 := simCommit_eq_setBankBit hI i (agmwSlotLocAnd_lt hw) hoccL
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true }
  let pt' := Function.update sS.party i p'
  let hm1 := sS.hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
  let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p')
    (hI.not_ready0_of_not_shCom hnsc) hnsc
    (fun _ h => by simp [p', h])
    (fun w' hs => by
      simp [p', show w' ≠ w from fun e => Bool.noConfusion (hns.symm.trans (e ▸ hs))])
    (fun _ _ => rfl) f rfl rfl
  have hsh (k : Fin 2) : bhShare c pt' iv f k = bhShare c sS.party iv f k := funext fun w' =>
    if hw' : k = i ∧ w' = w then hw'.1 ▸ hw'.2 ▸ by simp [bhShare, pt', p', hnsc]
    else hsh_ne k w' hw'
  set shL := bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotLocAnd w) shL = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit (by
      simp [p', op, shL, iv, hacc, hI.share_of_ready f i hr1, hI.share_of_ready f i hr2])
  have hand : bitsAndHolds (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits
      (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) = true := by
    rw [← hR1, bitsAndHolds,
      mkHM_set_bit_occ hI iv f i (by simp) (by simp [inv_ready_shCom hI i hr1]),
      mkHM_set_bit_occ hI iv f i (by simp) (by simp [inv_ready_shCom hI i hr2]), mkHM_set_bit_self]
    simp [shL]
  have hout2 (m : ℕ) (hsn : (sS.hm.mulSlots m).shares = none) (k : Fin 2) :
      (agmwBank hm2 k).bits (mulOutSlot m) = none := by
    rw [agmw_bank_simProveAnd]
    by_cases hk : k = i <;>
      simpa [hm1, agmwBank, HComMulState.setBankBit, hk] using hI.out_none_of_shares_none hsn k
  have hshAB : (sS.hm.mulSlots (agmwMulAB w)).shares = none :=
    hI.shares_none_of_req_none ((hI.m_req_ab i w).trans (by simp [hns]))
  have hshBA : (sS.hm.mulSlots (agmwMulBA w)).shares = none :=
    hI.shares_none_of_req_none ((hI.m_req_ba i w).trans (by simp [hns]))
  have hR2 : ((mkHM c ⟨pt', hm1⟩ iv f).stepInput i
        (.proveAnd (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w))).2 =
      agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w)
        (mkHM c ⟨pt', hm1⟩ iv f) := by
    simp only [agmwBank] at hand
    simp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HComAndState.andHolds, agmwSimProveAnd, hand, Bool.and_true, decide_eq_true_eq]
    split_ifs <;> rfl
  dsimp only [agmwRealStartWireBody, agmwSimStartWireBody, op, agmwAsAnd, mkReal]
  rw [show (mkParty c sS.party sF f i).share = bhShare c sS.party iv f i from rfl,
    mkHM_stepInput_commit hI iv f i shL (agmwSlotLocAnd_lt hw) hoccL, hR1, hR2, mkHM_simProveAnd,
    hS1, mkHM_reqMul (sS := ⟨pt', hm2⟩)
      (by simp only [hm2, agmw_mul_simProveAnd, hm1, HComMulState.setBankBit, hshAB])
      (hout2 _ hshAB),
    mkHM_reqMul (sS := ⟨pt', hm3⟩)
      (by simp only [hm3, (stepInput_reqMul_mulSlot ..).1, hm2, agmw_mul_simProveAnd, hm1,
        HComMulState.setBankBit, hshBA])
      (fun k => (AuthGMW2OC.bank_reqMul ..).symm ▸ hout2 _ hshBA k)]
  exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl) rfl

private theorem startWire_and_inv {c : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w w₁ w₂ : ℕ} (hw : w < c) (hns : (sS.party i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).deps, (sS.party 0).ready u = true)
    (hcmd : sF.wireCmd w i = some (.gate (.and w₁ w₂))) :
    Inv c C (agmwSimStartWireBody i w (.gate (.and w₁ w₂)) sS, sF) := by
  set op : AuthGMWWireOp 2 := .gate (.and w₁ w₂)
  have hw1 := (hI.p_ready_lt 0 w₁ (hdeps w₁ (by simp [op, AuthGMWWireOp.deps]))).1
  have hw2 := (hI.p_ready_lt 0 w₂ (hdeps w₂ (by simp [op, AuthGMWWireOp.deps]))).1
  have hnsc : (sS.party i).shareCommitted w = false := hI.not_shCom_of_not_started hns
  have hnr0 : (sS.party 0).ready w = false := hI.not_ready0_of_not_shCom hnsc
  have hS1 := simCommit_eq_setBankBit hI i (agmwSlotLocAnd_lt hw) (by simp [isStartedAnd, hns])
  let hm1 := sS.hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
  have hmul2 : hm2.mulSlots = sS.hm.mulSlots := agmw_mul_simProveAnd ..
  have hcap2 : hm2.cap = 6 * c + 1 :=
    (congrArg HComState.cap (agmw_bank_simProveAnd ..)).trans
      ((bank_cap_set ..).trans (hI.hm_cap 0))
  have hrAB : (sS.hm.mulSlots (agmwMulAB w)).req i = none := (hI.m_req_ab i w).trans (by simp [hns])
  have hrBA : (sS.hm.mulSlots (agmwMulBA w)).req i = none := (hI.m_req_ba i w).trans (by simp [hns])
  let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
  have hreq3 (m' : ℕ) (k : Fin 2) : (hm3.mulSlots m').req k =
      if m' = agmwMulAB w ∧ k = i then some (agmwSpecAB w w₁ w₂) else (sS.hm.mulSlots m').req k :=
    (stepInput_reqMul_req (hm := hm2) i (agmwMulAB w) (agmwSpecAB w w₁ w₂)
      (hcap2 ▸ agmwMulAB_lt hw) (hcap2 ▸ agmwSpecAB_inBounds hw hw1 hw2) (hmul2.symm ▸ hrAB) m'
      k).trans (by rw [hmul2])
  have hcap3 : hm3.cap = 6 * c + 1 :=
    (congrArg HComState.cap (AuthGMW2OC.bank_reqMul ..)).trans hcap2
  let hm4 := (hm3.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2
  have hreq4 (m' : ℕ) (k : Fin 2) : (hm4.mulSlots m').req k =
      if m' = agmwMulBA w ∧ k = i then some (agmwSpecBA w w₁ w₂) else (hm3.mulSlots m').req k :=
    stepInput_reqMul_req (hm := hm3) i (agmwMulBA w) (agmwSpecBA w w₁ w₂)
      (hcap3 ▸ agmwMulBA_lt hw) (hcap3 ▸ agmwSpecBA_inBounds hw hw1 hw2)
      (by simp only [hreq3, mulAB_ne_ba.symm, false_and, ↓reduceIte, hrBA]) m' k
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true }
  have hbank4 (k : Fin 2) : agmwBank hm4 k = agmwBank hm1 k := by
    simp only [hm4, hm3, AuthGMW2OC.bank_reqMul, hm2, agmw_bank_simProveAnd]
  simp only [agmwSimStartWireBody, op, agmwAsAnd, hS1]
  change Inv c C (⟨Function.update sS.party i p', hm4⟩, sF)
  refine hI.of_upd_wire hnr0 (by
      simp only [hm4, hm3, stepInput_reqMul_corrupt, hm2, agmwSimProveAnd]
      split <;> rfl)
    (fun k => (congrArg HComState.cap (hbank4 k)).trans ((bank_cap_set ..).trans (hI.hm_cap k)))
    (fun k id b hb => bank_bits_false_set hI.hm_bits_false i _ k id b (hbank4 k ▸ hb))
    (fun k w' r => (congrArg (fun b => b.opened (agmwLinOpen w' r)) (hbank4 k)).trans
      (congrFun (bank_opened_set ..) _))
    (fun m => by
      simp only [hm4, hm3, (stepInput_reqMul_mulSlot ..).1, (stepInput_reqMul_mulSlot ..).2.1,
        (stepInput_reqMul_mulSlot ..).2.2, hmul2, and_self])
    rfl rfl rfl rfl rfl rfl
    (fun _ h => Function.update_of_ne h _ _) (fun _ h => Function.update_of_ne h _ _)
    (fun _ _ => rfl) (fun _ => by simp [p']) (fun _ => ⟨op, by simp [p'], hcmd, hdeps⟩)
    (fun hs => by simp [p', hnsc] at hs)
    (slotOcc_setBit (id₀ := agmwSlotLocAnd w) hI.b_occ (fun k => congrArg HComState.bits (hbank4 k))
      (fun m => by simp only [hm4, hm3, (stepInput_reqMul_mulSlot ..).2.1, hmul2])
      (fun k => by simp [agmw_upd_pt sS.party i p' AGMWPartyState.zeroCommitted rfl k])
      (fun k w' => by simp [agmw_upd_pt sS.party i p' AGMWPartyState.shareCommitted rfl k])
      (fun k w' => by
        by_cases h : k = i ∧ w' = w
        · simp [h.1, h.2, p', op, isStartedAnd, agmwAsAnd]
        · rw [ite_eq_right fun e =>
            h ⟨e.1, Nat.mul_left_cancel (by decide : 0 < 6) (Nat.add_right_cancel e.2)⟩]
          exact if hk : k = i then by
            simp [hk, p', isStartedAnd, show w' ≠ w from fun e => h ⟨hk, e⟩]
          else by simp [hk])
      (fun m => mulOutSlot_ne_locAnd m _))
    (m_req_of_mulCases
      (fun k w' => by
        rw [hreq4, hreq3, ite_eq_right fun h => mulAB_ne_ba h.1, mulReq_ab]
        by_cases h : w' = w ∧ k = i
        · simp [h.1, h.2, p', op, agmwAsAnd]
        · rw [ite_eq_right fun e => h ⟨Nat.mul_left_cancel (by decide : 0 < 4) e.1, e.2⟩,
            hI.m_req_ab k w']
          exact if hk : k = i then by simp [hk, p', show w' ≠ w from fun e => h ⟨e, hk⟩]
          else by simp [hk])
      (fun k w' => by
        rw [hreq4, hreq3, mulReq_ba]
        by_cases h : w' = w ∧ k = i
        · simp [h.1, h.2, p', op, agmwAsAnd]
        · rw [ite_eq_right fun e =>
              h ⟨Nat.mul_left_cancel (by decide : 0 < 4) (Nat.add_right_cancel e.1), e.2⟩,
            ite_eq_right fun e => mulAB_ne_ba e.1.symm, hI.m_req_ba k w']
          exact if hk : k = i then by simp [hk, p', show w' ≠ w from fun e => h ⟨e, hk⟩]
          else by simp [hk])
      (fun k w' r => by
        rw [mulReq_pad, agmw_upd_pt sS.party i p' AGMWPartyState.openStarted rfl k, ← hI.m_req_pad,
          hreq4, hreq3, ite_eq_right fun h => mulBA_ne_pad h.1.symm,
          ite_eq_right fun h => mulAB_ne_pad h.1.symm]))
    (fun m hs => by
      have h1 : m ≠ agmwMulBA w := fun e => by cases (e ▸ hI.shares_none_of_req_none hrBA) ▸ hs
      have h2 : m ≠ agmwMulAB w := fun e => by cases (e ▸ hI.shares_none_of_req_none hrAB) ▸ hs
      simpa only [hreq4, hreq3, h1, h2, false_and, ↓reduceIte] using hI.m_shares_req m hs)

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
  dsimp only at hnsc hnr0
  have hS1 := simCommit_eq_setBankBit hI i (agmwSlotShare_lt hw) (by simp [hnsc])
  let p' := { sS.party i with
    wireCmd := Function.update (sS.party i).wireCmd w (some op)
    started := Function.update (sS.party i).started w true
    shareCommitted := Function.update (sS.party i).shareCommitted w true }
  let pt' := Function.update sS.party i p'
  let hm1 := sS.hm.setBankBit i (agmwSlotShare w) false
  set sh := agmwLocalShare i (fun u => iv u i) (bhShare c sS.party iv f i) w op
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p') hnr0 hnsc
    (fun _ h => by simp [p', h])
    (fun w' hs => by
      simp [p', show w' ≠ w from fun e => Bool.noConfusion (hns.symm.trans (e ▸ hs))])
    (fun _ h => by simp [p', h]) f rfl rfl
  have hsh_w : bhShare c pt' iv f i w = sh := by
    have hacc' : bhAcc c pt' iv f = bhAcc c sS.party iv f := hacc
    simp only [bhShare, pt', p', Function.update_self, ↓reduceIte, hacc', evalShareI, hnoAnd, sh]
    have hsd : ∀ u ∈ op.deps, agmwPickShare i (bhAcc c sS.party iv f u) =
        bhShare c sS.party iv f i u := fun u hu => (hI.share_of_ready f i (hdeps u hu)).symm
    rcases op with _ | (_ | w₁ | ⟨w₁, w₂⟩ | ⟨_, _⟩)
    · rfl
    · rfl
    · simp [agmwLocalShare, hsd w₁ (by simp [AuthGMWWireOp.deps])]
    · simp [agmwLocalShare, hsd w₁ (by simp [AuthGMWWireOp.deps]),
        hsd w₂ (by simp [AuthGMWWireOp.deps])]
    · rfl
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotShare w) sh = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit ((bhSlotBit_share ..).trans hsh_w)
  have hbw : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare w) = some sh :=
    hR1 ▸ mkHM_set_bit_self i (agmwSlotShare w) sh
  have hbd : ∀ u ∈ op.deps,
      (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare u) =
        some (bhShare c sS.party iv f i u) := fun u hu => by
    have hscu := inv_ready_shCom hI i (hdeps u hu)
    have hne : u ≠ w := fun e => Bool.noConfusion (hnr0.symm.trans (e ▸ hdeps u hu))
    rw [← hR1, mkHM_set_bit_occ hI iv f i (by simp [hne]) (by simp [hscu]), bhSlotBit_share]
  simp only [agmwRealStartWireBody, agmwSimStartWireBody, mkReal, hnoAnd]
  rw [show agmwLocalShare i (mkParty c sS.party sF f i).inputVal
      (mkParty c sS.party sF f i).share w op = sh from rfl,
    mkHM_stepInput_commit hI iv f i sh (agmwSlotShare_lt hw) (by simp [hnsc]), hR1, hS1]
  refine Prod.ext (mkParty_upd (fun k hk => funext fun w' => hsh_ne k w' fun e => hk e.1)
    (bhShare_update_pt hsh_ne hsh_w)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl) ?_
  rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩
  · rfl
  · have hall : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).allCommitted ids = true := by
      rw [HComState.allCommitted, List.all_eq_true]
      intro id hid
      rcases agmwGateOpen_mem hgo id hid with rfl | ⟨u, hu, rfl⟩ <;> [simp [hbw]; simp [hbd u hu]]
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
  dsimp only at hnsc hnr0
  have hS1 := simCommit_eq_setBankBit hI i (agmwSlotShare_lt hw) (by simp [hnsc])
  let hm1 := sS.hm.setBankBit i (agmwSlotShare w) false
  let hm2 := match agmwGateOpen i w op with
    | some (ids, exp) => agmwSetBankOpened hm1 i ids exp | none => hm1
  have h2 : hm2.corrupt = sS.hm.corrupt ∧ hm2.mulSlots = sS.hm.mulSlots ∧
      (∀ k, (agmwBank hm2 k).bits = (agmwBank hm1 k).bits) ∧
      (∀ k, (agmwBank hm2 k).cap = (agmwBank hm1 k).cap) ∧
      (∀ k w' r, (agmwBank hm2 k).opened (agmwLinOpen w' r) =
        (agmwBank sS.hm k).opened (agmwLinOpen w' r)) := by
    rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩ <;> simp only [hm2, hgo]
    · exact ⟨rfl, rfl, fun _ => trivial, fun _ => trivial,
        fun _ _ _ => congrFun (bank_opened_set ..) _⟩
    · exact ⟨rfl, rfl, fun _ => bank_setOpened_bits .., fun _ => bank_setOpened_cap ..,
        fun k w' r => (bank_setOpened_ne hm1 i k exp (agmwGateOpen_ne_linOpen hgo).symm).trans
          (congrFun (bank_opened_set ..) _)⟩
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
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, Bool.false_eq_true, ↓reduceIte,
        agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | true =>
    obtain ⟨⟨⟨hw, _⟩, hns⟩, hdeps_i⟩ := by
      simpa [agmwStartWireGuard, Bool.not_eq_true'] using hg
    have hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true := fun u hu =>
      (hI.ready_eq i u).symm.trans (hdeps_i u hu)
    have hib : op.inBounds c = true :=
      (AuthGMWWireOp.inBounds_iff_deps c op).mpr fun u hu => (hI.p_ready_lt 0 u (hdeps u hu)).1
    have hq : sF.onBackdoor (.queryWire w op) =
        (.wireStatus (fun k => op.inBounds c && decide (sF.wireCmd w k = some op))
          (sF.wires w).isSome sF.aborted, sF) := by
      simp [AuthGMWState.onBackdoor, show sF.cap = c from hI.f_cap, hw]
    by_cases hcmd : sF.wireCmd w i = some op
    · refine stepOK_net_det (sS' := agmwSimStartWireBody i w op sS) (sF' := sF)
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, hq, PMF.pure_bind, agmwWireVote, hib, hcmd, decide_true, Bool.and_self,
          agmwSimRun_pure]) (fun ω => ?_) ?_
      · simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, mkParty_wireCmd, hcmd,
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
    · exact stepOK_net_det
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, hq, PMF.pure_bind, agmwWireVote, hib, hcmd, decide_false, Bool.and_false,
          Bool.false_eq_true, agmwSimRun_pure])
        (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, mkParty_wireCmd,
          hcmd, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mkReal]) hI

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
  have hreq0 (m : ℕ) (sp : MulSpec) (hs : (sS.hm.mulSlots m).shares.isSome = true)
      (ri : (sS.hm.mulSlots m).req i = some sp) : (sS.hm.mulSlots m).req 0 = some sp := by
    obtain ⟨_, r0, r1⟩ := hI.m_shares_req m hs
    fin_cases i <;> simp_all
  have hrAB := hreq0 _ (agmwSpecAB w w₁ w₂) hs1
    ((hI.m_req_ab i w).trans (by simp [hst, hcmdS, agmwAsAnd]))
  have hrBA := hreq0 _ (agmwSpecBA w w₁ w₂) hs2
    ((hI.m_req_ba i w).trans (by simp [hst, hcmdS, agmwAsAnd]))
  obtain ⟨hacc, hsh_ne, hhmP⟩ := mkReal_upd_wire_ctx hI (p' := p')
    (hI.not_ready0_of_not_shCom hnsc) hnsc
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [p', h]) f rfl rfl
  have hs1' : bhShare c sS.party iv f i w₁ = agmwPickShare i (bhAcc c sS.party iv f w₁) :=
    hI.share_of_ready f i hr1
  have hs2' : bhShare c sS.party iv f i w₂ = agmwPickShare i (bhAcc c sS.party iv f w₂) :=
    hI.share_of_ready f i hr2
  have hsh_w : bhShare c pt' iv f i w = sh := by
    dsimp only [bhShare]
    rw [show bhAcc c pt' iv f = bhAcc c sS.party iv f from hacc]
    simp only [pt', p', Function.update_self, ↓reduceIte, hcmdS, evalShareI, agmwAsAnd, sh, u1, u2,
      bhMulShares_cross c sS iv f (Or.inl (by simp [agmwMulAB])) hrAB rfl rfl,
      bhMulShares_cross c sS iv f (Or.inr (by simp [agmwMulBA])) hrBA rfl rfl, hs1', hs2']
    fin_cases i <;> simp [agmwPickShare]
  have hR1 : (mkHM c sS iv f).setBankBit i (agmwSlotShare w) sh = mkHM c ⟨pt', hm1⟩ iv f :=
    hhmP ▸ mkHM_setBankBit ((bhSlotBit_share ..).trans hsh_w)
  have hbm : ∀ m, (sS.hm.mulSlots m).delivered i = true →
      (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (mulOutSlot m) =
        some (agmwPickShare i (bhMulShares c sS iv f m)) := fun m hd => by
    have ho : (sS.hm.mulSlots m).outCommitted i = true := by
      have := hI.m_deliv_out m i hd
      fin_cases i <;> simp_all
    rw [← hR1, mkHM_set_bit_occ hI iv f i (by simp) (by simp [ho]), bhSlotBit_mulOut]
  have hbw : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotShare w) = some sh :=
    hR1 ▸ mkHM_set_bit_self i (agmwSlotShare w) sh
  have hbL : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwSlotLocAnd w) =
      some (bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂) := by
    rw [← hR1, mkHM_set_bit_occ hI iv f i (by simp) (by simp [isStartedAnd, hst, hcmdS, agmwAsAnd])]
    simp [hcmdS, hs1', hs2']
  have hall : (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).allCommitted (agmwLinAnd w) = true := by
    simp [HComState.allCommitted, agmwLinAnd, hbw, hbL, mulOutSlot_ab w ▸ hbm _ hd1,
      mulOutSlot_ba w ▸ hbm _ hd2]
  have hx : xorBits (agmwBank (mkHM c ⟨pt', hm1⟩ iv f) i).bits (agmwLinAnd w) = false := by
    simp only [xorBits, agmwLinAnd, List.foldl, hbw, hbL, mulOutSlot_ab w ▸ hbm _ hd1,
      mulOutSlot_ba w ▸ hbm _ hd2, Option.getD_some, sh, u1, u2]
    cases (bhShare c sS.party iv f i w₁ && bhShare c sS.party iv f i w₂) <;>
      cases agmwPickShare i (bhMulShares c sS iv f (agmwMulAB w)) <;>
      cases agmwPickShare i (bhMulShares c sS iv f (agmwMulBA w)) <;> rfl
  refine Prod.ext (mkParty_upd (fun k hk => funext fun w' => hsh_ne k w' fun e => hk e.1)
    (bhShare_update_pt hsh_ne hsh_w)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl) ?_
  rw [mkHM_stepInput_commit hI iv f i sh (agmwSlotShare_lt hw) (by simp [hnsc]), hR1,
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
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, Bool.false_eq_true, ↓reduceIte,
        agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, Bool.false_eq_true,
        ↓reduceIte, mkReal]) hI
  | true =>
    obtain ⟨⟨⟨hw, _⟩, hst⟩, hnsc⟩ := by simpa [agmwFinishAndGuard, Bool.not_eq_true'] using hg
    obtain ⟨op, hcmdS, hcmdF, hdeps⟩ := hI.p_started_cmd i w hst
    dsimp only at hcmdS hcmdF hdeps
    rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
    · refine stepOK_net_det ?_ (fun ω => ?_) hI
      · simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, hcmdS]
        rcases op with _ | (_ | _ | _ | _) <;> simp only [agmwAsAnd] at ha ⊢ <;>
          first | exact agmwSimRun_pure .. | cases ha
      · simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte, mkReal]
        rcases op with _ | (_ | _ | _ | _) <;> simp only [mkParty, hcmdF, agmwAsAnd] at ha ⊢
        cases ha
    · rcases agmwAsAnd_eq_some_iff.mp ha with rfl
      cases hu1S : agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1 <;>
        cases hu2S : agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1
      on_goal 4 =>
        obtain ⟨hlt1, hd1, _, hs1, _⟩ := agmw_extractMulShare_some hu1S
        obtain ⟨hlt2, hd2, _, hs2, _⟩ := agmw_extractMulShare_some hu2S
        have hS1 := simCommit_eq_setBankBit hI i (agmwSlotShare_lt hw) (by simp [hnsc])
        let p' := { sS.party i with
          shareCommitted := Function.update (sS.party i).shareCommitted w true }
        let hm2 := agmwSetBankOpened (sS.hm.setBankBit i (agmwSlotShare w) false)
          i (agmwLinAnd w) false
        refine stepOK_net_det (sS' := ⟨Function.update sS.party i p', hm2⟩) (sF' := sF)
          (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, hcmdS, hu1S, hu2S, hS1,
            p', hm2, agmwSimRun_pure]) (fun ω => ?_)
          (hI.of_upd_wire (hI.not_ready0_of_not_shCom hnsc) rfl
            (fun k => (bank_setOpened_cap ..).trans ((bank_cap_set ..).trans (hI.hm_cap k)))
            (fun k id b hb =>
              bank_bits_false_set hI.hm_bits_false i _ k id b ((bank_setOpened_bits ..) ▸ hb))
            (fun k w' r =>
              (bank_setOpened_ne _ i k false (agmwLinAnd_ne_linOpen w w' r).symm).trans
                (congrFun (bank_opened_set ..) _))
            (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => Function.update_of_ne h _ _)
            (fun _ => hst) (fun _ => ⟨_, hcmdS, hcmdF, hdeps⟩) (fun _ _ => ⟨hd1, hd2⟩)
            (slotOcc_setShare hI.b_occ (fun _ => bank_setOpened_bits ..) (fun _ => rfl) rfl rfl
              (fun _ => rfl))
            (fun k m =>
              (agmw_upd_pt sS.party i p' (fun p => mulReq p m) rfl k).symm ▸ hI.m_req k m)
            hI.m_shares_req)
        set f := coinAt ω
        simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte, mkParty_wireCmd,
          hcmdF, mkHM_extractMulShare_some f hlt1 hd1 (by simp [hs1]),
          mkHM_extractMulShare_some f hlt2 hd2 (by simp [hs2]), mkReal]
        exact finishAnd_body_real hI hw hst hnsc hcmdS (hdeps w₁ (by simp [AuthGMWWireOp.deps]))
          (hdeps w₂ (by simp [AuthGMWWireOp.deps])) hd1 hd2 (by simp [hs1]) (by simp [hs2]) f
      all_goals
        refine stepOK_net_det (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, hcmdS,
          hu1S, hu2S, agmwSimRun_pure]) (fun ω => ?_) hI
        simp only [hc, agmwRealNetStep, ite_eq_right hi, hgR, hg, ↓reduceIte, mkParty_wireCmd,
          hcmdF, mkReal]
        first
        | simp [mkHM_extractMulShare_none _ hu1S]
        | rw [mkHM_extractMulShare_none _ hu2S]
          cases agmwExtractMulShare _ <;> rfl

private theorem finalizeWire_inv {c : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {w : ℕ} {op : AuthGMWWireOp 2} {v : Bool} (hw : w < c) (hnr0 : (sS.party 0).ready w = false)
    (hsc0 : (sS.party 0).shareCommitted w = true) (hsc1 : (sS.party 1).shareCommitted w = true)
    (hcS0 : (sS.party 0).wireCmd w = some op) (hcS1 : (sS.party 1).wireCmd w = some op)
    (hdeps : ∀ u ∈ op.deps, (sS.party 0).ready u = true) (hv : sF.evalWireOp w op = some v) :
    Inv c C ({ sS with party := agmwSetReady C w sS.party },
      { sF with wires := fun w' => if w' = w then some v else sF.wires w' }) := by
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hne {u} (hu : (sS.party 0).ready u = true) : u ≠ w :=
    fun e => Bool.noConfusion (hnr0.symm.trans (e ▸ hu))
  have hev_eq (w' : ℕ) (op' : AuthGMWWireOp 2)
      (hd : ∀ u ∈ op'.deps, (sS.party 0).ready u = true) :
      ({ sF with wires := fun u => if u = w then some v else sF.wires u }).evalWireOp w' op' =
        sF.evalWireOp w' op' :=
    evalWireOp_congr (fun _ => rfl) fun u hu => by simp [hne (hd u hu)]
  have hsr : agmwSetReady C w sS.party =
      fun k => { sS.party k with ready := Function.update (sS.party k).ready w true } :=
    funext fun k => agmwSetReady_of_notMem (hall k)
  have hro_eq := hsr ▸ readyOp_setReady h0 hcS0
  have hrm (k : Fin 2) {u : ℕ} (hu : (sS.party k).ready u = true) :
      Function.update (sS.party k).ready w true u = true := by
    by_cases huw : u = w <;> simp [huw, hu]
  rw [hsr]
  refine { hI with
    f_ready := fun k w' =>
      if hw' : w' = w then by simp only [hw', Function.update_self, ↓reduceIte, Option.isSome_some]
      else by simpa only [Function.update_of_ne hw', ite_eq_right hw'] using hI.f_ready k w'
    f_opened_wire := fun k w' ho =>
      if hw' : w' = w then by simp only [hw', ↓reduceIte, Option.isSome_some]
      else by simpa only [ite_eq_right hw'] using hI.f_opened_wire k w' ho
    f_ready_eval := fun w' hr => by
      by_cases hw' : w' = w
      · subst hw'
        exact ⟨op, v, hcS0, hcS1, by simp, (hev_eq w' op hdeps).trans hv⟩
      · have hr0 : (sS.party 0).ready w' = true := by
          simpa only [Function.update_of_ne hw'] using hr
        obtain ⟨op', v', c0, c1, hv', hev'⟩ := hI.f_ready_eval w' hr0
        dsimp only at c0 c1 hv'
        obtain ⟨_, hd'⟩ := by simpa [c0] using inv_shCom_cmd hI (inv_ready_shCom hI 0 hr0)
        exact ⟨op', v', c0, c1, by simpa only [ite_eq_right hw'] using hv',
          (hev_eq w' op' hd').trans hev'⟩
    p_ready_lt := fun k w' =>
      if hw' : w' = w then fun _ => by
        subst hw'
        fin_cases k <;> exact ⟨hw, by assumption⟩
      else by simpa only [Function.update_of_ne hw'] using hI.p_ready_lt k w'
    p_started_cmd := fun k w' hs =>
      let ⟨op', hc, hfc, hd⟩ := hI.p_started_cmd k w' hs
      ⟨op', hc, hfc, fun u hu => hrm 0 (hd u hu)⟩
    p_openStarted := fun k w' r ho =>
      let ⟨a, b, d⟩ := hI.p_openStarted k w' r ho
      ⟨hrm k a, b, d⟩
    dag := by
      obtain ⟨d, hlt, hd⟩ := hI.dag
      have hrc : readyCard c
          (fun k => { sS.party k with ready := Function.update (sS.party k).ready w true }) =
          readyCard c sS.party + 1 := by
        rw [readyCard, readyCard, ← Finset.card_insert_of_notMem (a := ⟨w, hw⟩) (by simp [hnr0])]
        exact congrArg Finset.card (Finset.ext fun u => by
          by_cases hu : u.val = w <;> simp [Fin.ext_iff, hu])
      refine ⟨Function.update d w (readyCard c sS.party), fun w' hr => ?_, fun w' op' hro => ?_⟩
      · if hw' : w' = w then simp [hrc, hw']
        else simpa [hrc, hw'] using Nat.lt_succ_of_lt (hlt w'
          (by simpa only [Function.update_of_ne hw'] using hr))
      · rw [hro_eq] at hro
        intro u hu
        by_cases hw' : w' = w
        · rcases Option.some.inj (by simpa [hw'] using hro) with rfl
          simp [hw', hne (hdeps u hu), hlt u (hdeps u hu)]
        · rw [Function.update_of_ne hw'] at hro
          simp [hw', hne (hI.readyOp_isSome u ▸ hI.readyOp_closed hro u hu), hd w' op' hro u hu] }

private theorem step_finalizeWire {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (op : AuthGMWWireOp 2) :
    StepOK cap κ C (.inr (.inr (.inl (.finalizeWire w op)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hcan (f : ℕ → Bool) (i : Fin 2) :
      agmwCanFinalizePure c i (mkParty c sS.party sF f i) (mkHM c sS sF.inputVal f) w op =
        agmwCanFinalizePure c i (sS.party i) sS.hm w op := by
    by_cases hsc : (sS.party i).shareCommitted w = true
    · obtain ⟨_, hcS, hcF, _⟩ := inv_shCom_cmd hI hsc
      have hp := mkHM_pubEq c sS sF.inputVal f
      simp only [agmwCanFinalizePure, agmwFinalizeGuard, agmwCheckPeerPure, mkParty, hsc, hcS, hcF]
      rcases agmwAsAnd op with _ | ⟨_, _⟩ <;> cases agmwGateOpen (1 - i) w op <;>
        simp only [hp.queryCommit_eq, hp.queryOpen_eq, hp.queryAnd_eq]
    · simp [agmwCanFinalizePure, agmwFinalizeGuard, mkParty, hsc]
  cases hok : agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op &&
      agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op with
  | false =>
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, ite_eq_right h0, ite_eq_right h1, hok, Bool.false_eq_true,
        ↓reduceIte, ite_self, agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right h0, ite_eq_right h1, hcan, hok,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | true =>
    obtain ⟨⟨⟨⟨⟨⟨hw, hab0⟩, hnr0⟩, hsc0⟩, hcS0⟩, _⟩, ⟨⟨⟨⟨_, _⟩, hsc1⟩, hcS1⟩, _⟩⟩ := by
      simpa [agmwCanFinalizePure, agmwFinalizeGuard, Bool.not_eq_true'] using hok
    obtain ⟨hcF0, hdeps⟩ := by simpa [hcS0] using inv_shCom_cmd hI hsc0
    obtain ⟨hcF1, _⟩ := by simpa [hcS1] using inv_shCom_cmd hI hsc1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((AuthGMWState.evalWireOp_isSome_iff_deps sF w op).mpr (match op, hcF0, hcF1, hdeps with
        | .input 0, h0', _, _ => hI.f_inVal_some 0 w h0'
        | .input 1, _, h1', _ => hI.f_inVal_some 1 w h1'
        | .gate _, _, _, hd => fun u hu => hI.f_ready 0 u ▸ hd u hu))
    let sF' := { sF with wires := fun w' => if w' = w then some v else sF.wires w' }
    have hdel : (sF.onBackdoor (.deliverWire w op)).2 = sF' := by
      rw [AuthGMWState.onBackdoor, ite_eq_left ⟨hI.f_cap ▸ hw, hI.f_cap ▸
        (AuthGMWWireOp.inBounds_iff_deps c op).mpr fun u hu => (hI.p_ready_lt 0 u (hdeps u hu)).1,
        congrArg (!·) ((hI.f_aborted 0).symm.trans hab0),
        by simp [← Option.not_isSome, ← hI.f_ready 0 w, hnr0],
        fun k => by fin_cases k <;> assumption⟩, hv]
    let pt' : Fin 2 → AGMWPartyState :=
      fun k => { sS.party k with ready := Function.update (sS.party k).ready w true }
    have hpt : agmwSetReady C w sS.party = pt' := funext fun k => agmwSetReady_of_notMem (hall k)
    refine stepOK_net_det (sS' := { sS with party := pt' }) (sF' := sF')
      (by simp only [hc, agmwSimNet, ite_eq_right (fun h : 0 ∈ C ∧ 1 ∈ C => h0 h.1),
        ite_eq_right h0, ite_eq_right h1, hok, ↓reduceIte, agmwSubmitCorruptVote, agmwSimRun_bind,
        agmwSimRun_pure, agmwSimRun_back, hdel, hpt, PMF.pure_bind])
      (fun ω => ?_)
      (hpt ▸ finalizeWire_inv h0 h1 hI hw hnr0 hsc0 hsc1 hcS0 hcS1 hdeps hv)
    set f := coinAt ω
    have hacc (u : ℕ) (hu : (sS.party 0).ready u = true) :
        bhAcc c pt' sF.inputVal f u = bhAcc c sS.party sF.inputVal f u := by
      rw [bhAcc, bhAcc, ← hpt, readyOp_setReady h0 hcS0]
      exact readySharesFuel_update_of_isSome (by simp [readyOp, hnr0])
        (fun _ _ => hI.readyOp_closed) c u (hI.readyOp_isSome u ▸ hu)
    have hsh (k : Fin 2) : bhShare c pt' sF.inputVal f k = bhShare c sS.party sF.inputVal f k :=
      funext fun w' => by
        by_cases hsc : (sS.party k).shareCommitted w' = true
        · obtain ⟨_, hc, _, hd⟩ := inv_shCom_cmd hI hsc
          simpa only [bhShare, pt', hsc, ↓reduceIte, hc] using
            evalShareI_congr rfl (fun u hu => hacc u (hd u hu)) fun _ => ⟨rfl, rfl⟩
        · simp only [bhShare, pt', hsc, Bool.false_eq_true, ↓reduceIte]
    simp only [hc, agmwRealNetStep, ite_eq_right h0, ite_eq_right h1, hcan, hok, ↓reduceIte, mkReal]
    refine Prod.ext (funext fun k => ?_) (hI.mkHM_congr_party (sS' := { sS with party := pt' }) f
      rfl hacc (fun k w' _ => congrFun (hsh k) w') (fun _ _ _ => rfl) (fun _ _ _ => rfl)).symm
    have hno : sF.opened w k = false := Bool.eq_false_iff.mpr fun ho =>
      Bool.noConfusion ((hI.f_ready 0 w ▸ hI.f_opened_wire k w ho).symm.trans hnr0)
    simp only [agmwSetReady_of_notMem (hall k), mkParty, pt', sF']
    exact AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl
      (funext fun w' => by by_cases hw' : w' = w <;> simp [hw', hno]) rfl

/-! ### Outer-network steps: `startOpen`, `sendOpen`, `finalizeOpen`, `abort` -/

private theorem step_startOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv (cap κ) C (sS, sF))
    (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.startOpen i w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  cases hg : agmwStartOpenGuard c (sS.party i) w r with
  | false =>
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, Bool.false_eq_true, ↓reduceIte,
        agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right hi,
        show agmwStartOpenGuard c (mkParty ..) w r = false from hg, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | true =>
    obtain ⟨⟨⟨⟨hw, _⟩, hr⟩, hz⟩, hnos⟩ := by simpa [agmwStartOpenGuard, Bool.not_eq_true'] using hg
    have hq : sF.onBackdoor (.queryOpen w r) =
        (.openStatus (fun k => sF.openVote w r k) (sF.opened w r) sF.aborted, sF) := by
      simp [AuthGMWState.onBackdoor, show sF.cap = c from hI.f_cap, hw]
    cases hov : sF.openVote w r i with
    | false =>
      exact stepOK_net_det
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, hq, PMF.pure_bind, agmwOpenVote, hov, Bool.false_eq_true,
          agmwSimRun_pure])
        (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right hi,
          show (mkParty c sS.party sF _ i).openVote w r = false from hov, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, mkReal]) hI
    | true =>
      have hrn : (sS.hm.mulSlots (agmwMulPad w r)).req i = none :=
        (hI.m_req_pad i w r).trans (by simp [hnos])
      have hshn := hI.shares_none_of_req_none hrn
      let hm' := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2
      have hbank (k : Fin 2) : agmwBank hm' k = agmwBank sS.hm k := AuthGMW2OC.bank_reqMul ..
      have hreq := stepInput_reqMul_req i (agmwMulPad w r) (agmwSpecPad w r)
        ((show sS.hm.cap = 6 * c + 1 from hI.hm_cap 0) ▸ agmwMulPad_lt hw r)
        ((show sS.hm.cap = 6 * c + 1 from hI.hm_cap 0) ▸ agmwSpecPad_inBounds hw r) hrn
      let p' := { sS.party i with openStarted := agmwUpd2 (sS.party i).openStarted w r true }
      refine stepOK_net_det (sS' := ⟨Function.update sS.party i p', hm'⟩) (sF' := sF)
        (by simp only [hc, agmwSimNet, ite_eq_right hi, hg, ↓reduceIte, agmwSimRun_bind,
          agmwSimRun_back, hq, PMF.pure_bind, agmwOpenVote, hov, p', hm', agmwSimRun_pure])
        (fun ω => ?_)
        (inv_same_wire_upd hI (stepInput_reqMul_corrupt ..)
          (fun k => hbank k ▸ hI.hm_cap k)
          (fun k id b hb => hI.hm_bits_false k id b (hbank k ▸ hb))
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => stepInput_reqMul_mulSlot ..)
          (hp_os := fun k w' r' ho => by
            rw [agmw_upd_pt sS.party i p' AGMWPartyState.zeroCommitted rfl k]
            rw [upd_agmwUpd2_eq (f := AGMWPartyState.openStarted) rfl] at ho
            if h : k = i ∧ w' = w ∧ r' = r then exact h.1 ▸ h.2.1 ▸ h.2.2 ▸ ⟨hr, hov, hz⟩
            else exact hI.p_openStarted k w' r' (by simpa only [ite_eq_right h] using ho))
          (hp_sent := fun k w' r' ho => by
            obtain ⟨a, b, d⟩ := hI.p_openSent k w' r'
              (agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k ▸ ho)
            refine ⟨a, ?_, d⟩
            rw [upd_agmwUpd2_eq (f := AGMWPartyState.openStarted) rfl]
            split_ifs <;> first | rfl | exact b)
          (hp_ol := fun k w' r' =>
            hbank k ▸ ((agmw_upd_pt sS.party i p' AGMWPartyState.openSent rfl k).symm ▸
              hI.p_openLin k w' r'))
          (hb_occ := slotOcc_congr_upd hI.b_occ (fun k => congrArg HComState.bits (hbank k))
            rfl rfl rfl rfl (fun _ => (stepInput_reqMul_mulSlot ..).2.1))
          (hm_req := m_req_of_mulCases
            (fun k w' => by
              rw [hreq, ite_eq_right fun h => mulAB_ne_pad h.1,
                agmw_upd_pt sS.party i p' (fun p => mulReq p (agmwMulAB w'))
                  (by simp only [mulReq_ab, p']) k, hI.m_req])
            (fun k w' => by
              rw [hreq, ite_eq_right fun h => mulBA_ne_pad h.1,
                agmw_upd_pt sS.party i p' (fun p => mulReq p (agmwMulBA w'))
                  (by simp only [mulReq_ba, p']) k, hI.m_req])
            (fun k w' r' => by
              rw [hreq, mulReq_pad, upd_agmwUpd2_eq (f := AGMWPartyState.openStarted) rfl]
              simp only [mulPad_inj]
              by_cases h : (w' = w ∧ r' = r) ∧ k = i
              · simp only [h.1, h.2, and_self, ↓reduceIte]
              · simpa only [ite_eq_right h, ite_eq_right fun e : k = i ∧ _ => h ⟨e.2, e.1⟩]
                  using hI.m_req_pad k w' r'))
          (hm_sr := fun m hs => by
            have hne : m ≠ agmwMulPad w r := fun e => by cases (e ▸ hshn) ▸ hs
            simpa only [hm', hreq, hne, false_and, ↓reduceIte] using hI.m_shares_req m hs))
      obtain ⟨hsh, hhmP⟩ :=
        mkHM_congr_upd c sS.party i p' hm' sF.inputVal (coinAt ω) rfl rfl rfl rfl
      simp only [hc, agmwRealNetStep, ite_eq_right hi,
        show agmwStartOpenGuard c (mkParty ..) w r = true from hg,
        show (mkParty c sS.party sF (coinAt ω) i).openVote w r = true from hov, Bool.and_self,
        ↓reduceIte, mkReal]
      exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh i).symm
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl)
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
  refine inv_same_wire_open hI rfl
    (fun k => (bank_setOpened_cap ..).trans (hI.hm_cap k))
    (fun k id b hb => hI.hm_bits_false k id b ((bank_setOpened_bits ..) ▸ hb))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, fun _ => bank_setOpened_bits ..⟩
    (hf_op := fun k w' =>
      (agmw_upd_pt sS.party s p' AGMWPartyState.opened rfl k).symm ▸ hI.f_opened k w')
    (hf_opw := hI.f_opened_wire)
    (hp_sent := fun k w' r' ho => by
      rw [agmw_upd_pt sS.party s p' AGMWPartyState.openStarted rfl k]
      rw [upd_agmwUpd2_eq (f := AGMWPartyState.openSent) rfl] at ho
      if h : k = s ∧ w' = w ∧ r' = r then exact h.1 ▸ h.2.1 ▸ h.2.2 ▸ ⟨rfl, hos, hd⟩
      else exact hI.p_openSent k w' r' (by simpa only [ite_eq_right h] using ho))
    (hp_ol := fun k w' r' => by
      rw [upd_agmwUpd2_eq (f := AGMWPartyState.openSent) rfl]
      rcases eq_or_ne k s with rfl | hk
      · if hwr : w' = w ∧ r' = r then
          rcases hwr with ⟨rfl, rfl⟩
          simp only [AuthGMW2OC.bank_setOpened_self, Function.update_self, Option.isSome_some,
            and_self, ↓reduceIte]
        else
          rw [bank_setOpened_ne _ _ _ _ fun e => hwr (agmwLinOpen_inj e)]
          simpa only [true_and, ite_eq_right hwr] using hI.p_openLin s w' r'
      · simpa only [AuthGMW2OC.bank_setOpened_ne _ hk, hk, false_and, ↓reduceIte] using
          hI.p_openLin k w' r')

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
  let p' := { sS.party s with openSent := agmwUpd2 (sS.party s).openSent w r true }
  set sS' := agmwSimSendOpenState w r d sS
  have hacc_s : bhAcc c sS'.party iv f = bhAcc c sS.party iv f := by
    simp only [bhAcc, show readyOp sS'.party = readyOp sS.party from funext fun w' => by
      dsimp only [readyOp, sS', agmwSimSendOpenState]
      rw [agmw_upd_pt sS.party (1 - r) p' AGMWPartyState.ready rfl 0,
        agmw_upd_pt sS.party (1 - r) p' AGMWPartyState.wireCmd rfl 0]]
  have hacc_eq := hacc_s.trans (bhAcc_update_pad sS.party iv ω r hmLt u).symm
  have hsh_eq (k : Fin 2) : bhShare c sS'.party iv f k = bhShare c sS.party iv f' k :=
    funext fun w' => by
      rw [bhShare_update_pad sS.party iv ω r hmLt u k w']
      simp only [bhShare, hacc_s]
      if hk : k = 1 - r then simp only [sS', agmwSimSendOpenState, hk, Function.update_self, f]
      else simp only [sS', agmwSimSendOpenState, Function.update_of_ne hk, f]
  have hpad_eq (w' : ℕ) (r' : Fin 2) : bhPad c sS' iv f w' r' = bhPad c sS iv f' w' r' := by
    by_cases hwr : w' = w ∧ r' = r
    · rcases hwr with ⟨rfl, rfl⟩
      simp only [bhPad, show (1 - r') = s from rfl, congrFun (hsh_eq s) w']
      simp [sS', agmwSimSendOpenState, s, hnsent, f', f, bhShare_update_pad, agmwBank,
        agmwSetBankOpened, d]
    · simp only [bhPad,
        show (sS'.party (1 - r')).openSent w' r' = (sS.party (1 - r')).openSent w' r' from
          (upd_agmwUpd2_eq (pt := sS.party) (p' := p') (f := AGMWPartyState.openSent) rfl).trans
            (ite_eq_right fun h => hwr h.2),
        congrFun (hsh_eq _) w',
        show sS'.hm = agmwSetBankOpened sS.hm s (agmwLinOpen w r) d from rfl,
        bank_setOpened_ne _ _ _ _ fun e => hwr (agmwLinOpen_inj e),
        coinAt_update_ne (m := agmwMulPad w' r') ω hmLt u
          (by simp only [ne_eq, mulPad_inj, hwr, not_false_eq_true]), f', f]
  have hmul_eq (m : ℕ) : bhMulShares c sS' iv f m = bhMulShares c sS iv f' m := by
    have hr := r.isLt
    simp only [bhMulShares, hacc_eq]
    split <;> first
    | simp only [hpad_eq]
    | simp only [sS', agmwSimSendOpenState, agmwSetBankOpened, f', f,
        coinAt_update_ne ω hmLt u (show m ≠ 4 * w + 2 + r.val by omega)]
  have hsb_eq (k : Fin 2) (id : ℕ) : bhSlotBit c sS' iv f k id = bhSlotBit c sS iv f' k id := by
    simp only [bhSlotBit, hsh_eq, hacc_eq, hmul_eq]
    dsimp only [sS', agmwSimSendOpenState, f']
    rw [agmw_upd_pt sS.party (1 - r) p' AGMWPartyState.wireCmd rfl k]
  have hout : (sS.hm.mulSlots (agmwMulPad w r)).outCommitted s = true := by
    obtain ⟨o0, o1⟩ := hI.m_deliv_out _ s hd
    fin_cases r <;> assumption
  have hbsh : (agmwBank (mkHM c sS iv f') s).bits (agmwSlotShare w) =
      some (bhShare c sS.party iv f s w) := by
    rw [mkHM_bits_of_occ hI iv f' s (by simp [hsc]), bhSlotBit_share, bhShare_update_pad]
  have hbp : (agmwBank (mkHM c sS iv f') s).bits (agmwSlotPad w r) = some u := by
    rw [← mulOutSlot_pad, mkHM_bits_of_occ hI iv f' s (by simp [hout])]
    simp [agmwPickShare, bhPad, s, hnsent, f']
  have hall : (agmwBank (mkHM c sS iv f') s).allCommitted (agmwLinOpen w r) = true := by
    simp [HComState.allCommitted, agmwLinOpen, hbsh, hbp]
  simp only [agmwRealNetStep, show (1 - r) = s from rfl, ite_eq_right hsC,
    show agmwSendOpenGuard c (mkParty c sS.party sF f' s) w r = true from hg, ↓reduceIte,
    mkHM_extractMulShare_some f' hlt hd hshS, agmw_stepInput_openLin_eq hall,
    show xorBits (agmwBank (mkHM c sS iv f') s).bits (agmwLinOpen w r) = d by
      simp [xorBits, agmwLinOpen, hbsh, hbp, d], mkReal]
  refine Prod.ext (mkParty_upd (fun k _ => hsh_eq k) (hsh_eq s).symm
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl)
    (hm_ext rfl (fun k => by
      dsimp only [sS', iv, f, f'] at hsb_eq ⊢
      simp only [mkHM, hsb_eq]
      simp only [agmwBank, agmwSimSendOpenState, agmwSetBankOpened, show (1 - r) = s from rfl]
      rcases eq_or_ne k s with rfl | hk
      · rw [Function.update_self, Function.update_self]
        rfl
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        rfl) rfl
      (fun m => congrArg (fun x =>
        { sS.hm.mulSlots m with shares := if (sS.hm.mulSlots m).shares.isSome then some x
          else none }) (hmul_eq m).symm))

private theorem step_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.sendOpen w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  set s : Fin 2 := 1 - r
  have hs : (1 - r) = s := rfl
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hgR : ∀ f, agmwSendOpenGuard c (mkParty c sS.party sF f s) w r =
      agmwSendOpenGuard c (sS.party s) w r := fun _ => rfl
  cases hg : agmwSendOpenGuard c (sS.party s) w r with
  | false =>
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, hs, ite_eq_right (hall s), hg, Bool.false_eq_true, ↓reduceIte,
        agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, hs, ite_eq_right (hall s), hgR, hg,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | true =>
    cases hmS : agmwExtractMulShare (sS.hm.stepInput s (.queryMul (agmwMulPad w r))).1 with
    | none =>
      exact stepOK_net_det
        (by simp only [hc, agmwSimNet, hs, ite_eq_right (hall s), hg, ↓reduceIte, hmS,
          agmwSimRun_pure])
        (fun _ => by simp only [hc, agmwRealNetStep, hs, ite_eq_right (hall s), hgR, hg,
          ↓reduceIte, mkHM_extractMulShare_none _ hmS, mkReal]) hI
    | some _ =>
      obtain ⟨⟨⟨hw, _⟩, hos⟩, hnsent⟩ := by
        simpa [agmwSendOpenGuard, Bool.not_eq_true'] using hg
      have hsc := (hI.p_ready_lt s w (hI.p_openStarted s w r hos).1).2
      obtain ⟨hlt, hd, _, hshS, _⟩ := agmw_extractMulShare_some hmS
      have hmLt : agmwMulPad w r < 6 * c + 1 := agmwMulPad_lt hw r
      have hId : Machine.closeEval
          (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
            (.inr (.inr (.inl (.sendOpen w r))))).run (sS, sF)) =
          unifBool.eval.map fun d =>
            ((.inr (.inl .ack) : AGMWRealR), (agmwSimSendOpenState w r d sS, sF)) := by
        refine (closeEval_authGMW2Ideal_net cap κ C (.sendOpen w r) sS sF).trans ?_
        simp only [hc, agmwSimNet, hs, ite_eq_right (hall s), ite_eq_right (hall r), hg, hmS,
          ↓reduceIte, agmwSimRun_bind, agmwSimRun_sample, agmwSimRun_pure, PMF.bind_map,
          Function.comp_def]
        exact PMF.map_comp _ _ _
      refine ⟨?_, fun y hy => ?_⟩
      · refine (PMF.bind_map _ _ _).trans
          ((congrArg (PMF.bind _) (funext fun ω =>
            closeEval_authGMW2Real_net cap κ C (.sendOpen w r) _ _)).trans ?_)
        refine Eq.trans ?_ ((congrFun (congrArg PMF.bind hId) _).trans (PMF.bind_map _ _ _)).symm
        refine (Cslib.Probability.PMF.bind_uniformOfFintype_update (ι := Fin (6 * c + 1))
          (γ := Bool) ⟨agmwMulPad w r, hmLt⟩ _).trans ?_
        simp only [hc, kernel, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        change ((PMF.uniformOfFintype Bool).bind fun _ =>
            (PMF.uniformOfFintype (Coins c)).bind fun _ => _) =
          unifBool.eval.bind fun d => (PMF.uniformOfFintype (Coins c)).bind fun ω =>
            PMF.pure ((.inr (.inl .ack) : AGMWRealR),
              mkReal c (agmwSimSendOpenState w r d sS, sF) ω)
        pmf_hoist (PMF.uniformOfFintype (Coins c))
        refine congrArg (PMF.bind _) (funext fun ω => ?_)
        rw [← eval_unifBool]
        simp_rw [sendOpen_pt hI (hall s) hg hsc hnsent hlt hd (by simp [hshS]) hmLt ω]
        exact eval_unifBool_bind_xor_left (bhShare c sS.party sF.inputVal (coinAt ω) (1 - r) w)
          (fun d => PMF.pure ((.inr (.inl .ack) : AGMWRealR),
            mkReal c (agmwSimSendOpenState w r d sS, sF) ω))
      · obtain ⟨d, _, hd'⟩ := (PMF.mem_support_map_iff _ _ _).mp
          (show (y : AGMWRealR × AGMWIdealState) ∈ _ from hId ▸ hy)
        exact (congrArg Prod.snd hd') ▸ sendOpen_inv hI hos hd d

private theorem step_finalizeOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) (w : ℕ) (r : Fin 2) :
    StepOK cap κ C (.inr (.inr (.inl (.finalizeOpen w r)))) (sS, sF) := by
  set c := cap κ
  have hc : cap κ = c := rfl
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hgeq (f : ℕ → Bool) : agmwFinalizeOpenGuard c (mkParty c sS.party sF f r) w r =
      agmwFinalizeOpenGuard c (sS.party r) w r := by
    cases h0' : sF.opened w r <;> simp [agmwFinalizeOpenGuard, mkParty, ← Option.not_isSome,
      hI.f_opened r w, h0', hI.f_opened_wire r w]
  have hoEq (f : ℕ → Bool) :
      agmwExtractOpened ((mkHM c sS sF.inputVal f).stepInput r (.queryOpen (agmwLinOpen w r))).1 =
        agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1 :=
    congrArg agmwExtractOpened ((mkHM_pubEq c sS sF.inputVal f).queryOpen_eq r (agmwLinOpen w r))
  cases hg : agmwFinalizeOpenGuard c (sS.party r) w r with
  | false =>
    exact stepOK_net_det
      (by simp only [hc, agmwSimNet, ite_eq_right (hall r), hg, Bool.false_eq_true, ↓reduceIte,
        agmwSimRun_pure])
      (fun _ => by simp only [hc, agmwRealNetStep, ite_eq_right (hall r), hgeq, hg,
        Bool.false_eq_true, ↓reduceIte, mkReal]) hI
  | true =>
    cases hmS : agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1 <;>
      cases hoS : agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1
    on_goal 4 =>
      rename_i _ d
      obtain ⟨⟨⟨hw, hab⟩, hos_r⟩, _⟩ := by simpa [agmwFinalizeOpenGuard, Bool.not_eq_true'] using hg
      obtain ⟨hr, hov_r, _⟩ := hI.p_openStarted r w r hos_r
      have hr0 := (hI.ready_eq r w).symm.trans hr
      obtain ⟨v, (hv : sF.wires w = some v)⟩ := Option.isSome_iff_exists.mp (hI.f_ready 0 w ▸ hr0)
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
      refine stepOK_net_det (sS' := ⟨Function.update sS.party r p', sS.hm⟩) (sF' := sF')
        (by simp only [hc, agmwSimNet, ite_eq_right (hall r), ite_eq_right (hall (1 - r)), hg,
          ↓reduceIte, hmS, hoS, agmwSimRun_bind, agmwSimRun_back, agmwSimRun_pure, hdel, p',
          PMF.pure_bind]) (fun ω => ?_)
        (inv_same_wire_open hI rfl hI.hm_cap hI.hm_bits_false ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, fun _ => rfl⟩
          (hf_op := fun k w' => by
            by_cases hk : k = r <;> by_cases hw' : w' = w <;> simp [p', sF', hk, hw', hI.f_opened])
          (hf_opw := fun k w' ho =>
            if hwk : w' = w ∧ k = r then hwk.1 ▸ Option.isSome_iff_exists.mpr ⟨v, hv⟩
            else hI.f_opened_wire k w' (by simpa only [sF', ite_eq_right hwk] using ho))
          (hp_sent := fun k w' r' ho =>
            (agmw_upd_pt sS.party r p' AGMWPartyState.openStarted rfl k).symm ▸
              hI.p_openSent k w' r' (agmw_upd_pt sS.party r p' AGMWPartyState.openSent rfl k ▸ ho))
          (hp_ol := fun k w' r' =>
            (agmw_upd_pt sS.party r p' AGMWPartyState.openSent rfl k).symm ▸ hI.p_openLin k w' r'))
      set f := coinAt ω
      obtain ⟨hsh, hhm⟩ := mkHM_congr_upd c sS.party r p' sS.hm sF.inputVal f rfl rfl rfl rfl
      have hrec : (bhShare c sS.party sF.inputVal f r w ^^
          (d ^^ (bhShare c sS.party sF.inputVal f (1 - r) w ^^ d))) = v := by
        rw [Bool.xor_left_comm d, Bool.xor_self, Bool.xor_false, hI.share_of_ready f r hr0,
          hI.share_of_ready f (1 - r) hr0, ← inv_acc_xor hI f w v hv]
        fin_cases r <;> simp [agmwPickShare, Bool.xor_comm]
      simp only [hc, agmwRealNetStep, ite_eq_right (hall r), hgeq, hg, ↓reduceIte,
        mkHM_extractMulShare_some f hlt hd (by simp [hshS]), bhMulShares_pad, agmwPickShare, bhPad,
        hsent, hopd, Option.getD_some, hoEq, hoS, mkReal]
      exact Prod.ext (mkParty_upd (fun k _ => hsh k) (hsh r).symm rfl rfl rfl rfl rfl rfl rfl rfl
        rfl (funext fun w' => by by_cases hw' : w' = w <;> simp [mkParty, sF', hw', hrec, hv])
        rfl rfl rfl rfl (fun k hk => funext fun w' => by simp [sF', hk])) hhm.symm
    all_goals
      exact stepOK_net_det
        (by simp only [hc, agmwSimNet, ite_eq_right (hall r), hg, ↓reduceIte, hmS, hoS,
          agmwSimRun_pure])
        (fun ω => by
          simp only [hc, agmwRealNetStep, ite_eq_right (hall r), hgeq, hg, ↓reduceIte, hoEq, hoS,
            mkReal]
          first | simp [mkHM_extractMulShare_none _ hmS] | cases agmwExtractMulShare _ <;> rfl) hI

private theorem step_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF)) :
    StepOK cap κ C (.inr (.inr (.inl .abort))) (sS, sF) := by
  set c := cap κ
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
  let pt' : Fin 2 → AGMWPartyState := fun k => { sS.party k with aborted := true }
  have hpt : agmwSetAbort C sS.party = pt' := funext fun k => by simp [pt', agmwSetAbort, hall k]
  refine stepOK_net_det (sS' := ⟨pt', sS.hm⟩) (sF' := { sF with aborted := true })
    (by simp only [agmwSimNet, ite_eq_right (fun h : 0 ∈ C ∧ 1 ∈ C => h0 h.1),
      AuthGMWState.onBackdoor, hpt, agmwSimRun_bind, agmwSimRun_back, agmwSimRun_pure,
      PMF.pure_bind]) (fun ω => ?_)
    (hI.of_same_wire rfl hI.hm_cap hI.hm_bits_false rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
      hI.f_opened hI.f_opened_wire (fun _ => rfl) hI.p_openStarted hI.p_openSent hI.p_openLin
      (slotOcc_congr_same hI.b_occ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl))
      hI.m_req hI.m_shares_req)
  obtain ⟨hsh, hhm⟩ := mkHM_congr_same_wire (c := c) (pt₁ := pt') (pt₂ := sS.party)
    (hm := sS.hm) (iv := sF.inputVal) (f := coinAt ω)
    (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl)
  refine Prod.ext (funext fun k => ?_) hhm.symm
  simp only [agmwRealNetStep, agmwSetAbort, ite_eq_right (hall k), mkParty, mkReal, pt']
  exact AGMWPartyState.ext rfl rfl rfl rfl rfl rfl (hsh k).symm rfl rfl rfl rfl rfl

/-! ### Top-level both-honest simulation theorem -/

private theorem step_all (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ) (sI : AGMWIdealState)
    (hI : Inv (cap κ) C sI) : StepOK cap κ C q sI := by
  have hall : ∀ k, k ∉ C := Fin.forall_fin_two.2 ⟨h0, h1⟩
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
