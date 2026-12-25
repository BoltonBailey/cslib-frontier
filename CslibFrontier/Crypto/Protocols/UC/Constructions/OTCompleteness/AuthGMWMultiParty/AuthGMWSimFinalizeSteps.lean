/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSound

/-!
# Simulation Step for `finalizeWire` in `authGMWProtocol`

Discharges `StepOK` for `.finalizeWire w op` across all five wire-operation cases: honest-pivot
input, honest non-pivot input, corrupt input (via `extractCorruptInput`), linear gates (`const`,
`not`, `xor` via `honestLinGateShares_correct`), and AND gates (via `noBadSac` and
`Inv.sacDeltaZ_eq_parity`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_finalizeWire`: single-step simulation for
  `.finalizeWire w op`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

section Finalize

variable {n : ℕ} {cap : ℕ → ℕ} {κ c : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

private theorem parityOn_univ_split (i : Fin n) (f : Fin n → Bool) :
    parityOn Finset.univ f = (f i ^^ xorPeers i f) := by
  rw [parityOn_eq_xor_erase (Finset.mem_univ i) f, xorPeers_eq_parityOn]

private theorem xor_eq_of_xor_eq {a b v : Bool} (h : (a ^^ b) = v) : (v ^^ b) = a := by
  cases a <;> cases b <;> cases v <;> simp_all

private theorem xorPeers_ite_self (i : Fin n) (a : Bool) (g : Fin n → Bool) :
    xorPeers i (fun k => if k = i then a else g k) = xorPeers i g :=
  xorPeers_congr fun k hk => by simp [hk]

private abbrev readyAllSt (C : Finset (Fin n)) (w : ℕ) (st : AuthGMWHybridState n) :
    AuthGMWHybridState n :=
  { st with party := fun i =>
    { st.party i with
      ready :=
        if i ∈ C then (st.party i).ready
        else Function.update (st.party i).ready w true } }

private theorem setReadyAll_eq (C : Finset (Fin n)) (w : ℕ) (st : AuthGMWHybridState n) :
    setReadyAll C w st = readyAllSt C w st := by
  refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
  by_cases hi : i ∈ C <;> simp [setReadyAll, hi]

private abbrev wireVoteIdeal (κ : ℕ) (h₀ : Fin n) (mh : MultiHComState n) (hm : PairMap n)
    (w : ℕ) (op : AuthGMWWireOp n) (P : Fin n → Prop) [DecidablePred P]
    (sF : AuthGMWState n) : AuthGMWState n :=
  { sF with
    wireCmd := fun u k => if u = w ∧ P k then some op else sF.wireCmd u k
    inputVal := fun u k =>
      if u = w ∧ P k ∧ op = .input k then
        some (extractCorruptInput κ h₀ k mh hm w)
      else sF.inputVal u k }

private theorem applyCorruptInputs_wireVote_eq (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (mh : MultiHComState n) (hm : PairMap n) (w : ℕ) (op : AuthGMWWireOp n)
    (sF : AuthGMWState n) (hw : w < sF.cap) (hib : op.inBounds sF.cap = true)
    (hnone : ∀ j ∈ C, sF.wireCmd w j = none) :
    applyCorruptInputs C (fun j => corruptWireVote κ h₀ j mh hm w op) sF =
      wireVoteIdeal κ h₀ mh hm w op (· ∈ C) sF := by
  suffices ∀ (l : List (Fin n)) (_ : l.Nodup) (s : AuthGMWState n)
      (_ : w < s.cap) (_ : op.inBounds s.cap = true)
      (_ : ∀ j ∈ l, j ∈ C → s.wireCmd w j = none),
      l.foldl (fun acc j =>
        if j ∈ C then (acc.onInput j (corruptWireVote κ h₀ j mh hm w op)).2 else acc) s =
      wireVoteIdeal κ h₀ mh hm w op (fun k => k ∈ l ∧ k ∈ C) s by
    simpa only [applyCorruptInputs, List.mem_finRange, true_and] using
      this (List.finRange n) (List.nodup_finRange n) sF hw hib (fun j _ hj => hnone j hj)
  intro l
  induction l with
  | nil =>
    intro _ s _ _ _
    cases s
    simp [wireVoteIdeal]
  | cons j rest ih =>
    intro hnd s hw hib hnone
    obtain ⟨hjr, hnd'⟩ := List.nodup_cons.mp hnd
    cases s with
    | mk cap wires inVal cmd ov opd ab =>
      let s0 : AuthGMWState n := ⟨cap, wires, inVal, cmd, ov, opd, ab⟩
      let s1 := wireVoteIdeal κ h₀ mh hm w op (fun k => k = j ∧ k ∈ C) s0
      have hs1 : (if j ∈ C then (s0.onInput j (corruptWireVote κ h₀ j mh hm w op)).2 else s0) =
          s1 := by
        by_cases hjC : j ∈ C
        · have hjn : (cmd w j).isNone = true := by
            rw [Option.isNone_iff_eq_none]
            exact hnone j List.mem_cons_self hjC
          cases op with
          | input owner =>
            simp only [corruptWireVote, AuthGMWState.onInput, s0, s1, wireVoteIdeal,
              hjC, ↓reduceIte, hw, hjn, and_self]
            congr 1
            · funext u k
              rcases eq_or_ne j owner with rfl | hjo <;> rcases eq_or_ne k j with rfl | hkj
              · simp [hjC]
              · simp [hkj]
              · simp [hjo, Ne.symm hjo]
              · simp [hjo, hkj]
            · funext u k
              by_cases hkj : k = j <;> simp [hkj, hjC]
          | gate g =>
            have hg : w < cap ∧ g.inBounds cap = true ∧ (cmd w j).isNone = true := ⟨hw, hib, hjn⟩
            simp only [corruptWireVote, AuthGMWState.onInput, s0, s1, wireVoteIdeal,
              hjC, ↓reduceIte, hg, and_self]
            congr 1
            · funext u k
              simp
            · funext u k
              by_cases hkj : k = j <;> simp [hkj, hjC]
        · simp only [ite_eq_right hjC, s0, s1, wireVoteIdeal]
          congr 1 <;> funext u k <;> by_cases hkj : k = j <;> simp [hkj, hjC]
      rw [List.foldl_cons, hs1, ih hnd' s1 hw hib (fun k hkr hkC => by
        have hkj : k ≠ j := fun h => hjr (h ▸ hkr)
        simpa [s1, s0, wireVoteIdeal, hkj] using hnone k (List.mem_cons_of_mem j hkr) hkC)]
      simp only [s1, s0, wireVoteIdeal]
      congr 1 <;> funext u k <;> by_cases hkj : k = j <;> simp [hkj, hjr]

private structure PartyCanFinalize (κ c : ℕ) (s : AuthGMWSimState n) (i : Fin n)
    (w : ℕ) (op : AuthGMWWireOp n) : Prop where
  hw : w < c
  aborted : (s.st.party i).aborted = false
  notReady : (s.st.party i).ready w = false
  shareCom : (s.st.party i).shareCommitted w = true
  sac : (match op with
    | .gate (.and _ _) => authGMWAllSacVerified κ (s.st.party i) w
    | _ => true) = true
  wireCmd : (s.st.party i).wireCmd w = some op
  checkPeer : ∀ j (hne : i ≠ j),
    checkPeerWirePure κ i j hne (s.st.party i) s.mh s.hm w op = true

private theorem unpack_partyCanFinalize {i : Fin n} (hi : i ∉ C) {w : ℕ} {op : AuthGMWWireOp n}
    (h : partyCanFinalizePure κ c C i (s.st.party i) s.mh s.hm w op = true) :
    PartyCanFinalize κ c s i w op := by
  dsimp only [partyCanFinalizePure] at h
  rw [ite_eq_right hi] at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
  rcases hg with ⟨⟨⟨⟨⟨hw, hab⟩, hnr⟩, hsc⟩, hsac⟩, hwc⟩
  exact ⟨hw, hab, hnr, hsc, by rcases op with _ | (_ | _ | _ | _) <;> exact hsac, hwc,
    (allPeers_eq_true_iff i _).mp h⟩

private theorem mulReq_input (hI : Inv κ c C hH s sF) {a b : Fin n} (ha : a ∉ C) (hab : a ≠ b)
    {w : ℕ} {owner : Fin n} (hst : (s.st.party a).started w = true)
    (hwc : (s.st.party a).wireCmd w = some (.input owner)) (ho : a = owner ∨ b = owner) :
    ((s.hm (findPair a b hab)).mulSlots (mpGMWMulId κ w .input)).req (pairRoleOf a b) =
      some (mpGMWSpecIn κ w) := by
  rw [hI.occ.mulReq _ _ (by rwa [edgeParty_findPair_self hab]) w .input trivial,
    edgeParty_findPair_self hab, edgeParty_findPair_other hab]
  rcases ho with rfl | rfl <;> simp [honMulReq, hst, hwc]

private theorem realMulShare0_input_hon (ω : Coins n κ c) {k : Fin n} (hk : k ∉ C)
    (hne : pivot C hH ≠ k) {w : ℕ} {uv : Bool × Bool}
    (huv : ((s.hm (findPair (pivot C hH) k hne)).mulSlots (mpGMWMulId κ w .input)).shares =
      some uv) :
    realMulShare0 κ c C (pivot C hH) s sF ω hne (mpGMWMulId κ w .input) =
      (pairMulShare s.hm k (pivot C hH) hne.symm (mpGMWMulId κ w .input) ^^
        inShift s sF w k) := by
  have hpk : pairMulShare s.hm k (pivot C hH) hne.symm (mpGMWMulId κ w .input) =
      roleShare (1 - pairRoleOf (pivot C hH) k) uv := by
    rw [pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]), pairRoleOf_comm hne]
  have hsame : ∀ (r : Fin 2) (b : Bool), roleShare r (b, b) = b := fun r b => by
    fin_cases r <;> rfl
  dsimp only [realMulShare0, realEdgeMulShare0]
  rw [huv]
  dsimp only [realMulShares]
  rw [decodeMulId_encode (mid := .input) trivial, edgeParty_findPair_other hne,
    ite_eq_left hk, hsame, hpk]

private theorem peer_mhShare_eq_inMul (hI : Inv κ c C hH s sF) {owner j : Fin n}
    (hown : owner ∉ C) (hj0 : j ≠ pivot C hH) (hne : owner ≠ j) {w : ℕ}
    (hsc : (s.st.party owner).shareCommitted w = true)
    (hwc : (s.st.party owner).wireCmd w = some (.input owner))
    (hchk : checkPeerWirePure κ owner j hne (s.st.party owner) s.mh s.hm w (.input owner) = true)
    (hps : pairBit s.hm j owner hne.symm (mpGMWPairSlot κ w .share) =
      some (mhBit s.mh j (mpGMWMultiSlot n κ w .share))) :
    mhBit s.mh j (mpGMWMultiSlot n κ w .share) =
      pairMulShare s.hm j owner hne.symm (mpGMWMulId κ w .input) := by
  dsimp only [checkPeerWirePure] at hchk
  simp only [↓reduceIte] at hchk
  split_ifs at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hxor := (hI.hm.openSound _ _ (by rwa [edgeParty_findPair_self hne.symm]) _ false
    (pair_opened_of_queryOpen hne hchk.2)).2
  obtain ⟨_, uv, _, huv, hbits⟩ := hI.deliv_outBit (by rwa [edgeParty_findPair_self hne])
    (mid := .input) trivial (hI.occ.inOwnerDeliv owner hown w hsc hwc j hne)
  have hpm : pairMulShare s.hm j owner hne.symm (mpGMWMulId κ w .input) =
      roleShare (1 - pairRoleOf owner j) uv := by
    rw [pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]), pairRoleOf_comm hne]
  have hin : pairBit s.hm j owner hne.symm (mpGMWPairSlot κ w .inShare) =
      some (pairMulShare s.hm j owner hne.symm (mpGMWMulId κ w .input)) := by
    simpa only [pairBit, pairBank, findPair_comm hne, pairRoleOf_comm hne, mulIdOutSlot, hpm]
      using hbits (1 - pairRoleOf owner j)
  simp only [mpGMWPairLinIn, xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hxor
  change false = (((pairBit s.hm j owner hne.symm (mpGMWPairSlot κ w .share)).getD false) ^^
    ((pairBit s.hm j owner hne.symm (mpGMWPairSlot κ w .inShare)).getD false)) at hxor
  rw [hps, hin, Option.getD_some, Option.getD_some] at hxor
  simpa using hxor.symm

private theorem canFinalize_sync (hI : Inv κ c C hH s sF) {w : ℕ} {op : AuthGMWWireOp n}
    (hall : ∀ i : Fin n,
      partyCanFinalizePure κ c C i (s.st.party i) s.mh s.hm w op = true) :
    (∀ j ∈ C, ∀ h ∉ C, ∀ hne : j ≠ h, ∃ b,
      (s.mh.bank j).bits (mpGMWMultiSlot n κ w .share) = some b ∧
        pairBit s.hm j h hne (mpGMWPairSlot κ w .share) = some b) ∧
    (∀ j h, j ≠ pivot C hH → h ∉ C → ∀ hne : j ≠ h,
      pairBit s.hm j h hne (mpGMWPairSlot κ w .share) =
        some (mhBit s.mh j (mpGMWMultiSlot n κ w .share))) := by
  have hcf0 := unpack_partyCanFinalize (pivot_notMem hH) (hall (pivot C hH))
  have hsyncW : ∀ j ∈ C, ∀ h ∉ C, ∀ hne : j ≠ h, ∃ b,
      (s.mh.bank j).bits (mpGMWMultiSlot n κ w .share) = some b ∧
        pairBit s.hm j h hne (mpGMWPairSlot κ w .share) = some b := fun j hj h hh hne => by
    cases hsv : authGMWAllSyncVerified κ (s.st.party h) j h .share w
    · have hchk := (unpack_partyCanFinalize hh (hall h)).checkPeer j hne.symm
      simp [checkPeerWirePure, hsv] at hchk
    · exact (hI.sync_sound (k := .share) hj hh hcf0.hw trivial hsv).2
  refine ⟨hsyncW, fun j h hj0 hh hne => ?_⟩
  by_cases hjC : j ∈ C
  · obtain ⟨b, hbm, hbp⟩ := hsyncW j hjC h hh hne
    simp [mhBit, hbm, hbp]
  · have hscj := (unpack_partyCanFinalize hjC (hall j)).shareCom
    simp [mhBit, hI.np_mhShare hjC hj0 hscj, hI.np_pairShare hjC hj0 hne hscj]

private theorem readyJump_input (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {owner : Fin n} {v : Bool}
    (hall : ∀ i : Fin n,
      partyCanFinalizePure κ c C i (s.st.party i) s.mh s.hm w (.input owner) = true)
    (hv : (if owner ∈ C then some (extractCorruptInput κ (pivot C hH) owner s.mh s.hm w)
      else sF.inputVal w owner) = some v) :
    (v ^^ xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)) =
      realShare0 κ c C (pivot C hH) s sF ω w := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  have hcf0 := unpack_partyCanFinalize hh0 (hall (pivot C hH))
  have hst0 := hI.pwf0.shareComStarted w hcf0.shareCom
  have hpair := (canFinalize_sync hI hall).2
  by_cases hownC : owner ∈ C
  · obtain rfl := Option.some.inj (by simpa [hownC] using hv)
    have h0o : pivot C hH ≠ owner := fun h => hh0 (h ▸ hownC)
    obtain ⟨_, uv, _, huv, _⟩ :=
      hI.hm.delivSound _ _ _ (hI.occ.inOtherDeliv _ hh0 w owner hcf0.shareCom hcf0.wireCmd h0o)
    have hrm := realMulShare0_zero_eq κ c C (pivot C hH) s sF ω h0o (mid := .input) trivial rfl rfl
      (mulReq_input hI hh0 h0o hst0 hcf0.wireCmd (.inr rfl)) huv (.inl hownC)
    simp [realShare0, hcf0.notReady, hcf0.shareCom, hcf0.wireCmd,
      dite_eq_right h0o, extractCorruptInput, dite_eq_left h0o.symm, hrm]
  · rw [ite_eq_right hownC] at hv
    rcases eq_or_ne (pivot C hH) owner with rfl | h0o
    · simp only [realShare0, hcf0.notReady, hcf0.shareCom, hcf0.wireCmd, Bool.false_eq_true,
        ↓reduceIte, ↓reduceDIte, hv, Option.getD_some]
      refine congrArg _ (xorPeers_congr fun j hj => ?_)
      rw [dite_eq_left hj.symm]
      obtain ⟨_, uv, _, huv, _⟩ :=
        hI.hm.delivSound _ _ _ (hI.occ.inOwnerDeliv _ hh0 w hcf0.shareCom hcf0.wireCmd j hj.symm)
      rw [peer_mhShare_eq_inMul hI hh0 hj hj.symm hcf0.shareCom hcf0.wireCmd
        (hcf0.checkPeer j hj.symm) (hpair j _ hj hh0 hj)]
      by_cases hjC : j ∈ C
      · exact (realMulShare0_zero_eq κ c C (pivot C hH) s sF ω hj.symm (mid := .input) trivial
          rfl rfl (mulReq_input hI hh0 hj.symm hst0 hcf0.wireCmd (.inl rfl)) huv (.inl hjC)).symm
      · rw [realMulShare0_input_hon ω hjC hj.symm huv]
        simp [inShift, (unpack_partyCanFinalize hjC (hall j)).wireCmd, hj.symm]
    · have hcfO := unpack_partyCanFinalize hownC (hall owner)
      obtain ⟨_, uv0, _, huv0, _⟩ :=
        hI.hm.delivSound _ _ _ (hI.occ.inOtherDeliv _ hh0 w owner hcf0.shareCom hcf0.wireCmd h0o)
      let f : Fin n → Bool := fun k => if k = pivot C hH then
        pairMulShare s.hm owner (pivot C hH) (Ne.symm h0o) (mpGMWMulId κ w .input)
        else mhBit s.mh k (mpGMWMultiSlot n κ w .share)
      have hfO : f owner = xorPeers owner f := by
        simp only [f, Ne.symm h0o, ↓reduceIte, mhBit,
          hI.np_mhShare hownC (Ne.symm h0o) hcfO.shareCom, Option.getD_some,
          hI.np.inOwnerShare owner hownC (Ne.symm h0o) w hcfO.shareCom hcfO.wireCmd]
        refine xorPeers_congr fun j hjo => ?_
        rw [dite_eq_left hjo.symm]
        rcases eq_or_ne j (pivot C hH) with rfl | hj0
        · simp
        · rw [ite_eq_right hj0]
          obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _
            (hI.occ.inOwnerDeliv owner hownC w hcfO.shareCom hcfO.wireCmd j hjo.symm)
          exact (hI.zero_mul_eq_of_ne_pivot hownC (Ne.symm h0o) hj0 hjo.symm rfl rfl
            (mulReq_input hI hownC hjo.symm ((hI.pwf owner hownC).shareComStarted w hcfO.shareCom)
              hcfO.wireCmd (.inl rfl)) huv).trans
            (peer_mhShare_eq_inMul hI hownC hj0 hjo.symm hcfO.shareCom hcfO.wireCmd
              (hcfO.checkPeer j hjo.symm) (hpair j owner hj0 hownC hjo)).symm
      have hpeq : f (pivot C hH) =
          xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share) := by
        have hpar0 : parityOn Finset.univ f = false := by
          rw [parityOn_univ_split owner f, ← hfO, Bool.xor_self]
        rw [parityOn_univ_split (pivot C hH) f, xorPeers_ite_self] at hpar0
        simpa using hpar0
      simp only [realShare0, hcf0.notReady, hcf0.shareCom, hcf0.wireCmd, Bool.false_eq_true,
        ↓reduceIte, dite_eq_right h0o, realMulShare0_input_hon (sF := sF) ω hownC h0o huv0,
        inShift, hcfO.wireCmd, hv, Option.getD_some, ← hpeq, f, Bool.xor_comm]

private theorem readyJump_lin (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {g : AuthGMWGateOp} (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂) {v : Bool}
    (hcf0 : PartyCanFinalize κ c s (pivot C hH) w (.gate g))
    (heval : sF.evalWireOp w (.gate g) = some v) :
    (v ^^ xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)) =
      realShare0 κ c C (pivot C hH) s sF ω w := by
  let sh : ℕ → Fin n → Bool := fun u => realReadyVec κ (pivot C hH) s sF u
  let mhBits : Fin n → ℕ → Option Bool := fun k id =>
    if id = mpGMWMultiSlot n κ w .share then some (mpGMWLocalShare k (fun u => sh u k) g)
    else some (sh (decodeMultiSlot n κ id).1 k)
  have hst0 := hI.pwf0.shareComStarted w hcf0.shareCom
  have hpar := (honestLinGateShares_correct (pivot C hH).pos κ w sF g hg v heval sh
    (fun u b hu => by simp [sh, parityOn_realReadyVec, hu]) mhBits
    (fun k => by simp [mhBits])
    (fun k u hu => by
      have huw : u ≠ w := fun h => by
        have hru := hI.pwf0.startedDeps w _ hst0 hcf0.wireCmd u hu
        simp [h, hcf0.notReady] at hru
      have hne := mpGMWMultiSlot_ne_of (n := n) (κ := κ) (s₁ := .share) (s₂ := .share)
        trivial trivial (.inl huw)
      simp [mhBits, hne, decodeMultiSlot_encode (sl := .share) trivial])).1
  have hpeer : ∀ j, j ≠ pivot C hH →
      mpGMWLocalShare j (fun u => sh u j) g = mhBit s.mh j (mpGMWMultiSlot n κ w .share) := by
    intro j hj
    have hc := hcf0.checkPeer j hj.symm
    have hopen : ∀ (ids : List ℕ) (exp : Bool),
        mpGMWGateOpen κ j w (.gate g) = some (ids, exp) →
        exp = xorBits (s.mh.bank j).bits ids := fun ids exp hgo => by
      cases g with
      | and u₁ u₂ => exact absurd rfl (hg u₁ u₂)
      | const _ | not _ | xor _ _ =>
        dsimp only [checkPeerWirePure] at hc
        split_ifs at hc
        rw [hgo, decide_eq_true_eq] at hc
        exact (hI.mh.openSound j hj _ _ (mh_opened_of_queryOpen hc)).2
    cases g with
    | and u₁ u₂ => exact absurd rfl (hg u₁ u₂)
    | const b => simpa [mpGMWLocalShare, xorBits, mhBit] using hopen _ _ rfl
    | not w₁ =>
      have hx := hopen _ _ rfl
      simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hx
      by_cases hjz : j.val = 0 <;>
        simpa [mpGMWLocalShare, sh, realReadyVec, hj, mhBit, hjz] using xor_eq_of_xor_eq hx.symm
    | xor w₁ w₂ =>
      have hx := hopen _ _ rfl
      simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_assoc] at hx
      have hx' : mhBit s.mh j (mpGMWMultiSlot n κ w .share) =
          (mhBit s.mh j (mpGMWMultiSlot n κ w₁ .share) ^^
            mhBit s.mh j (mpGMWMultiSlot n κ w₂ .share)) := by simpa [mhBit] using hx.symm
      simp [mpGMWLocalShare, sh, realReadyVec, hj, hx']
  have hself : mpGMWLocalShare (pivot C hH) (fun u => sh u (pivot C hH)) g =
      realShare0 κ c C (pivot C hH) s sF ω w := by
    have hsh0 : (fun u => sh u (pivot C hH)) = realReadyShare0 κ (pivot C hH) s sF :=
      funext fun u => by simp [sh, realReadyVec]
    rw [hsh0]
    cases g with
    | and u₁ u₂ => exact absurd rfl (hg u₁ u₂)
    | const _ | not _ | xor _ _ => simp [realShare0, hcf0.notReady, hcf0.shareCom, hcf0.wireCmd]
  rw [parityOn_univ_split (pivot C hH), hself, xorPeers_congr hpeer] at hpar
  exact xor_eq_of_xor_eq hpar

private theorem readyJump_and (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w w₁ w₂ : ℕ} {v : Bool} (hcf0 : PartyCanFinalize κ c s (pivot C hH) w (.gate (.and w₁ w₂)))
    (hallSC : ∀ h ∉ C, (s.st.party h).shareCommitted w = true)
    (heval : sF.evalWireOp w (.gate (.and w₁ w₂)) = some v) :
    (v ^^ xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)) =
      realShare0 κ c C (pivot C hH) s sF ω w := by
  have hver : ∀ t < κ + 1, (s.st.party (pivot C hH)).sacVerified (w, t) = true := fun t ht =>
    List.all_eq_true.mp hcf0.sac t (List.mem_range.mpr ht)
  have hco : ∀ t < κ + 1, (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true := fun t ht =>
    hI.pwf0.sacDOpenWF w t (hI.pwf0.sacVOpenWF w t (hI.pwf0.sacVerWF w t (hver t ht)))
  have hrem0 : sacRem κ (pivot C hH) s w = 0 := by
    rw [sacRem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t ht => by simp [hco t (Finset.mem_range.mp ht)]
  have hdz : sacDeltaZ κ C s.mh s.hm w w₁ w₂ = false :=
    Bool.eq_false_iff.mpr fun ht => by
      have hpos := hI.ss.noBadSac w hcf0.hw
        ⟨(hI.sacRoundLocked_of_opened (hco 0 (Nat.succ_pos κ))).1.1, w₁, w₂, hcf0.wireCmd, ht⟩
        (fun t ht _ u₁ u₂ hwu => hI.ss.sacVerInv w t u₁ u₂ (hver t ht) hwu)
      omega
  have hpar := hI.sacDeltaZ_eq_parity ω hcf0.notReady hcf0.wireCmd hallSC
  dsimp only at hpar
  rw [hdz, parityOn_realReadyVec, parityOn_realReadyVec] at hpar
  have hvEq : ((sF.wires w₁).getD false && (sF.wires w₂).getD false) = v := by
    cases h1 : sF.wires w₁ <;> cases h2 : sF.wires w₂ <;>
      simp only [AuthGMWState.evalWireOp, h1, h2, Option.getD_some, Option.some.injEq,
        reduceCtorEq] at heval ⊢
    exact heval
  rw [hvEq, parityOn_univ_split (pivot C hH), xorPeers_ite_self, ite_eq_left rfl] at hpar
  exact xor_eq_of_xor_eq (Eq.symm (by simpa [Bool.xor_comm] using hpar))

private theorem finalize_inv (hI : Inv κ c C hH s sF) {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hib : op.inBounds c = true)
    (hall : ∀ i : Fin n, partyCanFinalizePure κ c C i (s.st.party i) s.mh s.hm w op = true) :
    let s' := { s with st := readyAllSt C w s.st }
    let sF' := { wireVoteIdeal κ (pivot C hH) s.mh s.hm w op (· ∈ C) sF with
      wires := fun u => if u = w then some v else sF.wires u }
    Inv κ c C hH s' sF' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s' sF'
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  have hsub : SubMono s s' := SubMono.of_eq rfl rfl
  obtain ⟨hnbSync, hbSync⟩ := syncBudget_le_of_mono hI hsub (fun _ _ _ => rfl)
  obtain ⟨hnbSac, hbSac⟩ :=
    sacBudget_le_of_mono hI hsub (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hideal : IdealWF c C s' sF' :=
    { hI.ideal with
      cmdInBounds := fun u k op' h => by
        by_cases hk : u = w ∧ k ∈ C
        · exact (Option.some.inj (by simpa [sF', hk] using h)) ▸ hib
        · exact hI.ideal.cmdInBounds u k op' (by simpa [sF', hk] using h)
      cmdInputVal := fun u k h => by
        by_cases hk : u = w ∧ k ∈ C
        · simp [sF', hk, Option.some.inj (by simpa [sF', hk] using h)]
        · simpa [sF', hk, show ¬(u = w ∧ k ∈ C ∧ op = .input k) from fun ⟨a, b, _⟩ => hk ⟨a, b⟩]
            using hI.ideal.cmdInputVal u k (by simpa [sF', hk] using h)
      cmdNoneInputNone := fun u k h => by
        have hk : ¬(u = w ∧ k ∈ C) := fun hk => by simp [sF', hk] at h
        simpa [sF', show ¬(u = w ∧ k ∈ C ∧ op = .input k) from fun ⟨a, b, _⟩ => hk ⟨a, b⟩]
          using hI.ideal.cmdNoneInputNone u k (by simpa [sF', hk] using h)
      openedWire := fun u k h => by
        by_cases hu : u = w <;> simp [sF', hu, hI.ideal.openedWire u k h]
      corruptCmdNone := fun u j hj h => by
        have hu : u ≠ w := fun hu => by simp [sF', hu] at h
        simpa [sF', hu] using hI.ideal.corruptCmdNone u j hj (by simpa [sF', hu] using h)
      readyEq := fun i hi u => by
        by_cases hu : u = w <;> simp [s', sF', hi, hu, hI.ideal.readyEq i hi u]
      wireCmdStarted := fun i hi u h => by
        simpa [sF', hi] using hI.ideal.wireCmdStarted i hi u h }
  have hpwf : ∀ i ∉ C, PartyWF κ c i (s'.st.party i) := fun i hi => by
    have hp := hI.pwf i hi
    have hcf := unpack_partyCanFinalize hi (hall i)
    refine { hp with
      startedDeps := fun u op' hs hu d hd => by
        by_cases hdw : d = w <;> simp [s', hi, hdw, hp.startedDeps u op' hs hu d hd]
      readyShareCom := fun u hr => by
        by_cases hu : u = w
        · exact hu ▸ hcf.shareCom
        · exact hp.readyShareCom u (by simpa [s', hi, hu] using hr)
      readySacVer := fun u u₁ u₂ hr hu t ht => by
        by_cases huw : u = w
        · subst huw
          cases Option.some.inj (hcf.wireCmd.symm.trans hu)
          exact List.all_eq_true.mp hcf.sac t (List.mem_range.mpr ht)
        · exact hp.readySacVer u u₁ u₂ (by simpa [s', hi, huw] using hr) hu t ht
      openStartedWF := fun u r ho => by
        by_cases hu : u = w <;> simp [s', hi, hu, hp.openStartedWF u r ho] }
  have hss : SyncSacWF κ c C (pivot C hH) s' :=
    { hI.ss with
      readySync := fun u hr => by
        by_cases hu : u = w
        · exact hu ▸ (canFinalize_sync hI hall).1
        · exact hI.ss.readySync u (by simpa [s', hh0, hu] using hr)
      noBadSync := hnbSync
      noBadSac := hnbSac }
  exact ⟨⟨hideal, hI.mh, hI.hm, hpwf, { hI.occ with }, { hI.np with }, hss⟩,
    add_le_add hbSync hbSac⟩

private theorem finalize_snap (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hsc0 : (s.st.party (pivot C hH)).shareCommitted w = true)
    (hwNone : sF.wires w = none)
    (hjump : (v ^^ xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)) =
      realShare0 κ c C (pivot C hH) s sF ω w) :
    let s' := { s with st := readyAllSt C w s.st }
    let sF' := { wireVoteIdeal κ (pivot C hH) s.mh s.hm w op (· ∈ C) sF with
      wires := fun u => if u = w then some v else sF.wires u }
    { mkRealSnap κ c C (pivot C hH) s sF ω with
        st := readyAllSt C w (mkRealSnap κ c C (pivot C hH) s sF ω).st } =
      mkRealSnap κ c C (pivot C hH) s' sF' ω := by
  intro s' sF'
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  have hsub : SubMono s s' := SubMono.of_eq rfl rfl
  have hwm : ∀ u b, sF.wires u = some b → sF'.wires u = some b := fun u b hu => by
    simp [sF', show u ≠ w from fun h => by simp [h, hwNone] at hu, hu]
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω :=
    { sub := hsub, wiresMono := hwm, inVal0Mono := fun u _ _ => by simp [sF', hh0]
      inShiftEq := fun u h hh _ _ => by simp [inShift, s', sF', hh]
      wc0Mono := fun _ _ h => h, started0Mono := fun _ h => h, sc0Mono := fun _ h => h
      ready0Mono := fun u h => by by_cases hu : u = w <;> simp [s', hh0, hu, h]
      ready0Jump := fun u h0 h1 => by
        rcases eq_or_ne u w with rfl | hu
        · simpa [realReadyShare0, sF'] using hjump
        · simp [s', hh0, hu, h0] at h1
      sacProd0Mono := fun _ _ h => h
      sacMaskEq := fun u t hs => by
        dsimp only [realSacMask0]
        cases hd : (s.st.party (pivot C hH)).sacDOpened (u, t)
        · rfl
        · obtain ⟨hst, _, u₁, u₂, hwu⟩ := hI.pwf0.sacStartedWF u t hs
          rw [hwu]
          simp only [↓reduceIte, realReadyShare0_eq_of_mono hI hsub hwm
            (hI.pwf0.startedDeps u _ hst hwu u₁ (by simp [AuthGMWWireOp.deps]))]
          rfl
      padEq := fun u h _ _ _ => by
        dsimp only [realPad0]
        cases ho : (s.st.party (pivot C hH)).openSent (u, h)
        · rfl
        · rw [realReadyShare0_eq_of_mono hI hsub hwm
            (hI.pwf0.openStartedWF u h (hI.pwf0.openSentWF u h ho).1)]
      sacCoinEq := fun _ _ _ => rfl
      syncMaskMatch := fun _ _ hloc => by simp [realSyncMask0, s', hloc] }
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := hS.pivot_vals_eq hI rfl rfl
    (fun u hu => by simp [s', hh0, show u ≠ w from fun h => by simp [h, hsc0] at hu,
      hI.pwf0.not_ready_of_not_sc hu]) rfl
    (fun u t h => hI.pwf0.not_sacDOpen_of_not_ss h) rfl rfl
    (fun u t h => hI.pwf0.not_sacCoinOpen_of_not_cc h) rfl
  refine RealSnap.ext (AuthGMWHybridState.ext (funext fun i => ?_) rfl)
    (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm
  by_cases hi : i ∈ C
  · simp [mkRealSnap, mkRealParty, hi]
  · have hwcI : (fun u => sF'.wireCmd u i) = fun u => sF.wireCmd u i :=
      funext fun u => by simp [sF', hi]
    have hivI : (fun u => sF'.inputVal u i) = fun u => sF.inputVal u i :=
      funext fun u => by simp [sF', hi]
    have hopI : (fun u => if sF'.opened u i then sF'.wires u else none) =
        fun u => if sF.opened u i then sF.wires u else none := funext fun u => by
      cases ho : sF.opened u i
      · rfl
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.ideal.openedWire u i ho)
        simp [hb, hwm u b hb]
    rcases eq_or_ne i (pivot C hH) with rfl | hi0
    · simp only [mkRealSnap, mkRealParty, hh0, ↓reduceIte, hwcI, hivI, hopI,
        show sF'.openVote = sF.openVote from rfl, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
      simp [s', hh0]
    · simp only [mkRealSnap, mkRealParty, hi, hi0, ↓reduceIte, hwcI, hivI, hopI,
        show sF'.openVote = sF.openVote from rfl]
      simp [s', hi]

/-- Single-step simulation for `.finalizeWire w op`. -/
theorem step_finalizeWire (hI : Inv κ (cap κ) C hH s sF) (w : ℕ) (op : AuthGMWWireOp n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finalizeWire w op)))) s sF := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  by_cases hcan : canFinalizePure κ (cap κ) C s.st s.mh s.hm w op = true
  · have hall := (canFinalizePure_eq_true_iff _ _ _ _ _ _ _ _).mp hcan
    have hcf0 := unpack_partyCanFinalize hh0 (hall (pivot C hH))
    have hst0 := hI.pwf0.shareComStarted w hcf0.shareCom
    have hib : op.inBounds (cap κ) = true := hI.ideal.cmdInBounds w (pivot C hH) op
      ((hI.ideal.wireCmdStarted _ hh0 w hst0).1.symm.trans hcf0.wireCmd)
    have hwNone : sF.wires w = none := Option.not_isSome_iff_eq_none.mp fun hs => by
      simpa [hcf0.notReady] using (hI.ideal.readyEq _ hh0 w).trans hs
    let sF₁ := wireVoteIdeal κ (pivot C hH) s.mh s.hm w op (· ∈ C) sF
    have hsF1 : _ = sF₁ := applyCorruptInputs_wireVote_eq κ C (pivot C hH) s.mh s.hm w op sF
      (hI.ideal.capF.symm ▸ hcf0.hw) (hI.ideal.capF.symm ▸ hib)
      (fun j hj => hI.ideal.corruptCmdNone w j hj (by simp [hwNone]))
    have hallCmd : ∀ i : Fin n, sF₁.wireCmd w i = some op := fun i => by
      by_cases hi : i ∈ C
      · simp [sF₁, hi]
      · have hcfi := unpack_partyCanFinalize hi (hall i)
        simpa [sF₁, hi] using (hI.ideal.wireCmdStarted i hi w
          ((hI.pwf i hi).shareComStarted w hcfi.shareCom)).1.symm.trans hcfi.wireCmd
    obtain ⟨v, hv⟩ : ∃ v, sF₁.evalWireOp w op = some v := Option.isSome_iff_exists.mp (by
      rw [AuthGMWState.evalWireOp_isSome_iff_deps]
      cases op with
      | input owner =>
        by_cases ho : owner ∈ C
        · simp [sF₁, ho]
        · simpa [sF₁, ho] using hI.ideal.cmdInputVal w owner
            (by simpa [sF₁, ho] using hallCmd owner)
      | gate g =>
        exact fun u hu => (hI.ideal.readyEq _ hh0 u).symm.trans
          (hI.pwf0.startedDeps w _ hst0 hcf0.wireCmd u hu))
    let sF' := { sF₁ with wires := fun u => if u = w then some v else sF₁.wires u }
    have hdel : sF₁.onBackdoor (.deliverWire w op) = (.ack, sF') := by
      rw [AuthGMWState.onBackdoor, ite_eq_left ⟨hI.ideal.capF.symm ▸ hcf0.hw,
        hI.ideal.capF.symm ▸ hib, by simp [sF₁, (hI.ideal.abortedEq _ hh0).symm.trans hcf0.aborted],
        by simp [sF₁, hwNone], hallCmd⟩, hv]
    have hjump : ∀ ω, (v ^^ xorPeers (pivot C hH) fun k =>
        mhBit s.mh k (mpGMWMultiSlot n κ w .share)) =
        realShare0 κ (cap κ) C (pivot C hH) s sF ω w := fun ω => by
      cases op with
      | input owner =>
        exact readyJump_input hI ω hall
          (by simpa [AuthGMWState.evalWireOp, sF₁, wireVoteIdeal] using hv)
      | gate g =>
        cases g with
        | and _ _ =>
          exact readyJump_and hI ω hcf0
            (fun h hh => (unpack_partyCanFinalize hh (hall h)).shareCom) hv
        | const _ | not _ | xor _ _ =>
          exact readyJump_lin hI ω (fun _ _ h => by cases h) hcf0 hv
    obtain ⟨hInv', hbud⟩ := finalize_inv hI hib hall (v := v)
    refine step_net_det (s' := { s with st := readyAllSt C w s.st }) (sF' := sF') (rep := .ack)
      (fun ω => ?_) (by simp only [simNet, pivot?_eq_some hH, ite_eq_left hcan, simRun_bind,
        simRun_forCorrupt, PMF.pure_bind, simRun_back, hsF1, hdel, simRun_pure, setReadyAll_eq])
      hInv' hbud
    simp only [realNetStep, hI.canFinalizePure_mkReal ω w op, ite_eq_left hcan, setReadyAll_eq]
    exact congrArg (fun r => PMF.pure (AuthGMWNetR.ack, r))
      (finalize_snap hI ω hcf0.shareCom hwNone (hjump ω))
  · exact step_net_noop hI (rep := .ack)
      (fun ω => by simp only [realNetStep, hI.canFinalizePure_mkReal ω w op, ite_eq_right hcan])
      (by simp only [simNet, pivot?_eq_some hH, ite_eq_right hcan, simRun_pure])

end Finalize

private example (cap : ℕ → ℕ) (κ w : ℕ) (op2 : AuthGMWWireOp 2) (op1 : AuthGMWWireOp 1) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    StepOK cap κ C hH (.inr (.inr (.outer (.finalizeWire w op2))))
      (initState 2 κ (cap κ) C) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.finalizeWire w op1))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } :=
  ⟨step_finalizeWire (Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩) w op2,
   step_finalizeWire (Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩) w op1⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
