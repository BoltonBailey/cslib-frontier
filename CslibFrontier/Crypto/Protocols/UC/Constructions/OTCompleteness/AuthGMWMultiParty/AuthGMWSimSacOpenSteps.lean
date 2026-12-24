/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSound

/-!
# Sacrificing-Opening and Verification Step Discharges for `authGMWProtocol`

Discharges `StepOK` for the four opening and verification sacrificing-check outer-network queries:
`sacOpenCoin` (revealing the pivot's `CoinKey.sacCoin` coin and applying `closeTo_unifBool_halve`
on alive equivocating AND wires), `sacOpenD` (revealing `CoinKey.sacMask` masked by
`e && realReadyShare0 w₁`), `sacOpenV` (programming `pivotSacVVal` via `Inv.pivotSacVVal_eq_real`),
and `sacVerify` (recording `SyncSacWF.sacVerInv` for the pivot).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacOpenCoin`: `sacOpenCoin` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacOpenD`: `sacOpenD` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacOpenV`: `sacOpenV` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacVerify`: `sacVerify` step discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

section SacOpen

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared helpers for `mh.bits`- and `hm`-preserving sacrifice transitions -/

private structure SacBaseEq (p p' : AuthGMWPartyState n) : Prop where
  ready : p'.ready = p.ready := by rfl
  aborted : p'.aborted = p.aborted := by rfl
  opened : p'.opened = p.opened := by rfl
  zeroCommitted : p'.zeroCommitted = p.zeroCommitted := by rfl
  started : p'.started = p.started := by rfl
  wireCmd : p'.wireCmd = p.wireCmd := by rfl
  shareCommitted : p'.shareCommitted = p.shareCommitted := by rfl
  sacStarted : p'.sacStarted = p.sacStarted := by rfl
  sacProdCommitted : p'.sacProdCommitted = p.sacProdCommitted := by rfl
  sacCoinCommitted : p'.sacCoinCommitted = p.sacCoinCommitted := by rfl
  syncMaskCommitted : p'.syncMaskCommitted = p.syncMaskCommitted := by rfl
  openStarted : p'.openStarted = p.openStarted := by rfl
  openSent : p'.openSent = p.openSent := by rfl
  share : p'.share = p.share := by rfl
  locAnd : p'.locAnd = p.locAnd := by rfl
  crossShare : p'.crossShare = p.crossShare := by rfl
  sacMask : p'.sacMask = p.sacMask := by rfl
  sacProd : p'.sacProd = p.sacProd := by rfl
  syncMaskBit : p'.syncMaskBit = p.syncMaskBit := by rfl
  syncVerified : p'.syncVerified = p.syncVerified := by rfl

private theorem subMono_of_same_bits {s' : AuthGMWSimState n}
    (hmh : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits) (hhm : s'.hm = s.hm) :
    SubMono s s' :=
  ⟨fun k _ _ h => by rwa [hmh k], fun _ _ _ _ h => by rwa [hhm],
   fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm]⟩

private theorem mkRealMH_pivot_bit {c : ℕ} (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {sl : AuthGMWMultiSlot n} (hib : sl.inBounds κ)
    (hocc : honMHOcc (pivot C hH) (s.st.party (pivot C hH)) w sl = true) :
    ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).bits (mpGMWMultiSlot n κ w sl) =
      some (realMHBit0 κ c C (pivot C hH) s sF ω (mpGMWMultiSlot n κ w sl)) := by
  have hs : ((s.mh.bank (pivot C hH)).bits (mpGMWMultiSlot n κ w sl)).isSome = true := by
    rwa [hI.occ.mhOcc _ (pivot_notMem hH) w sl hib]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  simp [mkRealMH, liftMH, hb]

private theorem mkRealMH_pivot_val {c : ℕ} (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {sl : AuthGMWMultiSlot n} (hib : sl.inBounds κ)
    (hocc : honMHOcc (pivot C hH) (s.st.party (pivot C hH)) w sl = true) {v : Bool}
    (hv : realMHBit0 κ c C (pivot C hH) s sF ω (mpGMWMultiSlot n κ w sl) = v) :
    ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).bits (mpGMWMultiSlot n κ w sl) =
      some v :=
  hv ▸ mkRealMH_pivot_bit hI ω hib hocc

private theorem mkRealMH_pivot_share {c : ℕ} (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} (hr : (s.st.party (pivot C hH)).ready w = true) :
    ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).bits
        (mpGMWMultiSlot n κ w .share) =
      some (realReadyShare0 κ (pivot C hH) s sF w) :=
  mkRealMH_pivot_val hI ω (sl := .share) trivial (hI.pwf0.readyShareCom w hr)
    (by simp [realMHBit0, decodeMultiSlot_encode (sl := .share) trivial, realShare0, hr])

private theorem mh_np_bit {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (hi0 : i ≠ pivot C hH) {w : ℕ} {sl : AuthGMWMultiSlot n} (hib : sl.inBounds κ)
    (hocc : honMHOcc i (s.st.party i) w sl = true) :
    (s.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal i (s.st.party i) w sl) :=
  hI.np.mhVal i hi hi0 w sl hib (by rwa [hI.occ.mhOcc i hi w sl hib])

private theorem mhOpenLin_sacD {mh : MultiHComState n} {i : Fin n} {w w₁ t : ℕ} {e a x : Bool}
    (ha : (mh.bank i).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some a)
    (hx : (mh.bank i).bits (mpGMWMultiSlot n κ w₁ .share) = some x) :
    (mh.bank i).allCommitted (mpGMWSacDIds n κ w w₁ t e) = true ∧
      xorBits (mh.bank i).bits (mpGMWSacDIds n κ w w₁ t e) = (a ^^ (e && x)) := by
  cases e <;> simp [MultiHComBank.allCommitted, mpGMWSacDIds, xorBits, ha, hx]

private theorem mhOpenLin_sacV {mh : MultiHComState n} {i : Fin n} {w w₂ t : ℕ}
    {e d cp z y : Bool}
    (hc : (mh.bank i).bits (mpGMWMultiSlot n κ w (.sacProd t)) = some cp)
    (hz : (mh.bank i).bits (mpGMWMultiSlot n κ w .share) = some z)
    (hy : (mh.bank i).bits (mpGMWMultiSlot n κ w₂ .share) = some y) :
    (mh.bank i).allCommitted (mpGMWSacVIds n κ w w₂ t e d) = true ∧
      xorBits (mh.bank i).bits (mpGMWSacVIds n κ w w₂ t e d) = (cp ^^ (e && z) ^^ (d && y)) := by
  cases e <;> cases d <;> simp [MultiHComBank.allCommitted, mpGMWSacVIds, xorBits, hc, hz, hy]

private theorem mhOpenLin_eq {mh : MultiHComState n} {i : Fin n} {ids : List ℕ} {v : Bool}
    (hall : (mh.bank i).allCommitted ids = true) (hv : xorBits (mh.bank i).bits ids = v) :
    (mh.stepInput i (.openLin ids)).2 = mhSetOpened mh i ids v := by
  subst hv
  exact congrArg Prod.snd (MultiHComState.stepInput_openLin_eq hall)

private theorem mhBit_eq_of_bits {mh₁ mh₂ : MultiHComState n}
    (h : ∀ k, (mh₁.bank k).bits = (mh₂.bank k).bits) (k : Fin n) (id : ℕ) :
    mhBit mh₁ k id = mhBit mh₂ k id := by
  simp only [mhBit, h k]

private theorem sacCoinSum_eq_of_bits {h₀ : Fin n} {s' : AuthGMWSimState n}
    (hp0 : (s'.st.party h₀).sacCoinBit = (s.st.party h₀).sacCoinBit)
    (hmb : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits) (u t' : ℕ) :
    sacCoinSum κ h₀ s' u t' = sacCoinSum κ h₀ s u t' := by
  dsimp only [sacCoinSum]
  rw [hp0]
  exact congrArg _ (xorPeers_congr fun k _ => mhBit_eq_of_bits hmb k _)

private theorem sacBudget_split {c : ℕ} (hC : C ≠ ∅) (h₀ : Fin n) (s' : AuthGMWSimState n)
    {w : ℕ} (hw : w < c) :
    sacBudget κ c C h₀ s' = sacSlotBudget κ C h₀ s' w +
      ∑ u ∈ (Finset.range c).erase w, sacSlotBudget κ C h₀ s' u := by
  dsimp only [sacBudget]
  rw [ite_eq_right hC, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hw)]

private theorem sacDelta_eq_of_bits {mh₁ mh₂ : MultiHComState n}
    (h : ∀ k, (mh₁.bank k).bits = (mh₂.bank k).bits) (hm : PairMap n) :
    (∀ w w₁ w₂, sacDeltaZ κ C mh₁ hm w w₁ w₂ = sacDeltaZ κ C mh₂ hm w w₁ w₂) ∧
    (∀ w w₂ t, sacDeltaC κ C mh₁ hm w w₂ t = sacDeltaC κ C mh₂ hm w w₂ t) := by
  have hb : mhBit mh₁ = mhBit mh₂ := funext fun k => funext fun id => mhBit_eq_of_bits h k id
  exact ⟨fun _ _ _ => by simp only [sacDeltaZ, hb], fun _ _ _ => by simp only [sacDeltaC, hb]⟩

private theorem sacFlag_upd_wf {g g' f : ℕ × ℕ → Bool} {w t : ℕ}
    (hg : g' = Function.update g (w, t) true) (hpre : f (w, t) = true)
    (hold : ∀ u t', g (u, t') = true → f (u, t') = true) :
    ∀ u t', g' (u, t') = true → f (u, t') = true := fun u t' h => by
  rw [hg] at h
  by_cases he : (u, t') = (w, t)
  · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact hpre
  · rw [Function.update_of_ne he] at h
    exact hold u t' h

private theorem sacFlag_prev_mono {g g' h : ℕ × ℕ → Bool} {w t : ℕ}
    (hg : g' = Function.update g (w, t) true)
    (hold : ∀ u t', h (u, t') = true → g (u, t') = true) :
    ∀ u t', h (u, t') = true → g' (u, t') = true := fun u t' hx => by
  rw [hg]
  by_cases he : (u, t') = (w, t) <;> simp [he, hold u t' hx]

private theorem sacFlag_upd_false {g f : ℕ × ℕ → Bool} {w t : ℕ}
    (hpre : f (w, t) = true) (hold : ∀ u t', f (u, t') = false → g (u, t') = false) :
    ∀ u t', f (u, t') = false → Function.update g (w, t) true (u, t') = false := fun u t' h => by
  have hne : (u, t') ≠ (w, t) := fun he => by
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    simp [hpre] at h
  rw [Function.update_of_ne hne, hold u t' h]

private theorem sacGuard_eq {c : ℕ} {i : Fin n} (hi : i ∉ C) {w t : ℕ}
    (f₁ f₂ : AuthGMWPartyState n → ℕ × ℕ → Bool)
    (h₁ : ∀ ω, f₁ (mkRealParty κ c C (pivot C hH) s sF ω i) = f₁ (s.st.party i))
    (h₂ : ∀ ω, f₂ (mkRealParty κ c C (pivot C hH) s sF ω i) = f₂ (s.st.party i))
    (ω : Coins n κ c) :
    (decide (w < c) && decide (t < κ + 1) &&
      !(mkRealParty κ c C (pivot C hH) s sF ω i).aborted &&
      f₁ (mkRealParty κ c C (pivot C hH) s sF ω i) (w, t) &&
      !f₂ (mkRealParty κ c C (pivot C hH) s sF ω i) (w, t)) =
    (decide (w < c) && decide (t < κ + 1) && !(s.st.party i).aborted &&
      f₁ (s.st.party i) (w, t) && !f₂ (s.st.party i) (w, t)) := by
  rw [(mkRealParty_flags κ c (pivot C hH) s sF ω hi).aborted, h₁ ω, h₂ ω]

private theorem step_sac_noop (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∉ C)
    {q : AuthGMWNetQ n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simSac κ (cap κ) C q s = pure s) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_noop hI (rep := .ack)
    (fun ω => by rw [hqR, ite_eq_right hi, hreal ω, PMF.pure_map])
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_pure])

private theorem step_sac_det {i : Fin n} (hi : i ∉ C)
    {q : AuthGMWNetQ n} {s' : AuthGMWSimState n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s' sF ω))
    (hideal : simSac κ (cap κ) C q s = pure s')
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_det (rep := .ack)
    (fun ω => by rw [hqR, ite_eq_right hi, hreal ω, PMF.pure_map])
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_pure]) hInv' hbud

private theorem step_sac_reveal_xor {q : AuthGMWNetQ n} {s' : Bool → AuthGMWSimState n}
    (key : CoinKey n κ (cap κ)) (shift : Coins n κ (cap κ) → Bool)
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if pivot C hH ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if pivot C hH ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω b, realSacStep κ (cap κ) q
        (mkRealSnap κ (cap κ) C (pivot C hH) s sF (Function.update ω key b)) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) (s' (b ^^ shift ω)) sF ω))
    (hideal : simSac κ (cap κ) C q s = (ProbOracleComp.sample unifBool >>= fun b => pure (s' b)))
    (hInv' : ∀ b, Inv κ (cap κ) C hH (s' b) sF)
    (hbud : ∀ b, totalBudget κ (cap κ) C (pivot C hH) (s' b, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_reveal_xor (rep := fun _ => .ack) key shift
    (fun ω b => by rw [hqR, ite_eq_right (pivot_notMem hH), hreal ω b, PMF.pure_map])
    (by rw [hqS, ite_eq_right (pivot_notMem hH), hideal, simRun_map_sample_pure])
    hInv' hbud

private theorem step_sac_guard (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} {q : AuthGMWNetQ n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (g : Bool)
    (hfailR : i ∉ C → ¬ g = true → ∀ ω,
      realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
        PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hfailS : i ∉ C → ¬ g = true → simSac κ (cap κ) C q s = pure s)
    (hpass : i ∉ C → g = true → StepOK cap κ C hH (.inr (.inr (.outer q))) s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  by_cases hi : i ∈ C
  · exact step_net_noop hI (rep := .ack) (fun _ => by rw [hqR, ite_eq_left hi])
      (by rw [hqS, ite_eq_left hi, simRun_pure])
  · by_cases hg : g = true
    · exact hpass hi hg
    · exact step_sac_noop hI hi hqR hqS (hfailR hi hg) (hfailS hi hg)

private theorem step_sac_flag_guard (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} {w t : ℕ}
    {q : AuthGMWNetQ n} {f₁ f₂ : AuthGMWPartyState n → ℕ × ℕ → Bool}
    {bodyR : RealSnap n → PMF (RealSnap n)}
    {bodyS : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)}
    (hf₁ : ∀ {ω}, RealPartyFlags κ (cap κ) C (pivot C hH) s sF ω i →
      f₁ (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i) = f₁ (s.st.party i))
    (hf₂ : ∀ {ω}, RealPartyFlags κ (cap κ) C (pivot C hH) s sF ω i →
      f₂ (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i) = f₂ (s.st.party i))
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hbodyR : ∀ r, realSacStep κ (cap κ) q r =
      if decide (w < cap κ) && decide (t < κ + 1) && !(r.st.party i).aborted &&
          f₁ (r.st.party i) (w, t) && !f₂ (r.st.party i) (w, t) then bodyR r else PMF.pure r)
    (hbodyS : simSac κ (cap κ) C q s =
      if decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted &&
          f₁ (s.st.party i) (w, t) && !f₂ (s.st.party i) (w, t) then bodyS else pure s)
    (hpass : i ∉ C → w < cap κ → t < κ + 1 →
      f₁ (s.st.party i) (w, t) = true → f₂ (s.st.party i) (w, t) = false →
      (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted &&
        f₁ (s.st.party i) (w, t) && !f₂ (s.st.party i) (w, t)) = true →
      (∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
        bodyR (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω)) →
      simSac κ (cap κ) C q s = bodyS →
      StepOK cap κ C hH (.inr (.inr (.outer q))) s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  have hge : ∀ (hi : i ∉ C) ω, _ = _ := fun hi =>
    sacGuard_eq (s := s) (sF := sF) (w := w) (t := t) hi f₁ f₂
      (fun ω => hf₁ (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi))
      (fun ω => hf₂ (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi))
  refine step_sac_guard hI hqR hqS
    (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party i).aborted &&
      f₁ (s.st.party i) (w, t) && !f₂ (s.st.party i) (w, t))
    (fun hi hg ω => by
      rw [hbodyR, ite_eq_right (by
        dsimp only [mkRealSnap]
        rwa [hge hi ω])])
    (fun _ hg => by rw [hbodyS, ite_eq_right hg])
    fun hi hg => by
      have ⟨⟨⟨⟨hw, ht⟩, _⟩, h₁⟩, h₂⟩ :
          (((w < cap κ ∧ t < κ + 1) ∧ (s.st.party i).aborted = false) ∧
            f₁ (s.st.party i) (w, t) = true) ∧ f₂ (s.st.party i) (w, t) = false := by
        simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
      exact hpass hi hw ht h₁ h₂ hg
        (fun ω => by
          rw [hbodyR, ite_eq_left (by
            dsimp only [mkRealSnap]
            exact (hge hi ω).trans hg)])
        (by rw [hbodyS, ite_eq_left hg])

private theorem sacFlag_pwf {c : ℕ} {i : Fin n} {p p' : AuthGMWPartyState n}
    (hp : PartyWF κ c i p) (hb : SacBaseEq p p')
    (hco : ∀ u t', p'.sacCoinOpened (u, t') = true → p'.sacCoinCommitted (u, t') = true)
    (hdo : ∀ u t', p'.sacDOpened (u, t') = true → p'.sacCoinOpened (u, t') = true)
    (hvo : ∀ u t', p'.sacVOpened (u, t') = true → p'.sacDOpened (u, t') = true)
    (hvr : ∀ u t', p'.sacVerified (u, t') = true → p'.sacVOpened (u, t') = true)
    (hvrMono : ∀ u t', p.sacVerified (u, t') = true → p'.sacVerified (u, t') = true) :
    PartyWF κ c i p' :=
  let hq : PartyWF κ c i { p' with
      sacCoinOpened := p.sacCoinOpened, sacDOpened := p.sacDOpened
      sacVOpened := p.sacVOpened, sacVerified := p.sacVerified } :=
    hp.of_same_flags hb.started hb.wireCmd hb.shareCommitted hb.ready hb.sacStarted
      hb.sacProdCommitted hb.sacCoinCommitted rfl rfl rfl rfl hb.syncMaskCommitted
      hb.openStarted hb.openSent
  { hq with
    readySacVer := fun u u₁ u₂ hr hwu t' ht' =>
      hvrMono u t' (hp.readySacVer u u₁ u₂ (hb.ready ▸ hr) (hb.wireCmd ▸ hwu) t' ht')
    sacCoinOpenWF := hco, sacDOpenWF := hdo, sacVOpenWF := hvo, sacVerWF := hvr }

private theorem sacFlag_inv_core {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hmhB : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hmhS : MHSound κ c (pivot C hH) s'.mh)
    (hhm : s'.hm = s.hm) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hpwf' : PartyWF κ c i p') (hss' : SyncSacWF κ c C (pivot C hH) s')
    (hb : SacBaseEq (s.st.party i) p')
    (hcb : i ≠ pivot C hH → p'.sacCoinBit = (s.st.party i).sacCoinBit) :
    Inv κ c C hH s' sF where
  ideal := hI.ideal.of_updParty_same hst hb.ready hb.aborted hb.opened hb.started hb.wireCmd
    hb.openStarted
  mh := hmhS
  hm := hhm ▸ hI.hm
  pwf := hst ▸ pwf_updParty hI.pwf fun _ => hpwf'
  occ := hI.occ.of_updParty_same_occ hst hmhB hhm hpO hb.zeroCommitted hb.started hb.wireCmd
    hb.shareCommitted hb.sacStarted hb.sacProdCommitted hb.sacCoinCommitted hb.syncMaskCommitted
    hb.openStarted hb.openSent
  np := NonPivotBits.of_updParty_same_vals hI (subMono_of_same_bits hmhB hhm) hst
    (fun k _ _ => hmhB k) (fun _ _ _ _ => by rw [hhm]) hb.zeroCommitted (fun _ => hb.started)
    (fun _ => hb.wireCmd) (fun _ => hb.shareCommitted) (fun _ => hb.sacProdCommitted)
    (fun _ => hb.share) (fun _ => hb.locAnd) (fun _ => hb.crossShare) (fun _ => hb.sacMask)
    (fun _ => hb.sacProd) hcb (fun _ => hb.syncMaskBit)
  ss := hss'

private theorem sacFlag_np_inv_bud {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} (hi : i ∉ C) (hi0 : i ≠ pivot C hH) {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hmhB : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hmhOp : ∀ k, k ≠ i → (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hmhS : MHSound κ c (pivot C hH) s'.mh)
    (hhm : s'.hm = s.hm) (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hpO : s'.pivotOpenD = s.pivotOpenD) (hpwf' : PartyWF κ c i p')
    (hb : SacBaseEq (s.st.party i) p') (hcb : p'.sacCoinBit = (s.st.party i).sacCoinBit) :
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  have hsub : SubMono s s' := subMono_of_same_bits hmhB hhm
  have hp0 : s'.st.party (pivot C hH) = s.st.party (pivot C hH) := by
    rw [hst, updParty_of_ne _ hi0.symm]
  have hpub : s'.st.pub = s.st.pub := by
    rw [hst]
    rfl
  obtain ⟨hss', hbud⟩ := syncSac_and_budget_of_mono hI hsub
    (fun k hk _ _ h => by rwa [hmhOp k (fun he => hi (he ▸ hk))])
    (fun _ _ _ _ _ h => by rwa [hhm])
    (fun _ _ _ => by rw [hpub])
    (fun _ _ _ h => hpub ▸ h)
    (fun v _ _ => by
      rw [hst, updParty_proj s.st i p' AuthGMWPartyState.syncVerified hb.syncVerified])
    (fun _ => by rw [hp0])
    (fun j _ _ _ => by
      rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacCoinCommitted hb.sacCoinCommitted j])
    (fun _ _ h => by rwa [hp0]) (fun _ _ => by rw [hp0]) (fun _ _ => by rw [hp0])
    (fun _ _ => by rw [hp0]) (fun _ _ => by rw [hp0]) (fun _ _ _ => by rw [hp0])
    (fun _ _ _ => ⟨by rw [hp0], by rw [hpD]⟩) (fun _ _ _ => ⟨by rw [hp0], by rw [hpV]⟩)
  exact ⟨sacFlag_inv_core hI hst hmhB hmhS hhm hpO hpwf' hss' hb (fun _ => hcb), hbud⟩

private theorem sacOpen_snap_np {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (hi0 : i ≠ pivot C hH) {p' pR : AuthGMWPartyState n} {ids : List ℕ} {v : Bool}
    (ω : Coins n κ c) (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hall : (s.mh.bank i).allCommitted ids = true) (hv : xorBits (s.mh.bank i).bits ids = v)
    (hpR : { p' with
        wireCmd := fun u => sF.wireCmd u i
        inputVal := fun u => sF.inputVal u i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun u => if sF.opened u i then sF.wires u else none } = pR) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨r.st.updParty i pR, (r.mh.stepInput i (.openLin ids)).2, r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH)
        { s with
          st := s.st.updParty i p'
          mh := mhSetOpened s.mh i ids v } sF ω := by
  let s' := { s with
    st := s.st.updParty i p'
    mh := mhSetOpened s.mh i ids v }
  have hsub : SubMono s s' := subMono_of_same_bits (mhSetOpened_bits s.mh i ids v) rfl
  have hS := PivotStable.of_same_pivot hI hsub (updParty_of_ne s.st hi0.symm p') rfl rfl rfl
    (fun _ _ h => h) (fun _ _ _ => rfl)
    (inShift_eq_of_updParty_wcMono hI rfl (fun _ _ _ _ h => by rwa [hwc])) ω
  have hbk := mkRealMH_bank_of_ne κ c C hi0 s sF ω
  have hopen : ((mkRealMH κ c C (pivot C hH) s sF ω).stepInput i (.openLin ids)).2 =
      mhSetOpened (mkRealMH κ c C (pivot C hH) s sF ω) i ids v :=
    mhOpenLin_eq (by rwa [hbk]) (by rwa [hbk])
  exact RealSnap.ext (hS.mkRealSt_updParty_other hI hi hi0 rfl hpR).symm
    (hopen.trans (hS.mkRealMH_setOpened hI i ids v rfl).symm)
    (hS.mkRealHM_eq_of_eq hI rfl).symm

private theorem sacFlag_pivotStable {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} {p' : AuthGMWPartyState n} (hsub : SubMono s s')
    (hst : s'.st = s.st.updParty i p')
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hb : SacBaseEq (s.st.party i) p')
    (hco : p'.sacCoinOpened = (s.st.party i).sacCoinOpened)
    (hcb : p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hdo : p'.sacDOpened = (s.st.party i).sacDOpened)
    (hcv : p'.sacCoinVal = (s.st.party i).sacCoinVal) (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
  PivotStable.of_updParty_no_reveal hI hsub hst hpD hpO
    (fun _ _ _ h => by rwa [hb.wireCmd]) (fun _ _ h => by rwa [hb.started])
    (fun _ _ h => by rwa [hb.shareCommitted]) (fun _ => hb.ready)
    (fun _ _ _ h => by rwa [hb.sacStarted]) (fun _ _ _ h => by rwa [hb.sacProdCommitted])
    (fun _ _ _ h => by rwa [hb.sacCoinCommitted]) (fun _ => hco) (fun _ _ _ _ => by rw [hcb])
    (fun _ => hdo) (fun _ _ _ _ => by rw [hcv]) (fun _ => hb.openSent)
    (fun _ _ h => by rwa [hb.syncMaskCommitted]) ω

private theorem sacBudget_upd_le {c : ℕ} (hC : C ≠ ∅) (h₀ : Fin n) {s' : AuthGMWSimState n}
    {w : ℕ} (hw : w < c)
    (hoth : ∀ u, u ≠ w → sacSlotBudget κ C h₀ s' u = sacSlotBudget κ C h₀ s u)
    (hsync : syncBudget κ c C s' ≤ syncBudget κ c C s) :
    totalBudget κ c C h₀ (s', sF) ≤ sacSlotBudget κ C h₀ s' w +
      (syncBudget κ c C s + ∑ u ∈ (Finset.range c).erase w, sacSlotBudget κ C h₀ s u) := by
  have hsum : ∑ u ∈ (Finset.range c).erase w, sacSlotBudget κ C h₀ s' u =
      ∑ u ∈ (Finset.range c).erase w, sacSlotBudget κ C h₀ s u :=
    Finset.sum_congr rfl fun u hu => hoth u (Finset.mem_erase.mp hu).1
  rw [totalBudget, sacBudget_split hC _ _ hw, hsum, add_left_comm]
  exact add_le_add le_rfl (add_le_add hsync le_rfl)

private theorem sacOpen_np_det (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∉ C)
    (hi0 : i ≠ pivot C hH) {q : AuthGMWNetQ n} {p' pR : AuthGMWPartyState n}
    {ids : List ℕ} {v : Bool} (hpwf' : PartyWF κ (cap κ) i p')
    (hall : (s.mh.bank i).allCommitted ids = true) (hv : xorBits (s.mh.bank i).bits ids = v)
    (hb : SacBaseEq (s.st.party i) p') (hcb : p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hpR : { p' with
        wireCmd := fun u => sF.wireCmd u i
        inputVal := fun u => sF.inputVal u i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun u => if sF.opened u i then sF.wires u else none } = pR)
    (hreal : ∀ ω,
      let r := mkRealSnap κ (cap κ) C (pivot C hH) s sF ω
      realSacStep κ (cap κ) q r =
        PMF.pure ⟨r.st.updParty i pR, (r.mh.stepInput i (.openLin ids)).2, r.hm⟩)
    (hideal : simSac κ (cap κ) C q s = pure { s with
        st := s.st.updParty i p'
        mh := mhSetOpened s.mh i ids v }) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  let s' := { s with
    st := s.st.updParty i p'
    mh := mhSetOpened s.mh i ids v }
  obtain ⟨hInv', hbud⟩ := sacFlag_np_inv_bud hI hi hi0 (s' := s') (p' := p') rfl
    (mhSetOpened_bits _ _ _ _)
    (fun k hk => congrArg MultiHComBank.opened (mhSetOpened_bank_of_ne _ hk _ _))
    (hI.mh.setOpened i _ _ fun _ => ⟨hall, hv.symm⟩) rfl rfl rfl rfl hpwf' hb hcb
  exact step_sac_det hi hqR hqS
    (fun ω => (hreal ω).trans (congrArg PMF.pure (sacOpen_snap_np hI hi hi0 ω hb.wireCmd hall hv
      hpR))) hideal hInv' hbud

private theorem sacOpen_sync_same {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hmhB : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hmhOp : ∀ k, k ≠ pivot C hH → (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hhm : s'.hm = s.hm) (hb : SacBaseEq (s.st.party (pivot C hH)) p') :
    (∀ sk, sk.sender ∈ C → sk.verifier ∉ C → (s'.st.pub.syncChallenge sk).isSome = true →
      sk.valid κ c = true ∧ ∃ hne : sk.sender ≠ sk.verifier,
        ((s'.mh.bank sk.sender).bits
          (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true ∧
        ((s'.mh.bank sk.sender).bits
          (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))).isSome = true ∧
        (pairBit s'.hm sk.sender sk.verifier hne
          (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true ∧
        (pairBit s'.hm sk.sender sk.verifier hne
          (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true) ∧
    (∀ sk, sk.sender ∈ C → sk.verifier ∉ C → (s'.st.party sk.verifier).syncVerified sk = true →
      sk.valid κ c = true ∧ ∃ ch z,
        s'.st.pub.syncChallenge sk = some ch ∧ s'.st.pub.syncResponse sk = some z ∧
        ∃ hne : sk.sender ≠ sk.verifier,
          (s'.mh.bank sk.sender).opened
            (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) = some z ∧
          (pairBank s'.hm sk.sender sk.verifier hne).opened
            (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) = some z) ∧
    (∀ u, (s'.st.party (pivot C hH)).ready u = true → ∀ j ∈ C, ∀ h ∉ C, ∀ hne : j ≠ h, ∃ b,
      (s'.mh.bank j).bits (mpGMWMultiSlot n κ u .share) = some b ∧
        pairBit s'.hm j h hne (mpGMWPairSlot κ u .share) = some b) ∧
    (∀ j ∉ C, ∀ u t', (s'.st.party j).sacCoinCommitted (u, t') = true → ∀ k ∈ C,
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u .share)).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t'))).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacProd t'))).isSome = true ∧
      ∀ hne : k ≠ j, ∃ b,
        (s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t')) = some b ∧
          pairBit s'.hm k j hne (mpGMWPairSlot κ u (.sacMask t')) = some b) := by
  have hpub : s'.st.pub = s.st.pub := by
    rw [hst]
    rfl
  refine ⟨fun sk hsd hv hcs => ?_, fun sk hsd hv hvv => ?_,
    fun u hr j hj h hh hne => ?_, fun j hj u t' hc k hk => ?_⟩
  · rw [hpub] at hcs
    simpa only [hmhB, hhm] using hI.ss.syncChalCom sk hsd hv hcs
  · rw [hst, updParty_proj s.st _ p' AuthGMWPartyState.syncVerified hb.syncVerified] at hvv
    have hk0 : sk.sender ≠ pivot C hH := fun h => pivot_notMem hH (h ▸ hsd)
    simpa only [hpub, hmhOp _ hk0, hhm] using hI.ss.syncVerInv sk hsd hv hvv
  · rw [hst, updParty_self, hb.ready] at hr
    simpa only [hmhB, hhm] using hI.ss.readySync u hr j hj h hh hne
  · rw [hst, updParty_proj s.st _ p' AuthGMWPartyState.sacCoinCommitted hb.sacCoinCommitted] at hc
    simpa only [hmhB, hhm] using hI.ss.sacCoinComInv j hj u t' hc k hk

private theorem sacPivot_same_inv {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hmhB : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hmhOp : ∀ k, k ≠ pivot C hH → (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hmhS : MHSound κ c (pivot C hH) s'.mh)
    (hhm : s'.hm = s.hm) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hpwf' : PartyWF κ c (pivot C hH) p')
    (hb : SacBaseEq (s.st.party (pivot C hH)) p')
    (hco : p'.sacCoinOpened = (s.st.party (pivot C hH)).sacCoinOpened)
    (hcb : p'.sacCoinBit = (s.st.party (pivot C hH)).sacCoinBit)
    (hsDO : ∀ u t', p'.sacDOpened (u, t') = true →
      p'.sacCoinVal (u, t') = sacCoinSum κ (pivot C hH) s u t')
    (hsVO : ∀ u t' u₁ u₂, p'.sacVOpened (u, t') = true →
      (s.st.party (pivot C hH)).wireCmd u = some (.gate (.and u₁ u₂)) →
        p'.sacDVal (u, t') = (s'.pivotSacD (u, t') ^^
          xorPeers (pivot C hH) fun k => xorBits (s.mh.bank k).bits
            (mpGMWSacDIds n κ u u₁ t' (p'.sacCoinVal (u, t')))) ∧
        s'.pivotSacV (u, t') = pivotSacVVal κ C (pivot C hH) s.mh s.hm u u₁ u₂ t'
          (p'.sacCoinVal (u, t')) (p'.sacDVal (u, t')))
    (hsVr : ∀ u t' u₁ u₂, p'.sacVerified (u, t') = true →
      (s.st.party (pivot C hH)).wireCmd u = some (.gate (.and u₁ u₂)) →
        (sacDeltaC κ C s.mh s.hm u u₂ t' ^^
          (sacCoinSum κ (pivot C hH) s u t' && sacDeltaZ κ C s.mh s.hm u u₁ u₂)) = false) :
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  have hp0 : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
  have hsub : SubMono s s' := subMono_of_same_bits hmhB hhm
  obtain ⟨hdZ, hdC⟩ := sacDelta_eq_of_bits (κ := κ) (C := C) hmhB s.hm
  have hcs := sacCoinSum_eq_of_bits (κ := κ) (h₀ := pivot C hH) (s := s) (s' := s')
    (by rw [hp0, hcb]) hmhB
  obtain ⟨h1', h2', h3', h4'⟩ := sacOpen_sync_same hI hst hmhB hmhOp hhm hb
  obtain ⟨hnbSy, hbSy⟩ := syncBudget_le_of_mono hI hsub (fun _ _ _ => by rw [hst]; rfl)
  obtain ⟨hnbSa, hbSa⟩ := sacBudget_le_of_mono hI (s' := s') hsub
    (fun w op h => by rwa [hp0, hb.wireCmd])
    (fun w t => by rw [hp0, hco]) (fun w t _ => by rw [hp0, hcb])
  have hss' : SyncSacWF κ c C (pivot C hH) s' :=
    { syncChalCom := h1', syncVerInv := h2', readySync := h3', sacCoinComInv := h4'
      sacCoinOpenInv := fun u t' ho k hk => by
        rw [hmhB k]
        rw [hp0, hco] at ho
        exact hI.ss.sacCoinOpenInv u t' ho k hk
      sacDOpenInv := fun u t' hd => by
        rw [hp0] at hd ⊢
        rw [hcs u t']
        exact hsDO u t' hd
      sacVOpenInv := fun u t' u₁ u₂ hv hwu => by
        rw [hp0] at hv hwu ⊢
        rw [hb.wireCmd] at hwu
        simpa only [hmhB, hhm, pivotSacVVal, hdC, hdZ] using hsVO u t' u₁ u₂ hv hwu
      sacVerInv := fun u t' u₁ u₂ hv hwu => by
        rw [hp0] at hv hwu
        rw [hb.wireCmd] at hwu
        rw [hhm, hdC, hdZ, hcs u t']
        exact hsVr u t' u₁ u₂ hv hwu
      noBadSync := hnbSy, noBadSac := hnbSa }
  exact ⟨sacFlag_inv_core hI hst hmhB hmhS hhm hpO hpwf' hss' hb
    (fun h => absurd rfl h), add_le_add hbSy hbSa⟩

private theorem sacPivot_st_eq {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    {p' pR : AuthGMWPartyState n} (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hb : SacBaseEq (s.st.party (pivot C hH)) p')
    (hdo : ∀ u t', (s.st.party (pivot C hH)).sacStarted (u, t') = false →
      p'.sacDOpened (u, t') = false)
    (hco : ∀ u t', (s.st.party (pivot C hH)).sacCoinCommitted (u, t') = false →
      p'.sacCoinOpened (u, t') = false)
    (hpR : { p' with
        wireCmd := fun w => sF.wireCmd w (pivot C hH)
        inputVal := fun w => sF.inputVal w (pivot C hH)
        openVote := fun wr => sF.openVote wr.1 wr.2 (pivot C hH)
        opened := fun w => if sF.opened w (pivot C hH) then sF.wires w else none
        share := realShare0 κ c C (pivot C hH) s sF ω
        locAnd := realLocAnd0 κ (pivot C hH) s sF
        crossShare := fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2
        syncMaskBit := realSyncMask0 κ c C (pivot C hH) s sF ω
        sacMask := fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2
        sacProd := fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2
        sacCoinBit := fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2 } = pR) :
    (mkRealSnap κ c C (pivot C hH) s' sF ω').st =
      (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty (pivot C hH) pR := by
  have hp0 : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hS.pivot_vals_eq hI
    (by rw [hp0, hb.started]) (by rw [hp0, hb.shareCommitted])
    (fun u h => by
      rw [hp0, hb.ready]
      exact hI.pwf0.not_ready_of_not_sc h)
    (by rw [hp0, hb.sacStarted])
    (fun u t' h => by
      rw [hp0]
      exact hdo u t' h)
    (by rw [hp0, hb.sacProdCommitted]) (by rw [hp0, hb.sacCoinCommitted])
    (fun u t' h => by
      rw [hp0]
      exact hco u t' h)
    (by rw [hp0, hb.syncMaskCommitted])
  exact mkRealSt_updParty_pivot (s := s) (s' := s') (sF := sF) (ω := ω) (ω' := ω')
    (p' := p') hst (by
      dsimp only [mkRealParty]
      simp only [pivot_notMem hH, ↓reduceIte, hp0, v1, v2, v3, v4, v5, v6, v7, hpR])

private theorem sacOpen_snap_pivot {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    {p' pR : AuthGMWPartyState n} {ids : List ℕ} {v : Bool}
    (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hmh : s'.mh = mhSetOpened s.mh (pivot C hH) ids v) (hhm : s'.hm = s.hm)
    (hb : SacBaseEq (s.st.party (pivot C hH)) p')
    (hdo : ∀ u t', (s.st.party (pivot C hH)).sacStarted (u, t') = false →
      p'.sacDOpened (u, t') = false)
    (hco : ∀ u t', (s.st.party (pivot C hH)).sacCoinCommitted (u, t') = false →
      p'.sacCoinOpened (u, t') = false)
    (hall : ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).allCommitted ids = true)
    (hv : xorBits ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).bits ids = v)
    (hpR : { p' with
        wireCmd := fun w => sF.wireCmd w (pivot C hH)
        inputVal := fun w => sF.inputVal w (pivot C hH)
        openVote := fun wr => sF.openVote wr.1 wr.2 (pivot C hH)
        opened := fun w => if sF.opened w (pivot C hH) then sF.wires w else none
        share := realShare0 κ c C (pivot C hH) s sF ω
        locAnd := realLocAnd0 κ (pivot C hH) s sF
        crossShare := fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2
        syncMaskBit := realSyncMask0 κ c C (pivot C hH) s sF ω
        sacMask := fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2
        sacProd := fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2
        sacCoinBit := fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2 } = pR) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨r.st.updParty (pivot C hH) pR, (r.mh.stepInput (pivot C hH) (.openLin ids)).2, r.hm⟩ :
        RealSnap n) = mkRealSnap κ c C (pivot C hH) s' sF ω' :=
  RealSnap.ext (sacPivot_st_eq hI hS hst hb hdo hco hpR).symm
    ((mhOpenLin_eq hall hv).trans (hS.mkRealMH_setOpened hI _ ids v hmh).symm)
    (hS.mkRealHM_eq_of_eq hI hhm).symm

private theorem realSacMask0_eq_of_upd {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hsub : SubMono s s') {u t' : ℕ}
    (hss : (s.st.party (pivot C hH)).sacStarted (u, t') = true)
    (hdo : (s'.st.party (pivot C hH)).sacDOpened (u, t') =
      (s.st.party (pivot C hH)).sacDOpened (u, t'))
    (hwc : (s'.st.party (pivot C hH)).wireCmd u = (s.st.party (pivot C hH)).wireCmd u)
    (hcv : (s'.st.party (pivot C hH)).sacCoinVal (u, t') =
      (s.st.party (pivot C hH)).sacCoinVal (u, t'))
    (hss' : (s'.st.party (pivot C hH)).sacStarted (u, t') =
      (s.st.party (pivot C hH)).sacStarted (u, t'))
    (hpD : s'.pivotSacD (u, t') = s.pivotSacD (u, t'))
    (hω : ∀ (hu : u < c) (ht' : t' < κ + 1),
      ω' (.sacMask ⟨u, hu⟩ ⟨t', ht'⟩) = ω (.sacMask ⟨u, hu⟩ ⟨t', ht'⟩)) :
    realSacMask0 κ c (pivot C hH) s' sF ω' u t' =
      realSacMask0 κ c (pivot C hH) s sF ω u t' := by
  dsimp only [realSacMask0]
  simp only [hdo, hwc, hcv, hss', hpD]
  by_cases hd : (s.st.party (pivot C hH)).sacDOpened (u, t') = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨hst0, _, u₁, _, hwu⟩ := hI.pwf0.sacStartedWF u t' hss
    have hru := hI.pwf0.startedDeps u _ hst0 hwu u₁ (by simp [AuthGMWWireOp.deps])
    simp only [hwu, realReadyShare0_eq_of_mono hI hsub (fun _ _ h => h) hru]
  · rw [ite_eq_right hd, ite_eq_right hd]
    split_ifs with hb
    · exact hω hb.2.1 hb.2.2
    · rfl

private theorem sacReveal_pivotStable {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {p' : AuthGMWPartyState n} {ω ω' : Coins n κ c}
    (hsub : SubMono s s') (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hpO : s'.pivotOpenD = s.pivotOpenD) (hb : SacBaseEq (s.st.party (pivot C hH)) p')
    (hpad : ∀ w r, ω' (.openPad w r) = ω (.openPad w r))
    (hsmk : ∀ v k w r, ω' (.syncMask v k w r) = ω (.syncMask v k w r))
    (hsacMaskEq : ∀ w t, (s.st.party (pivot C hH)).sacStarted (w, t) = true →
      realSacMask0 κ c (pivot C hH) s' sF ω' w t = realSacMask0 κ c (pivot C hH) s sF ω w t)
    (hsacCoinEq : ∀ w t, (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true →
      realSacCoin0 κ c (pivot C hH) s' ω' w t = realSacCoin0 κ c (pivot C hH) s ω w t) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω' :=
  have hp0 : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
  { sub := hsub, wiresMono := fun _ _ h => h, inVal0Mono := fun _ _ _ => rfl
    inShiftEq := inShift_eq_of_updParty_wcMono hI hst (fun _ _ _ _ h => by rwa [hb.wireCmd])
    wc0Mono := fun _ _ h => by rwa [hp0, hb.wireCmd]
    started0Mono := fun _ h => by rwa [hp0, hb.started]
    sc0Mono := fun _ h => by rwa [hp0, hb.shareCommitted]
    ready0Mono := fun _ h => by rwa [hp0, hb.ready]
    ready0Jump := fun u h0 h1 => by
      rw [hp0, hb.ready, h0] at h1
      cases h1
    sacProd0Mono := fun _ _ h => by rwa [hp0, hb.sacProdCommitted]
    sacMaskEq := hsacMaskEq
    padEq := fun u h _ _ _ => by
      dsimp only [realPad0]
      simp only [hp0, hpO, hb.openSent]
      by_cases hos : (s.st.party (pivot C hH)).openSent (u, h) = true
      · rw [ite_eq_left hos, ite_eq_left hos]
        have hr := hI.pwf0.openStartedWF u h (hI.pwf0.openSentWF u h hos).1
        rw [realReadyShare0_eq_of_mono hI hsub (fun _ _ h => h) hr]
      · rw [ite_eq_right hos, ite_eq_right hos]
        split_ifs
        · exact hpad _ h
        · rfl
    sacCoinEq := hsacCoinEq
    syncMaskMatch := fun sk _ hloc => by
      have hpub : s'.st.pub = s.st.pub := by
        rw [hst]
        rfl
      dsimp only [realSyncMask0]
      simp only [hp0, hb.syncMaskCommitted, hpub]
      split_ifs
      · cases s.st.pub.syncChallenge sk <;> cases s.st.pub.syncResponse sk <;> simp [hloc, hsmk]
      · rfl }

/-! ### `sacOpenCoin` -/

private def sacOpenCoinPivotBody (κ : ℕ) (h₀ : Fin n) (w t : ℕ) (eBit : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party h₀
  { s with
    st := s.st.updParty h₀ { p with
      sacCoinOpened := Function.update p.sacCoinOpened (w, t) true
      sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
    mh := mhSetOpened s.mh h₀ (mpGMWSacCoinIds n κ w t) eBit }

private theorem sacOpenCoin_pivot_real {c : ℕ} (hI : Inv κ c C hH s sF)
    {w t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hcc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true)
    (hnco : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = false)
    (ω : Coins n κ c) (b : Bool) :
    let h₀ := pivot C hH
    let ωb := Function.update ω (.sacCoin ⟨w, hw⟩ ⟨t, ht⟩) b
    let r := mkRealSnap κ c C h₀ s sF ωb
    (⟨r.st.updParty h₀ { r.st.party h₀ with
        sacCoinOpened := Function.update (r.st.party h₀).sacCoinOpened (w, t) true },
      (r.mh.stepInput h₀ (.openLin (mpGMWSacCoinIds n κ w t))).2, r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C h₀ (sacOpenCoinPivotBody κ h₀ w t b s) sF ω := by
  let key : CoinKey n κ c := .sacCoin ⟨w, hw⟩ ⟨t, ht⟩
  let ωb := Function.update ω key b
  let p' := { s.st.party (pivot C hH) with
    sacCoinOpened := Function.update (s.st.party (pivot C hH)).sacCoinOpened (w, t) true
    sacCoinBit := Function.update (s.st.party (pivot C hH)).sacCoinBit (w, t) b }
  let s' := sacOpenCoinPivotBody κ (pivot C hH) w t b s
  have hp0 : s'.st.party (pivot C hH) = p' := updParty_self _ _ _
  have hsub : SubMono s s' := subMono_of_same_bits (mhSetOpened_bits _ _ _ _) rfl
  have hS := sacReveal_pivotStable hI hsub (p' := p') (ω := ωb) (ω' := ω) rfl rfl {}
    (fun _ _ => by simp [ωb, key]) (fun _ _ _ _ => by simp [ωb, key])
    (fun u t' hss => realSacMask0_eq_of_upd hI hsub hss (by simp [hp0, p']) (by simp [hp0, p'])
      (by simp [hp0, p']) (by simp [hp0, p']) rfl fun _ _ => by simp [ωb, key])
    (fun u t' _ => by
      dsimp only [realSacCoin0]
      simp only [hp0, p']
      by_cases he : (u, t') = (w, t)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        simp [hnco, hcc, hw, ht, ωb, key]
      · simp only [Function.update_of_ne he]
        split_ifs with ho hb
        · rfl
        · exact (Function.update_of_ne (fun hk => by
            simp only [key, CoinKey.sacCoin.injEq, Fin.mk.injEq] at hk
            exact he (Prod.ext hk.1 hk.2)) _ _).symm
        · rfl)
  have hbit := mkRealMH_pivot_val hI ωb (sl := .sacCoin t) ht hcc (v := b)
    (by simp [realMHBit0, decodeMultiSlot_encode (sl := .sacCoin t) ht, realSacCoin0,
      hnco, hcc, hw, ht, ωb, key])
  exact sacOpen_snap_pivot hI hS (p' := p') rfl rfl rfl {}
    (fun _ _ h => hI.pwf0.not_sacDOpen_of_not_ss h)
    (sacFlag_upd_false hcc fun _ _ => hI.pwf0.not_sacCoinOpen_of_not_cc)
    (by simp [MultiHComBank.allCommitted, mpGMWSacCoinIds, hbit])
    (by simp [mpGMWSacCoinIds, xorBits, hbit])
    (by
      dsimp only [mkRealSnap, mkRealParty, p', ωb, key]
      simp only [pivot_notMem hH, ↓reduceIte])

private structure SacOpenCoinFacts (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (w t : ℕ)
    (eBit : Bool) (s s' : AuthGMWSimState n) : Prop where
  coinSum : ∀ u t', (u, t') ≠ (w, t) → sacCoinSum κ h₀ s' u t' = sacCoinSum κ h₀ s u t'
  equiv : ∀ u, sacEquiv κ C h₀ s' u ↔ sacEquiv κ C h₀ s u
  aliveRev : ∀ u, sacAlive κ C h₀ s' u → sacAlive κ C h₀ s u
  remOther : ∀ u, u ≠ w → sacRem κ h₀ s' u = sacRem κ h₀ s u
  budgetOther : ∀ u, u ≠ w → sacSlotBudget κ C h₀ s' u = sacSlotBudget κ C h₀ s u
  remSucc : sacRem κ h₀ s' w + 1 = sacRem κ h₀ s w
  slotBudgetLe : ¬ (sacEquiv κ C h₀ s w ∧ sacAlive κ C h₀ s w) →
    sacSlotBudget κ C h₀ s' w ≤ sacSlotBudget κ C h₀ s w
  notAliveBad : ∀ w₁ w₂, (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) →
    sacDeltaZ κ C s.mh s.hm w w₁ w₂ = true →
    eBit = !(sacDeltaC κ C s.mh s.hm w w₂ t ^^
      xorPeers h₀ fun k => mhBit s.mh k (mpGMWMultiSlot n κ w (.sacCoin t))) →
    ¬ sacAlive κ C h₀ s' w

private theorem sacOpenCoin_pivot_facts (h₀ : Fin n) {w t : ℕ} (ht : t < κ + 1)
    (hnco : (s.st.party h₀).sacCoinOpened (w, t) = false) (eBit : Bool) :
    SacOpenCoinFacts κ C h₀ w t eBit s (sacOpenCoinPivotBody κ h₀ w t eBit s) := by
  let s' := sacOpenCoinPivotBody κ h₀ w t eBit s
  have hmb : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits := mhSetOpened_bits _ _ _ _
  obtain ⟨hdZ, hdC⟩ := sacDelta_eq_of_bits (κ := κ) (C := C) hmb s.hm
  have hp0 : s'.st.party h₀ = { s.st.party h₀ with
      sacCoinOpened := Function.update (s.st.party h₀).sacCoinOpened (w, t) true
      sacCoinBit := Function.update (s.st.party h₀).sacCoinBit (w, t) eBit } := updParty_self _ _ _
  have hcs : ∀ u t', (u, t') ≠ (w, t) → sacCoinSum κ h₀ s' u t' = sacCoinSum κ h₀ s u t' :=
    fun u t' hne => by
      simp only [sacCoinSum, hp0, Function.update_of_ne hne]
      exact congrArg _ (xorPeers_congr fun k _ => mhBit_eq_of_bits hmb k _)
  have heq : ∀ u, sacEquiv κ C h₀ s' u ↔ sacEquiv κ C h₀ s u := fun u => by
    simp only [sacEquiv, sacReady, hp0, hmb, show s'.hm = s.hm from rfl, hdZ]
  have halRev : ∀ u, sacAlive κ C h₀ s' u → sacAlive κ C h₀ s u :=
      fun u ha t' ht' ho u₁ u₂ hwu => by
    have hne : (u, t') ≠ (w, t) := fun h => by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [ho] at hnco
    simpa only [show s'.hm = s.hm from rfl, hdC, hdZ, hcs u t' hne] using
      ha t' ht' (by simp [hp0, Function.update_of_ne hne, ho]) u₁ u₂ (by simpa [hp0])
  have hrem : ∀ u, u ≠ w → sacRem κ h₀ s' u = sacRem κ h₀ s u := fun u hu =>
    congrArg Finset.card (Finset.filter_congr fun t' _ => by
      simp [hp0, Function.update_of_ne fun h => hu (Prod.mk.inj h).1])
  refine ⟨hcs, heq, halRev, hrem, fun u hu => ?_, ?_, fun hact => ?_,
    fun w₁ w₂ hwc hdz hbad ha' => ?_⟩
  · have hal : sacAlive κ C h₀ s' u ↔ sacAlive κ C h₀ s u :=
      ⟨halRev u, fun ha t' ht' ho u₁ u₂ hwu => by
        have hne : (u, t') ≠ (w, t) := fun h => hu (Prod.mk.inj h).1
        simp only [hp0, Function.update_of_ne hne] at ho hwu
        simpa only [show s'.hm = s.hm from rfl, hdC, hdZ, hcs u t' hne] using
          ha t' ht' ho u₁ u₂ hwu⟩
    dsimp only [sacSlotBudget]
    by_cases ha : sacAlive κ C h₀ s u
    · rw [ite_eq_right (not_not.mpr (hal.mpr ha)), ite_eq_right (not_not.mpr ha), hrem u hu]
      by_cases he : sacEquiv κ C h₀ s u
      · rw [ite_eq_left ((heq u).mpr he), ite_eq_left he]
      · rw [ite_eq_right (mt (heq u).mp he), ite_eq_right he]
    · rw [ite_eq_left (mt hal.mp ha), ite_eq_left ha]
  · have hfilt : ((Finset.range (κ + 1)).filter fun r => !(s'.st.party h₀).sacCoinOpened (w, r)) =
        ((Finset.range (κ + 1)).filter fun r => !(s.st.party h₀).sacCoinOpened (w, r)).erase t := by
      ext r
      by_cases hr : r = t <;> simp [Finset.mem_erase, hp0, hr]
    rw [sacRem, sacRem, hfilt]
    exact Finset.card_erase_add_one (by simp [ht, hnco])
  · change sacSlotBudget κ C h₀ s' w ≤ sacSlotBudget κ C h₀ s w
    dsimp only [sacSlotBudget]
    by_cases ha' : sacAlive κ C h₀ s' w
    · rw [ite_eq_right (not_not.mpr ha'), ite_eq_right (not_not.mpr (halRev w ha')),
        ite_eq_right fun heq' => hact ⟨(heq w).mp heq', halRev w ha'⟩,
        ite_eq_right fun heq0 => hact ⟨heq0, halRev w ha'⟩]
    · rw [ite_eq_left ha']
      exact bot_le
  · have h' := ha' t ht (by simp [sacOpenCoinPivotBody, updParty_self]) w₁ w₂
      (by simp [sacOpenCoinPivotBody, updParty_self, hwc])
    have hcsW : sacCoinSum κ h₀ s' w t =
        (eBit ^^ xorPeers h₀ fun k => mhBit s.mh k (mpGMWMultiSlot n κ w (.sacCoin t))) := by
      simp only [sacCoinSum, hp0, Function.update_self]
      exact congrArg _ (xorPeers_congr fun k _ => mhBit_eq_of_bits hmb k _)
    rw [show s'.hm = s.hm from rfl, hdC, hdZ, hdz, hcsW, hbad, Bool.and_true] at h'
    exact (show ∀ a b : Bool, (a ^^ (!(a ^^ b) ^^ b)) = false → False by decide) _ _ h'

private theorem sacOpenCoin_pivot_inv {c : ℕ} (hI : Inv κ c C hH s sF)
    {w t : ℕ} (ht : t < κ + 1)
    (hcc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true)
    (hnco : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = false)
    (hok : sacOpenCoinOk κ w t (pivot C hH) s.mh = true)
    (eBit : Bool)
    (hnbW : sacEquiv κ C (pivot C hH) (sacOpenCoinPivotBody κ (pivot C hH) w t eBit s) w →
      sacAlive κ C (pivot C hH) (sacOpenCoinPivotBody κ (pivot C hH) w t eBit s) w →
      0 < sacRem κ (pivot C hH) (sacOpenCoinPivotBody κ (pivot C hH) w t eBit s) w) :
    Inv κ c C hH (sacOpenCoinPivotBody κ (pivot C hH) w t eBit s) sF := by
  let s' := sacOpenCoinPivotBody κ (pivot C hH) w t eBit s
  let p' := { s.st.party (pivot C hH) with
    sacCoinOpened := Function.update (s.st.party (pivot C hH)).sacCoinOpened (w, t) true
    sacCoinBit := Function.update (s.st.party (pivot C hH)).sacCoinBit (w, t) eBit }
  have hp0 : s'.st.party (pivot C hH) = p' := updParty_self _ _ _
  have hmb : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits := mhSetOpened_bits _ _ _ _
  have hsub : SubMono s s' := subMono_of_same_bits hmb rfl
  obtain ⟨hdZ, hdC⟩ := sacDelta_eq_of_bits (κ := κ) (C := C) hmb s.hm
  have hf := sacOpenCoin_pivot_facts (C := C) (pivot C hH) ht hnco eBit
  have hcs : ∀ u t', (s.st.party (pivot C hH)).sacCoinOpened (u, t') = true →
      sacCoinSum κ (pivot C hH) s' u t' = sacCoinSum κ (pivot C hH) s u t' := fun u t' ho =>
    hf.coinSum u t' fun h => by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [ho] at hnco
  obtain ⟨h1, h2, h3, h4⟩ := sacOpen_sync_same hI (s' := s') (p' := p') rfl hmb
    (fun k hk => congrArg MultiHComBank.opened (mhSetOpened_bank_of_ne _ hk _ _)) rfl {}
  have hp := hI.pwf0
  have hpwf' : PartyWF κ c (pivot C hH) p' :=
    sacFlag_pwf hp (p' := p') {} (sacFlag_upd_wf rfl hcc hp.sacCoinOpenWF)
      (sacFlag_prev_mono rfl hp.sacDOpenWF) hp.sacVOpenWF hp.sacVerWF (fun _ _ h => h)
  have hss' : SyncSacWF κ c C (pivot C hH) s' :=
    { syncChalCom := h1, syncVerInv := h2, readySync := h3, sacCoinComInv := h4
      sacCoinOpenInv := fun u t' ho k hk => by
        rw [hmb k]
        rw [hp0] at ho
        by_cases he : (u, t') = (w, t)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact hI.mh_isSome_of_queryCommit
            (of_decide_eq_true ((allPeers_eq_true_iff _ _).mp hok k hk.symm))
        · simp only [p', Function.update_of_ne he] at ho
          exact hI.ss.sacCoinOpenInv u t' ho k hk
      sacDOpenInv := fun u t' hd => by
        rw [hp0] at hd ⊢
        rw [hcs u t' (hp.sacDOpenWF u t' hd)]
        exact hI.ss.sacDOpenInv u t' hd
      sacVOpenInv := fun u t' u₁ u₂ hv hwu => by
        rw [hp0] at hv hwu ⊢
        simpa only [p', hmb, show s'.hm = s.hm from rfl, show s'.pivotSacD = s.pivotSacD from rfl,
          show s'.pivotSacV = s.pivotSacV from rfl, pivotSacVVal, hdC, hdZ] using
          hI.ss.sacVOpenInv u t' u₁ u₂ hv hwu
      sacVerInv := fun u t' u₁ u₂ hv hwu => by
        rw [hp0] at hv hwu
        rw [show s'.hm = s.hm from rfl, hdC, hdZ,
          hcs u t' (hp.sacDOpenWF u t' (hp.sacVOpenWF u t' (hp.sacVerWF u t' hv)))]
        exact hI.ss.sacVerInv u t' u₁ u₂ hv hwu
      noBadSync := (syncBudget_le_of_mono hI hsub (fun _ _ _ => rfl)).1
      noBadSac := fun u hu heq' ha' => by
        by_cases huw : u = w
        · subst huw
          exact hnbW heq' ha'
        · rw [hf.remOther u huw]
          exact hI.ss.noBadSac u hu ((hf.equiv u).mp heq') (hf.aliveRev u ha') }
  exact sacFlag_inv_core hI rfl hmb
    (hI.mh.setOpened (pivot C hH) _ eBit fun h => absurd rfl h) rfl rfl hpwf' hss' {}
    (fun h => absurd rfl h)

private theorem step_sacOpenCoin_pivot (hI : Inv κ (cap κ) C hH s sF)
    {w t : ℕ} (hw : w < cap κ) (ht : t < κ + 1)
    (hcc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true)
    (hnco : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = false)
    (hok : sacOpenCoinOk κ w t (pivot C hH) s.mh = true)
    (hg : (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party (pivot C hH)).aborted &&
      (s.st.party (pivot C hH)).sacCoinCommitted (w, t) &&
      !(s.st.party (pivot C hH)).sacCoinOpened (w, t) &&
      sacOpenCoinOk κ w t (pivot C hH) s.mh) = true)
    (hgR : ∀ ω, (decide (w < cap κ) && decide (t < κ + 1) &&
      !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω (pivot C hH)).aborted &&
      (mkRealParty κ (cap κ) C (pivot C hH) s sF ω (pivot C hH)).sacCoinCommitted (w, t) &&
      !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω (pivot C hH)).sacCoinOpened (w, t) &&
      sacOpenCoinOk κ w t (pivot C hH) (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)) = true) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenCoin (pivot C hH) w t)))) s sF := by
  let s' : Bool → AuthGMWSimState n := fun b => sacOpenCoinPivotBody κ (pivot C hH) w t b s
  let key : CoinKey n κ (cap κ) := .sacCoin ⟨w, hw⟩ ⟨t, ht⟩
  have hF := fun b => sacOpenCoin_pivot_facts (C := C) (pivot C hH) ht hnco b
  have hInv := sacOpenCoin_pivot_inv hI ht hcc hnco hok
  have hreal : ∀ ω b, realSacStep κ (cap κ) (.sacOpenCoin (pivot C hH) w t)
      (mkRealSnap κ (cap κ) C (pivot C hH) s sF (Function.update ω key b)) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) (s' b) sF ω) := fun ω b => by
    dsimp only [realSacStep, mkRealSnap]
    rw [ite_eq_left (hgR _)]
    exact congrArg PMF.pure (sacOpenCoin_pivot_real hI hw ht hcc hnco ω b)
  have hideal : simSac κ (cap κ) C (.sacOpenCoin (pivot C hH) w t) s =
      (ProbOracleComp.sample unifBool >>= fun b => pure (s' b)) := by
    simp only [simSac, ite_eq_left hg, ite_eq_left (isPivot_pivot hH), s', sacOpenCoinPivotBody]
  have hsyncLe := fun b => (syncBudget_le_of_mono hI
    (subMono_of_same_bits (s' := s' b) (mhSetOpened_bits _ _ _ _) rfl) (fun _ _ _ => rfl)).2
  by_cases hact : sacEquiv κ C (pivot C hH) s w ∧ sacAlive κ C (pivot C hH) s w
  · obtain ⟨heq0, hal⟩ := hact
    have ⟨_, w₁, w₂, hwc, hdz⟩ := heq0
    have hCne : C ≠ ∅ := fun hC => by simp [hC, sacDeltaZ, corruptMulDelta_empty] at hdz
    let bad : Bool := !(sacDeltaC κ C s.mh s.hm w w₂ t ^^
      xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w (.sacCoin t)))
    have hnaBad := (hF bad).notAliveBad w₁ w₂ hwc hdz rfl
    have htotLe := fun b =>
      sacBudget_upd_le (sF := sF) hCne (pivot C hH) hw (hF b).budgetOther (hsyncLe b)
    let m := sacRem κ (pivot C hH) (s' (!bad)) w
    intro β k₁ k₂ hcont
    rw [← PMF.bind_bind, kernel_reveal_xor_eq (rep := fun _ => Sum.inr (Sum.inl .ack)) (s' := s')
        key (fun _ => false) (fun ω b => by
          dsimp only [RealM, mkReal]
          rw [closeEval_real_net, realNetStep, ite_eq_right (pivot_notMem hH), hreal ω b,
            PMF.pure_map, PMF.pure_map, Bool.xor_false]), PMF.bind_bind]
    rw [show (Machine.closeEval (((IdealM cap κ C).handle _).run (s, sF))).bind k₂ =
          unifBool.eval.bind fun b => k₂ (.inr (.inl .ack), (s' b, sF)) by
        rw [closeEval_ideal_net, simNet, ite_eq_right (pivot_notMem hH), hideal,
          simRun_map_sample_pure, PMF.map_comp]
        exact PMF.bind_map unifBool.eval _ k₂,
      totalBudget, sacBudget_split hCne _ _ hw, add_left_comm,
      show sacSlotBudget κ C (pivot C hH) s w = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) by simp only
        [sacSlotBudget, hal, not_true_eq_false, ↓reduceIte, heq0, s', ← (hF (!bad)).remSucc, m]]
    simp only [PMF.bind_map, Function.comp_def]
    refine closeTo_unifBool_halve _ _ bad m _ ?_ ?_
    · exact (hcont (.inr (.inl .ack)) (s' bad, sF) (hInv bad fun _ h => absurd h hnaBad)).mono
        ((htotLe bad).trans (by simp [sacSlotBudget, hnaBad]))
    · intro hmPos
      refine (hcont (.inr (.inl .ack)) (s' (!bad), sF) (hInv (!bad) fun _ _ => hmPos)).mono
        ((htotLe (!bad)).trans (add_le_add ?_ le_rfl))
      simp only [sacSlotBudget, ((hF (!bad)).equiv w).mpr heq0, ↓reduceIte]
      split_ifs <;> simp [m, s']
  · refine step_sac_reveal_xor key (fun _ => false) (fun _ => rfl) rfl
      (fun ω b => by simpa only [Bool.xor_false] using hreal ω b) hideal
      (fun b => hInv b fun heq' ha' =>
        absurd ⟨((hF b).equiv w).mp heq', (hF b).aliveRev w ha'⟩ hact)
      (fun b => by
        by_cases hC : C = ∅
        · simpa [totalBudget, sacBudget, hC] using hsyncLe b
        · refine (sacBudget_upd_le hC (pivot C hH) hw (hF b).budgetOther (hsyncLe b)).trans ?_
          rw [totalBudget, sacBudget_split hC _ _ hw, add_left_comm]
          exact add_le_add le_rfl (add_le_add ((hF b).slotBudgetLe hact) le_rfl))

/-- Discharge `StepOK` for `.outer (.sacOpenCoin i w t)`. -/
theorem step_sacOpenCoin (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenCoin i w t)))) s sF := by
  let p := s.st.party i
  have hgEq : i ∉ C → ∀ ω,
      (decide (w < cap κ) && decide (t < κ + 1) &&
        !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).aborted &&
        (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).sacCoinCommitted (w, t) &&
        !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).sacCoinOpened (w, t) &&
        sacOpenCoinOk κ w t i (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)) =
      (decide (w < cap κ) && decide (t < κ + 1) && !p.aborted && p.sacCoinCommitted (w, t) &&
        !p.sacCoinOpened (w, t) && sacOpenCoinOk κ w t i s.mh) := fun hi ω => by
    rw [sacGuard_eq hi AuthGMWPartyState.sacCoinCommitted AuthGMWPartyState.sacCoinOpened
      (fun ω => (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).sacCoinCommitted)
      (fun ω => (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).sacCoinOpened) ω,
      sacOpenCoinOk_mkRealMH]
  refine step_sac_guard hI (fun _ => rfl) rfl _
    (fun hi hg ω => by
      dsimp only [realSacStep, mkRealSnap]
      rw [ite_eq_right (by rwa [hgEq hi ω])])
    (fun _ hg => by
      dsimp only [simSac]
      rw [ite_eq_right hg])
    fun hi hg => ?_
  have ⟨⟨⟨⟨⟨hw, ht⟩, _⟩, hcc⟩, hnco⟩, hok⟩ :
      ((((w < cap κ ∧ t < κ + 1) ∧ p.aborted = false) ∧ p.sacCoinCommitted (w, t) = true) ∧
        p.sacCoinOpened (w, t) = false) ∧ sacOpenCoinOk κ w t i s.mh = true := by
    simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
  by_cases hi0 : i = pivot C hH
  · subst hi0
    exact step_sacOpenCoin_pivot hI hw ht hcc hnco hok hg fun ω => (hgEq hi ω).trans hg
  · let p' := { p with sacCoinOpened := Function.update p.sacCoinOpened (w, t) true }
    have hbit := mh_np_bit hI hi hi0 (sl := .sacCoin t) ht hcc
    have hp := hI.pwf i hi
    refine sacOpen_np_det hI hi hi0 (ids := mpGMWSacCoinIds n κ w t) (v := p.sacCoinBit (w, t))
      (sacFlag_pwf hp (p' := p') {} (sacFlag_upd_wf rfl hcc hp.sacCoinOpenWF)
        (sacFlag_prev_mono rfl hp.sacDOpenWF) hp.sacVOpenWF hp.sacVerWF (fun _ _ h => h))
      (by simp [MultiHComBank.allCommitted, mpGMWSacCoinIds, hbit])
      (by simp [mpGMWSacCoinIds, xorBits, hbit, honMHVal, p]) {} rfl
      (fun _ => rfl) rfl rfl
      (fun ω => by
        dsimp only [realSacStep, mkRealSnap]
        rw [ite_eq_left ((hgEq hi ω).trans hg)]
        simp [mkRealParty, hi, hi0, p', p])
      (by
        dsimp only [simSac]
        rw [ite_eq_left hg, ite_eq_right (by simp [isPivot_of_ne hH hi0])])

/-! ### `sacOpenD` -/

private def sacOpenDPivotBody (κ : ℕ) (h₀ : Fin n) (w w₁ t : ℕ) (e d0 : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party h₀
  { s with
    st := s.st.updParty h₀ { p with
      sacDOpened := Function.update p.sacDOpened (w, t) true
      sacCoinVal := Function.update p.sacCoinVal (w, t) e }
    mh := mhSetOpened s.mh h₀ (mpGMWSacDIds n κ w w₁ t e) d0
    pivotSacD := Function.update s.pivotSacD (w, t) d0 }

private theorem sacOpenD_pivot_real {c : ℕ} (hI : Inv κ c C hH s sF)
    {w w₁ w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hco : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true)
    (hndo : (s.st.party (pivot C hH)).sacDOpened (w, t) = false)
    (hwc : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂)))
    (e : Bool) (ω : Coins n κ c) (b : Bool) :
    let h₀ := pivot C hH
    let shift := e && realReadyShare0 κ h₀ s sF w₁
    let ωb := Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) b
    let r := mkRealSnap κ c C h₀ s sF ωb
    (⟨r.st.updParty h₀ { r.st.party h₀ with
        sacDOpened := Function.update (r.st.party h₀).sacDOpened (w, t) true
        sacCoinVal := Function.update (r.st.party h₀).sacCoinVal (w, t) e },
      (r.mh.stepInput h₀ (.openLin (mpGMWSacDIds n κ w w₁ t e))).2, r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C h₀ (sacOpenDPivotBody κ h₀ w w₁ t e (b ^^ shift) s) sF ω := by
  let shift := e && realReadyShare0 κ (pivot C hH) s sF w₁
  let key : CoinKey n κ c := .sacMask ⟨w, hw⟩ ⟨t, ht⟩
  let ωb := Function.update ω key b
  let p' := { s.st.party (pivot C hH) with
    sacDOpened := Function.update (s.st.party (pivot C hH)).sacDOpened (w, t) true
    sacCoinVal := Function.update (s.st.party (pivot C hH)).sacCoinVal (w, t) e }
  let s' := sacOpenDPivotBody κ (pivot C hH) w w₁ t e (b ^^ shift) s
  have hss := hI.pwf0.sacProdWF w t (hI.pwf0.sacCoinComWF w t (hI.pwf0.sacCoinOpenWF w t hco)).2
  have hr1 := hI.pwf0.startedDeps w _ (hI.pwf0.sacStartedWF w t hss).1 hwc w₁
    (by simp [AuthGMWWireOp.deps])
  have hp0 : s'.st.party (pivot C hH) = p' := updParty_self _ _ _
  have hsub : SubMono s s' := subMono_of_same_bits (mhSetOpened_bits _ _ _ _) rfl
  have hS := sacReveal_pivotStable hI hsub (p' := p') (ω := ωb) (ω' := ω) rfl rfl {}
    (fun _ _ => by simp [ωb, key]) (fun _ _ _ _ => by simp [ωb, key])
    (fun u t' hss' => by
      by_cases he : (u, t') = (w, t)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        simp only [realSacMask0, hp0, p', Function.update_self, ↓reduceIte, hwc, hndo,
          Bool.false_eq_true, realReadyShare0_eq_of_mono hI hsub (fun _ _ h => h) hr1,
          hss, hw, ht, and_self, ↓reduceDIte, ωb, key]
        dsimp only [s', sacOpenDPivotBody, shift]
        rw [Function.update_self, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · exact realSacMask0_eq_of_upd hI hsub hss' (by simp [hp0, p', he]) (by simp [hp0, p'])
          (by simp [hp0, p', he]) (by simp [hp0, p']) (by simp [s', sacOpenDPivotBody, he])
          fun _ _ => (Function.update_of_ne (fun hk => by
            simp only [key, CoinKey.sacMask.injEq, Fin.mk.injEq] at hk
            exact he (Prod.ext hk.1 hk.2)) _ _).symm)
    (fun u t' _ => by
      dsimp only [realSacCoin0]
      simp only [hp0, p']
      split_ifs <;> simp [ωb, key])
  obtain ⟨hall, hv⟩ := mhOpenLin_sacD (e := e)
    (mkRealMH_pivot_val hI ωb (sl := .sacMask t) ht hss (v := b)
      (by simp [realMHBit0, decodeMultiSlot_encode (sl := .sacMask t) ht, realSacMask0,
        hndo, hss, hw, ht, ωb, key]))
    (mkRealMH_pivot_share hI ωb hr1)
  exact sacOpen_snap_pivot hI hS (p' := p') rfl rfl rfl {}
    (sacFlag_upd_false hss fun _ _ => hI.pwf0.not_sacDOpen_of_not_ss)
    (fun _ _ h => hI.pwf0.not_sacCoinOpen_of_not_cc h) hall hv
    (by
      dsimp only [mkRealSnap, mkRealParty, p', ωb, key]
      simp only [pivot_notMem hH, ↓reduceIte])

private theorem sacOpenD_pivot_inv {c : ℕ} (hI : Inv κ c C hH s sF)
    {w w₁ t : ℕ} {peerE : Bool}
    (hco : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true)
    (hndo : (s.st.party (pivot C hH)).sacDOpened (w, t) = false)
    (hpe : collectPeerMHOpen s.mh (pivot C hH) (mpGMWSacCoinIds n κ w t) = some peerE)
    (d0 : Bool) :
    let h₀ := pivot C hH
    let e := (s.st.party h₀).sacCoinBit (w, t) ^^ peerE
    let s' := sacOpenDPivotBody κ h₀ w w₁ t e d0 s
    Inv κ c C hH s' sF ∧ totalBudget κ c C h₀ (s', sF) ≤ totalBudget κ c C h₀ (s, sF) := by
  let e := (s.st.party (pivot C hH)).sacCoinBit (w, t) ^^ peerE
  let s' := sacOpenDPivotBody κ (pivot C hH) w w₁ t e d0 s
  let p' := { s.st.party (pivot C hH) with
    sacDOpened := Function.update (s.st.party (pivot C hH)).sacDOpened (w, t) true
    sacCoinVal := Function.update (s.st.party (pivot C hH)).sacCoinVal (w, t) e }
  have hp := hI.pwf0
  refine sacPivot_same_inv hI (s' := s') (p' := p') rfl (mhSetOpened_bits _ _ _ _)
    (fun k hk => congrArg MultiHComBank.opened (mhSetOpened_bank_of_ne _ hk _ _))
    (hI.mh.setOpened (pivot C hH) _ d0 fun h => absurd rfl h) rfl rfl
    (sacFlag_pwf hp (p' := p') {} hp.sacCoinOpenWF (sacFlag_upd_wf rfl hco hp.sacDOpenWF)
      (sacFlag_prev_mono rfl hp.sacVOpenWF) hp.sacVerWF (fun _ _ h => h))
    {} rfl rfl
    (fun u t' hd => by
      by_cases he : (u, t') = (w, t)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        simp only [p', Function.update_self, e, sacCoinSum, hI.collectPeerMHOpen_pivot hpe]
        exact congrArg _ (xorPeers_congr fun k _ => by simp [mpGMWSacCoinIds, xorBits, mhBit])
      · simp only [p', Function.update_of_ne he] at hd ⊢
        exact hI.ss.sacDOpenInv u t' hd)
    (fun u t' u₁ u₂ hv hwu => by
      have hne : (u, t') ≠ (w, t) := fun h => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [hp.sacVOpenWF u t' hv] at hndo
      simp only [p', s', sacOpenDPivotBody, Function.update_of_ne hne]
      exact hI.ss.sacVOpenInv u t' u₁ u₂ hv hwu)
    hI.ss.sacVerInv

/-- Discharge `StepOK` for `.outer (.sacOpenD i w t)`. -/
theorem step_sacOpenD (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenD i w t)))) s sF := by
  refine step_sac_flag_guard hI (i := i) (w := w) (t := t)
    (fun f => f.sacCoinOpened) (fun f => f.sacDOpened) (fun _ => rfl) rfl (fun _ => rfl) rfl
    fun hi hw ht hco hndo _ hrealEq hidealEq => ?_
  let p := s.st.party i
  have hp := hI.pwf i hi
  have hss := hp.sacProdWF w t (hp.sacCoinComWF w t (hp.sacCoinOpenWF w t hco)).2
  obtain ⟨hst, _, w₁, w₂, hwc⟩ := hp.sacStartedWF w t hss
  cases hpe : collectPeerMHOpen s.mh i (mpGMWSacCoinIds n κ w t) with
  | none =>
    exact step_sac_noop hI hi (fun _ => rfl) rfl
      (fun ω => by
        rw [hrealEq ω]
        simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc,
          collectPeerMHOpen_mkRealMH, hpe])
      (by simp only [hidealEq, hwc, hpe])
  | some peerE =>
    let e := p.sacCoinBit (w, t) ^^ peerE
    by_cases hi0 : i = pivot C hH
    · subst hi0
      refine step_sac_reveal_xor
        (s' := fun d0 => sacOpenDPivotBody κ (pivot C hH) w w₁ t e d0 s)
        (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) (fun _ => e && realReadyShare0 κ (pivot C hH) s sF w₁)
        (fun _ => rfl) rfl
        (fun ω b => by
          rw [hrealEq _]
          simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi _ hst, hwc,
            collectPeerMHOpen_mkRealMH, hpe,
            show ((mkRealParty κ (cap κ) C (pivot C hH) s sF (Function.update ω
              (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) b) (pivot C hH)).sacCoinBit (w, t) ^^ peerE) = e by
              simp [mkRealParty, hi, realSacCoin0, hco, e, p]]
          exact congrArg PMF.pure (sacOpenD_pivot_real hI hw ht hco hndo hwc e ω b))
        (by
          simp only [hidealEq, hwc, hpe, isPivot_pivot hH, ↓reduceIte]
          rfl)
        (fun d0 => (sacOpenD_pivot_inv hI hco hndo hpe d0).1)
        (fun d0 => (sacOpenD_pivot_inv hI hco hndo hpe d0).2)
    · let p' := { p with
        sacDOpened := Function.update p.sacDOpened (w, t) true
        sacCoinVal := Function.update p.sacCoinVal (w, t) e }
      have hr1 := hp.startedDeps w _ hst hwc w₁ (by simp [AuthGMWWireOp.deps])
      obtain ⟨hall, hv⟩ := mhOpenLin_sacD (e := e)
        (mh_np_bit hI hi hi0 (sl := .sacMask t) ht hss)
        (hI.np_mhShare hi hi0 (hp.readyShareCom w₁ hr1))
      refine sacOpen_np_det hI hi hi0
        (sacFlag_pwf hp (p' := p') {} hp.sacCoinOpenWF (sacFlag_upd_wf rfl hco hp.sacDOpenWF)
          (sacFlag_prev_mono rfl hp.sacVOpenWF) hp.sacVerWF (fun _ _ h => h))
        hall hv {} rfl (fun _ => rfl) rfl rfl
        (fun ω => by
          dsimp only
          rw [hrealEq ω]
          simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc,
            collectPeerMHOpen_mkRealMH, hpe]
          simp [mkRealParty, hi, hi0, p', p, e])
        (by
          simp only [hidealEq, hwc, hpe, isPivot_of_ne hH hi0, Bool.false_eq_true, ↓reduceIte]
          rfl)

/-! ### `sacOpenV` -/

private theorem step_sacOpenV_pivot (hI : Inv κ (cap κ) C hH s sF)
    {w w₁ w₂ t : ℕ} {peerD : Bool} (ht : t < κ + 1)
    (hdo : (s.st.party (pivot C hH)).sacDOpened (w, t) = true)
    (hnvo : (s.st.party (pivot C hH)).sacVOpened (w, t) = false)
    (hsc : (s.st.party (pivot C hH)).shareCommitted w = true)
    (hsp : (s.st.party (pivot C hH)).sacProdCommitted (w, t) = true)
    (hst : (s.st.party (pivot C hH)).started w = true)
    (hg : (decide (w < cap κ) && decide (t < κ + 1) && !(s.st.party (pivot C hH)).aborted &&
      (s.st.party (pivot C hH)).sacDOpened (w, t) &&
      !(s.st.party (pivot C hH)).sacVOpened (w, t)) = true)
    (hwc : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂)))
    (hpd : collectPeerMHOpen s.mh (pivot C hH)
      (mpGMWSacDIds n κ w w₁ t ((s.st.party (pivot C hH)).sacCoinVal (w, t))) = some peerD) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenV (pivot C hH) w t)))) s sF := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  let p := s.st.party (pivot C hH)
  have hp := hI.pwf0
  have hnr : p.ready w = false := hp.not_ready_of_not_sacVer ht hwc
    (Bool.eq_false_iff.mpr fun hv => by simp [hp.sacVerWF w t hv] at hnvo)
  let e := p.sacCoinVal (w, t)
  let d := s.pivotSacD (w, t) ^^ peerD
  let v0 := pivotSacVVal κ C (pivot C hH) s.mh s.hm w w₁ w₂ t e d
  let p' := { p with
    sacVOpened := Function.update p.sacVOpened (w, t) true
    sacDVal := Function.update p.sacDVal (w, t) d }
  let s' := { s with
    st := s.st.updParty (pivot C hH) p'
    mh := mhSetOpened s.mh (pivot C hH) (mpGMWSacVIds n κ w w₂ t e d) v0
    pivotSacV := Function.update s.pivotSacV (w, t) v0 }
  obtain ⟨hInv', hbud⟩ := sacPivot_same_inv hI (s' := s') (p' := p') rfl (mhSetOpened_bits _ _ _ _)
    (fun k hk => congrArg MultiHComBank.opened (mhSetOpened_bank_of_ne _ hk _ _))
    (hI.mh.setOpened (pivot C hH) _ v0 fun h => absurd rfl h) rfl rfl
    (sacFlag_pwf hp (p' := p') {} hp.sacCoinOpenWF hp.sacDOpenWF
      (sacFlag_upd_wf rfl hdo hp.sacVOpenWF) (sacFlag_prev_mono rfl hp.sacVerWF) (fun _ _ h => h))
    {} rfl rfl hI.ss.sacDOpenInv
    (fun u t' u₁ u₂ hv hwu => by
      by_cases he : (u, t') = (w, t)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        cases hwu.symm.trans hwc
        simp [p', p, s', d, v0, e, hI.collectPeerMHOpen_pivot hpd]
      · simp only [p', s', Function.update_of_ne he] at hv ⊢
        exact hI.ss.sacVOpenInv u t' u₁ u₂ hv hwu)
    hI.ss.sacVerInv
  refine step_sac_det hh0 (fun _ => rfl) rfl (fun ω => ?_) (by
    simp only [simSac, ite_eq_left hg, hwc, hpd, isPivot_pivot hH, ↓reduceIte]
    rfl) hInv' hbud
  have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hh0
  dsimp only [realSacStep, mkRealSnap]
  rw [ite_eq_left (by rwa [hf.aborted, hf.sacDOpened, hf.sacVOpened])]
  simp only [hI.ideal.mkRealParty_wireCmd_of_started hh0 ω hst, hwc, hf.sacCoinVal,
    collectPeerMHOpen_mkRealMH, hpd]
  rw [show ((mkRealParty κ (cap κ) C (pivot C hH) s sF ω (pivot C hH)).sacMask (w, t) ^^
      ((s.st.party (pivot C hH)).sacCoinVal (w, t) &&
        (mkRealParty κ (cap κ) C (pivot C hH) s sF ω (pivot C hH)).share w₁) ^^ peerD) = d by
      simp only [mkRealParty, hh0, ↓reduceIte, realSacMask0, hdo, hwc, realShare0,
        hp.startedDeps w _ hst hwc w₁ (by simp [AuthGMWWireOp.deps]), d, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]]
  obtain ⟨hall, hv⟩ := mhOpenLin_sacV (e := e) (d := d)
    (mkRealMH_pivot_bit hI ω (sl := .sacProd t) ht hsp)
    (mkRealMH_pivot_bit hI ω (sl := .share) trivial hsc)
    (mkRealMH_pivot_share hI ω (hp.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])))
  exact congrArg PMF.pure (sacOpen_snap_pivot hI
    (sacFlag_pivotStable hI (subMono_of_same_bits (s' := s') (mhSetOpened_bits _ _ _ _) rfl)
      (i := pivot C hH) (p' := p') rfl rfl rfl {} rfl rfl rfl rfl ω)
    (p' := p') rfl rfl rfl {} (fun _ _ h => hp.not_sacDOpen_of_not_ss h)
    (fun _ _ h => hp.not_sacCoinOpen_of_not_cc h) hall
    (hv.trans (by
      simpa only [realMHBit0, decodeMultiSlot_encode (sl := .sacProd t) ht,
        decodeMultiSlot_encode (sl := .share) trivial, d, v0, e,
        hI.collectPeerMHOpen_pivot hpd] using hI.pivotSacVVal_eq_real ω hnr hdo hwc))
    (by simp [mkRealParty, hh0, p', p]))

/-- Discharge `StepOK` for `.outer (.sacOpenV i w t)`. -/
theorem step_sacOpenV (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenV i w t)))) s sF := by
  refine step_sac_flag_guard hI (i := i) (w := w) (t := t)
    (fun f => f.sacDOpened) (fun f => f.sacVOpened) (fun _ => rfl) rfl (fun _ => rfl) rfl
    fun hi _ ht hdo hnvo hg hrealEq hidealEq => ?_
  let p := s.st.party i
  have hp := hI.pwf i hi
  obtain ⟨hsc, hsp⟩ := hp.sacCoinComWF w t (hp.sacCoinOpenWF w t (hp.sacDOpenWF w t hdo))
  obtain ⟨hst, _, w₁, w₂, hwc⟩ := hp.sacStartedWF w t (hp.sacProdWF w t hsp)
  cases hpd : collectPeerMHOpen s.mh i
      (mpGMWSacDIds n κ w w₁ t ((s.st.party i).sacCoinVal (w, t))) with
  | none =>
    exact step_sac_noop hI hi (fun _ => rfl) rfl (fun ω => by
      have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
      rw [hrealEq ω]
      simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc, hf.sacCoinVal,
        collectPeerMHOpen_mkRealMH, hpd]) (by simp only [hidealEq, hwc, hpd])
  | some peerD =>
    by_cases hi0 : i = pivot C hH
    · subst hi0
      exact step_sacOpenV_pivot hI ht hdo hnvo hsc hsp hst hg hwc hpd
    · let e := p.sacCoinVal (w, t)
      let d := p.sacMask (w, t) ^^ (e && p.share w₁) ^^ peerD
      let p' := { p with
        sacVOpened := Function.update p.sacVOpened (w, t) true
        sacDVal := Function.update p.sacDVal (w, t) d }
      obtain ⟨hall, hv⟩ := mhOpenLin_sacV (e := e) (d := d)
        (mh_np_bit hI hi hi0 (sl := .sacProd t) ht hsp)
        (hI.np_mhShare hi hi0 hsc)
        (hI.np_mhShare hi hi0
          (hp.readyShareCom w₂ (hp.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps]))))
      refine sacOpen_np_det hI hi hi0
        (sacFlag_pwf hp (p' := p') {} hp.sacCoinOpenWF hp.sacDOpenWF
          (sacFlag_upd_wf rfl hdo hp.sacVOpenWF) (sacFlag_prev_mono rfl hp.sacVerWF)
          (fun _ _ h => h))
        hall hv {} rfl (fun _ => rfl) rfl rfl
        (fun ω => by
          have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
          dsimp only
          rw [hrealEq ω]
          simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc,
            hf.sacCoinVal, collectPeerMHOpen_mkRealMH, hpd]
          simp [mkRealParty, hi, hi0, p', p, d, e])
        (by
          simp only [hidealEq, hwc, hpd, isPivot_of_ne hH hi0, Bool.false_eq_true, ↓reduceIte]
          rfl)

/-! ### `sacVerify` -/

private theorem sacVerify_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} {peerV : Bool}
    (hvo : (s.st.party i).sacVOpened (w, t) = true)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hpv : collectPeerMHOpen s.mh i (mpGMWSacVIds n κ w w₂ t
      ((s.st.party i).sacCoinVal (w, t)) ((s.st.party i).sacDVal (w, t))) = some peerV)
    (hpass : i = pivot C hH → (!(s.pivotSacV (w, t) ^^ peerV)) = true) :
    let p' := { s.st.party i with
      sacVerified := Function.update (s.st.party i).sacVerified (w, t) true }
    let s' := { s with st := s.st.updParty i p' }
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let p' := { s.st.party i with
    sacVerified := Function.update (s.st.party i).sacVerified (w, t) true }
  let s' := { s with st := s.st.updParty i p' }
  have hp := hI.pwf i hi
  have hpwf' := sacFlag_pwf hp (p' := p') {} hp.sacCoinOpenWF hp.sacDOpenWF hp.sacVOpenWF
    (sacFlag_upd_wf rfl hvo hp.sacVerWF) (sacFlag_prev_mono rfl fun _ _ h => h)
  by_cases hi0 : i = pivot C hH
  · subst hi0
    refine sacPivot_same_inv hI (s' := s') (p' := p') rfl (fun _ => rfl) (fun _ _ => rfl)
      hI.mh rfl rfl hpwf' {} rfl rfl hI.ss.sacDOpenInv hI.ss.sacVOpenInv
      (fun u t' u₁ u₂ hv hwu => by
        by_cases he : (u, t') = (w, t)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          cases hwu.symm.trans hwc
          have hz := hpass rfl
          rw [(hI.ss.sacVOpenInv u t' w₁ w₂ hvo hwc).2, pivotSacVVal,
            ← hI.collectPeerMHOpen_pivot hpv,
            hI.ss.sacDOpenInv u t' (hp.sacVOpenWF u t' hvo)] at hz
          exact (show ∀ a b c : Bool, (!(a ^^ b ^^ c ^^ a)) = true → (b ^^ c) = false by decide)
            _ _ _ hz
        · simp only [p', Function.update_of_ne he] at hv
          exact hI.ss.sacVerInv u t' u₁ u₂ hv hwu)
  · exact sacFlag_np_inv_bud hI hi hi0 (s' := s') (p' := p') rfl (fun _ => rfl)
      (fun _ _ => rfl) hI.mh rfl rfl rfl rfl hpwf' {} rfl

private theorem sacVerify_snap {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w t : ℕ} (hp : PartyWF κ c i (s.st.party i)) (ω : Coins n κ c) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let pR := mkRealParty κ c C (pivot C hH) s sF ω i
    let p' := { s.st.party i with
      sacVerified := Function.update (s.st.party i).sacVerified (w, t) true }
    RealSnap.mk (r.st.updParty i
        { pR with sacVerified := Function.update pR.sacVerified (w, t) true }) r.mh r.hm =
      mkRealSnap κ c C (pivot C hH) { s with st := s.st.updParty i p' } sF ω := by
  let p := s.st.party i
  let p' := { p with sacVerified := Function.update p.sacVerified (w, t) true }
  let s' := { s with st := s.st.updParty i p' }
  have hS := sacFlag_pivotStable hI (SubMono.of_eq (s' := s') rfl rfl) (i := i)
    (p' := p') rfl rfl rfl {} rfl rfl rfl rfl ω
  refine RealSnap.ext ?_ (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm
  by_cases hi0 : i = pivot C hH
  · subst hi0
    exact (sacPivot_st_eq hI hS (p' := p') rfl {}
      (fun _ _ h => hp.not_sacDOpen_of_not_ss h)
      (fun _ _ h => hp.not_sacCoinOpen_of_not_cc h)
      (by simp [mkRealParty, hi, p', p])).symm
  · exact (hS.mkRealSt_updParty_other hI hi hi0 rfl
      (by simp [mkRealParty, hi, hi0, p', p])).symm

/-- Discharge `StepOK` for `.outer (.sacVerify i w t)`. -/
theorem step_sacVerify (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacVerify i w t)))) s sF := by
  refine step_sac_flag_guard hI (i := i) (w := w) (t := t)
    (fun f => f.sacVOpened) (fun f => f.sacVerified) (fun _ => rfl) rfl (fun _ => rfl) rfl
    fun hi _ ht hvo hnvr _ hrealEq hidealEq => ?_
  let p := s.st.party i
  have hp := hI.pwf i hi
  have hdo := hp.sacVOpenWF w t hvo
  have hss := hp.sacProdWF w t
    (hp.sacCoinComWF w t (hp.sacCoinOpenWF w t (hp.sacDOpenWF w t hdo))).2
  obtain ⟨hst, _, w₁, w₂, hwc⟩ := hp.sacStartedWF w t hss
  cases hpv : collectPeerMHOpen s.mh i (mpGMWSacVIds n κ w w₂ t
      ((s.st.party i).sacCoinVal (w, t)) ((s.st.party i).sacDVal (w, t))) with
  | none =>
    exact step_sac_noop hI hi (fun _ => rfl) rfl (fun ω => by
      have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
      rw [hrealEq ω]
      simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc, hf.sacCoinVal,
        hf.sacDVal, collectPeerMHOpen_mkRealMH, hpv]) (by simp only [hidealEq, hwc, hpv])
  | some peerV =>
    let s' := { s with st := s.st.updParty i { p with
      sacVerified := Function.update p.sacVerified (w, t) true } }
    let vSelf := if isPivot C i then s.pivotSacV (w, t)
      else p.sacProd (w, t) ^^ (p.sacCoinVal (w, t) && p.share w) ^^
        (p.sacDVal (w, t) && p.share w₂)
    have hvEq : ∀ ω, let pR := mkRealParty κ (cap κ) C (pivot C hH) s sF ω i
        (pR.sacProd (w, t) ^^ ((s.st.party i).sacCoinVal (w, t) && pR.share w) ^^
          ((s.st.party i).sacDVal (w, t) && pR.share w₂)) = vSelf := fun ω => by
      by_cases hi0 : i = pivot C hH
      · subst hi0
        have hr2 := hp.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
        obtain ⟨hdEq, hv0⟩ := hI.ss.sacVOpenInv w t w₁ w₂ hvo hwc
        simpa only [vSelf, isPivot_pivot hH, ↓reduceIte, mkRealParty, hi, hv0, hdEq, p,
          show realShare0 κ (cap κ) C (pivot C hH) s sF ω w₂ = realReadyShare0 κ
            (pivot C hH) s sF w₂ by simp [realShare0, hr2]] using
          hI.pivotSacVVal_eq_real ω (hp.not_ready_of_not_sacVer ht hwc hnvr) hdo hwc
      · simp [vSelf, isPivot_of_ne hH hi0, mkRealParty, hi, hi0, p]
    have hreal : ∀ ω, realSacStep κ (cap κ) (.sacVerify i w t)
        (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) = PMF.pure (mkRealSnap κ (cap κ) C
          (pivot C hH) (if !(vSelf ^^ peerV) then s' else s) sF ω) := fun ω => by
      have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
      rw [hrealEq ω]
      simp only [mkRealSnap, hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc, hf.sacCoinVal,
        hf.sacDVal, collectPeerMHOpen_mkRealMH, hpv, hvEq ω]
      split_ifs
      · simpa only [mkRealSnap, hf.sacCoinVal, hf.sacDVal] using
          congrArg PMF.pure (sacVerify_snap hI hi hp (w := w) (t := t) ω)
      · rfl
    have hsim : simSac κ (cap κ) C (.sacVerify i w t) s =
        if !(vSelf ^^ peerV) then pure s' else pure s := by
      simp only [hidealEq, hwc, hpv]
      rfl
    by_cases hok : (!(vSelf ^^ peerV)) = true
    · obtain ⟨hInv', hbud⟩ := sacVerify_inv hI hi hvo hwc hpv fun h0 => by
        subst h0
        simpa [vSelf, isPivot_pivot hH] using hok
      exact step_sac_det hi (fun _ => rfl) rfl (fun ω => by rw [hreal ω, ite_eq_left hok])
        (by rw [hsim, ite_eq_left hok]) hInv' hbud
    · exact step_sac_noop hI hi (fun _ => rfl) rfl (fun ω => by rw [hreal ω, ite_eq_right hok])
        (by rw [hsim, ite_eq_right hok])

end SacOpen

private example (cap : ℕ → ℕ) (κ w t : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenCoin 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenD 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacOpenV 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacVerify 0 w t)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.sacOpenCoin 0 w t))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_sacOpenCoin h2 0 w t, step_sacOpenD h2 0 w t, step_sacOpenV h2 0 w t,
    step_sacVerify h2 0 w t, step_sacOpenCoin h1 0 w t⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
