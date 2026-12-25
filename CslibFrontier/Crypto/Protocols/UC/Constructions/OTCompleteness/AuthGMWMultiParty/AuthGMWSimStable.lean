/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv

/-!
# Write-Once Monotonicity, Budget Preservation, and `mkReal` Stability for `authGMWProtocol`

Provides shared monotonicity and congruence lemmas reused across the `authGMWProtocol`
statistical UC simulation step-discharge modules (an intermediate infrastructure layer, without
asserting per-step couplings or UC realization):

* `SubMono`: write-once extension of `s.mh` and `s.hm` (bits, `req`, `shares`, `delivered`),
  immutability of `sacDeltaZ`, `sacDeltaC`, `sacCoinSum`, and `pivotSacVVal` on locked rounds,
  and `syncSac_and_budget_of_mono`.
* `MHSound` / `HMSound` preservation lemmas for `mhCommit`, `mhSetOpened`,
  `mhCommitCrossAll`, `hmStep`, `hmSetOpened`, `hmSimProveAnd`, `updPair`, and `applyPairPeers`.
* `PivotStable`: single-pass stability of all ten reconstructed pivot values (`realReadyShare0`
  through `realSyncMask0`) and resulting `mkRealMH`, `mkRealHMEdge`, and `mkRealParty` update laws.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.HMEdgeSound`: per-edge `HComMulState` soundness predicate.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.SubMono`: write-once subroutine extension relation.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.PivotStable`: hypothesis bundle for pivot-value stability.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.syncSac_and_budget_of_mono`: preserves `SyncSacWF`
  (including `noBadSync` and `noBadSac`) and non-increasing `totalBudget` on non-halving
  transitions.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.PivotStable.mkRealMH_eq_of_eq`,
  `PivotStable.mkRealHMEdge_eq_of_eq`, `PivotStable.mkRealParty_pivot_eq`: congruence of the
  reconstructed real state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

/-! ### `MHSound` and `HMSound` preservation lemmas -/

/-- `MHSound` is preserved by any `mhCommit`. -/
theorem MHSound.commit {n κ c : ℕ} {h₀ : Fin n} {mh : MultiHComState n}
    (h : MHSound κ c h₀ mh) (i : Fin n) (id : ℕ) (b : Bool) :
    MHSound κ c h₀ (mhCommit mh i id b) := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs with hg
  · obtain ⟨_, hnB⟩ := Bool.and_eq_true_iff.mp hg
    have hnone := Option.isNone_iff_eq_none.mp hnB
    refine ⟨fun k => ?_, fun k r id' hd => ?_, fun k hk ids v ho => ?_⟩
    · by_cases hki : k = i <;> simp [hki, h.cap]
    · by_cases hki : k = i
      · subst hki
        simp only [Function.update_self] at hd ⊢
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (h.comDel k r id' hd)
        simp [update_option_mono hnone hu]
      · simpa [Function.update_of_ne hki] using h.comDel k r id' (by simpa [hki] using hd)
    · by_cases hki : k = i
      · subst hki
        simp only [Function.update_self] at ho ⊢
        obtain ⟨hall, hv⟩ := h.openSound k hk ids v ho
        refine ⟨List.all_eq_true.mpr fun x hx => ?_, ?_⟩
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall x hx)
          simp [update_option_mono hnone hu]
        · exact hv.trans (xorBits_eq_of_mono hall fun _ _ hu => update_option_mono hnone hu).symm
      · simpa [Function.update_of_ne hki] using h.openSound k hk ids v (by simpa [hki] using ho)
  · exact h

/-- `MHSound` is preserved by `mhCommitCrossAll`. -/
theorem MHSound.commitCrossAll {n κ c : ℕ} {h₀ : Fin n} {mh : MultiHComState n}
    (h : MHSound κ c h₀ mh) (w : ℕ) (i : Fin n) (cross : Fin n → Bool) :
    MHSound κ c h₀ (mhCommitCrossAll κ w i cross mh) := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n), MHSound κ c h₀ m →
      MHSound κ c h₀ (l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else acc) m) := by
    intro l
    induction l with
    | nil => exact fun _ hm => hm
    | cons j rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      split_ifs
      · exact ih _ (hm.commit i _ _)
      · exact ih _ hm
  exact haux (List.finRange n) mh h

/-- `MHSound` is preserved by `mhSetOpened` when `i = h₀` or the opening is sound. -/
theorem MHSound.setOpened {n κ c : ℕ} {h₀ : Fin n} {mh : MultiHComState n}
    (h : MHSound κ c h₀ mh) (i : Fin n) (ids : List ℕ) (v : Bool)
    (hok : i ≠ h₀ → (mh.bank i).allCommitted ids = true ∧ v = xorBits (mh.bank i).bits ids) :
    MHSound κ c h₀ (mhSetOpened mh i ids v) := by
  refine ⟨fun k => ?_, fun k r id hd => ?_, fun k hk ids' v' ho => ?_⟩
  · by_cases hki : k = i <;> simp [mhSetOpened, hki, h.cap]
  · by_cases hki : k = i
    · subst hki
      simp only [mhSetOpened, Function.update_self] at hd ⊢
      exact h.comDel k r id hd
    · simp only [mhSetOpened, Function.update_of_ne hki] at hd ⊢
      exact h.comDel k r id hd
  · dsimp only [mhSetOpened] at ho ⊢
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self] at ho ⊢
      by_cases hid : ids' = ids
      · subst hid
        rw [Function.update_self] at ho
        cases ho
        exact hok hk
      · rw [Function.update_of_ne hid] at ho
        exact h.openSound k hk ids' v' ho
    · simp only [Function.update_of_ne hki] at ho ⊢
      exact h.openSound k hk ids' v' ho

/-- Per-edge soundness predicate matching `HMSound` at a single edge `e`. -/
structure HMEdgeSound {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (e : Fin (pairCount n)) (hs : HComMulState) : Prop where
  corrupt : hs.corrupt = edgeCorrupt C e
  cap : ∀ r, (hs.hcomAnd.hcom.bank r).cap = 1 + mpGMWPairStride κ * c
  comDel : ∀ r id, (hs.hcomAnd.hcom.bank r).comDelivered id = true →
    ((hs.hcomAnd.hcom.bank r).bits id).isSome = true
  openSound : ∀ r, edgeParty e r ≠ h₀ → ∀ ids v, (hs.hcomAnd.hcom.bank r).opened ids = some v →
    (hs.hcomAnd.hcom.bank r).allCommitted ids = true ∧
      v = xorBits (hs.hcomAnd.hcom.bank r).bits ids
  sharesSound : ∀ mId uv, (hs.mulSlots mId).shares = some uv →
    ∃ sp a b, (hs.mulSlots mId).req 0 = some sp ∧ (hs.mulSlots mId).req 1 = some sp ∧
      (hs.hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
      (hs.hcomAnd.hcom.bank 1).bits sp.idB = some b ∧
      ((edgeParty e 0 ≠ h₀ ∧ edgeParty e 1 ≠ h₀) → (uv.1 ^^ uv.2) = (a && b))
  outComShares : ∀ mId r, (hs.mulSlots mId).outCommitted r = true →
    (hs.mulSlots mId).shares.isSome = true
  outComSound : ∀ mId r, (hs.mulSlots mId).outCommitted r = true →
    ∀ sp uv, (hs.mulSlots mId).req 0 = some sp → (hs.mulSlots mId).shares = some uv →
      (hs.hcomAnd.hcom.bank r).bits (if r = 0 then sp.idU else sp.idV) = some (roleShare r uv)
  delivSound : ∀ mId r, (hs.mulSlots mId).delivered r = true →
    ∃ sp uv, (hs.mulSlots mId).req 0 = some sp ∧ (hs.mulSlots mId).shares = some uv ∧
      (hs.hcomAnd.hcom.bank 0).bits sp.idU = some uv.1 ∧
      (hs.hcomAnd.hcom.bank 1).bits sp.idV = some uv.2

/-- `HMSound` is equivalent to pointwise `HMEdgeSound`. -/
theorem hmSound_iff_edge {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n} {hm : PairMap n} :
    HMSound κ c C h₀ hm ↔ ∀ e, HMEdgeSound κ c C h₀ e (hm e) :=
  ⟨fun h e => ⟨h.corrupt e, h.cap e, h.comDel e, h.openSound e, h.sharesSound e,
      h.outComShares e, h.outComSound e, h.delivSound e⟩,
   fun h => ⟨fun e => (h e).corrupt, fun e => (h e).cap, fun e => (h e).comDel,
      fun e => (h e).openSound, fun e => (h e).sharesSound, fun e => (h e).outComShares,
      fun e => (h e).outComSound, fun e => (h e).delivSound⟩⟩

/-- `HMEdgeSound` is preserved by `setBankBit` on a fresh slot. -/
theorem HMEdgeSound.setBankBit {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    {role : Fin 2} {id : ℕ} (b : Bool) (hnone : (hs.hcomAnd.hcom.bank role).bits id = none) :
    HMEdgeSound κ c C h₀ e (hs.setBankBit role id b) := by
  obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ := h
  have hmono : ∀ r id' v, (hs.hcomAnd.hcom.bank r).bits id' = some v →
      ((hs.setBankBit role id b).hcomAnd.hcom.bank r).bits id' = some v :=
    fun _ _ _ hv => HComMulState.setBankBit_bits_mono hnone hv
  have hmeta : ∀ r,
      ((hs.setBankBit role id b).hcomAnd.hcom.bank r).cap = (hs.hcomAnd.hcom.bank r).cap ∧
      ((hs.setBankBit role id b).hcomAnd.hcom.bank r).comDelivered =
        (hs.hcomAnd.hcom.bank r).comDelivered ∧
      ((hs.setBankBit role id b).hcomAnd.hcom.bank r).opened =
        (hs.hcomAnd.hcom.bank r).opened := fun r => by
    by_cases hr : r = role <;> simp [HComMulState.setBankBit, hr]
  refine ⟨hcor, fun r => (hmeta r).1.trans (hcap r), fun r id' hd => ?_,
    fun r hr ids v ho => ?_, fun mId uv huv => ?_, hocs,
    fun mId r h1 sp uv h2 h3 => hmono r _ _ (hoc mId r h1 sp uv h2 h3),
    fun mId r hd => ?_⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hcd r id' ((hmeta r).2.1 ▸ hd))
    simp [hmono r id' u hu]
  · obtain ⟨hall, hv⟩ := hop r hr ids v ((hmeta r).2.2 ▸ ho)
    refine ⟨List.all_eq_true.mpr fun x hx => ?_,
      hv.trans (xorBits_eq_of_mono hall (hmono r)).symm⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall x hx)
    simp [hmono r x u hu]
  · obtain ⟨sp, a, b', h0, h1, ha, hb, hx⟩ := hsh mId uv huv
    exact ⟨sp, a, b', h0, h1, hmono 0 _ _ ha, hmono 1 _ _ hb, hx⟩
  · obtain ⟨sp, uv, h0, huv, hu, hv⟩ := hdel mId r hd
    exact ⟨sp, uv, h0, huv, hmono 0 _ _ hu, hmono 1 _ _ hv⟩

/-- `HMEdgeSound` is preserved by `hmStep role (.commit id b)`. -/
theorem HMEdgeSound.commit {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    (role : Fin 2) (id : ℕ) (b : Bool) :
    HMEdgeSound κ c C h₀ e (hmStep role (.commit id b) hs) := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧
      (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2]
    exact h.setBankBit b hg.2
  · have heq : hmStep role (.commit id b) hs = hs := by
      dsimp only [hmStep, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender]
      have hf : (decide (id < (hs.hcomAnd.hcom.bank role).cap) &&
          ((hs.hcomAnd.hcom.bank role).bits id).isNone) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Option.isNone_eq_false_iff,
          Option.isSome_iff_ne_none]
        tauto
      simp [hf]
    rwa [heq]

/-- `HMEdgeSound` is preserved by `hmSetOpened` when `edgeParty e role = h₀` or sound. -/
theorem HMEdgeSound.setOpened {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    (role : Fin 2) (ids : List ℕ) (v : Bool)
    (hok : edgeParty e role ≠ h₀ →
      (hs.hcomAnd.hcom.bank role).allCommitted ids = true ∧
        v = xorBits (hs.hcomAnd.hcom.bank role).bits ids) :
    HMEdgeSound κ c C h₀ e (hmSetOpened hs role ids v) := by
  obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ := h
  have hbits : ∀ r, ((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).bits =
      (hs.hcomAnd.hcom.bank r).bits := fun r => by
    by_cases hr : r = role <;> simp [hmSetOpened, hr]
  refine ⟨hcor, fun r => by by_cases hr : r = role <;> simp [hmSetOpened, hr, hcap],
    fun r id hd => by
      rw [hbits r]
      exact hcd r id (by by_cases hr : r = role <;> simpa [hmSetOpened, hr] using hd),
    fun r hr ids' v' ho => ?_,
    fun mId uv huv => by
      obtain ⟨sp, a, b, q0, q1, ha, hb, hx⟩ := hsh mId uv huv
      exact ⟨sp, a, b, q0, q1, by rwa [hbits], by rwa [hbits], hx⟩,
    hocs, fun mId r h1 sp uv h2 h3 => by
      rw [hbits]
      exact hoc mId r h1 sp uv h2 h3,
    fun mId r hd => by
      obtain ⟨sp, uv, q0, hs', b0, b1⟩ := hdel mId r hd
      exact ⟨sp, uv, q0, hs', by rwa [hbits], by rwa [hbits]⟩⟩
  change (ids'.all fun id => (((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).bits id).isSome) =
      true ∧ _
  rw [hbits r]
  by_cases hrr : r = role
  · subst hrr
    simp only [hmSetOpened, Function.update_self] at ho
    by_cases hid : ids' = ids
    · subst hid
      rw [Function.update_self] at ho
      cases ho
      exact hok hr
    · rw [Function.update_of_ne hid] at ho
      exact hop r hr ids' v' ho
  · simp only [hmSetOpened, Function.update_of_ne hrr] at ho
    exact hop r hr ids' v' ho

/-- `HMEdgeSound` is preserved by `hmSimProveAnd`. -/
theorem HMEdgeSound.simProveAnd {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    (role : Fin 2) (idA idB idD : ℕ) :
    HMEdgeSound κ c C h₀ e (hmSimProveAnd role idA idB idD hs) := by
  dsimp only [hmSimProveAnd]
  split_ifs
  · exact ⟨h.corrupt, h.cap, h.comDel, h.openSound, h.sharesSound, h.outComShares, h.outComSound,
      h.delivSound⟩
  · exact h

/-- `HMEdgeSound` is preserved by `hmStep role (.reqMul mId sp)`. -/
theorem HMEdgeSound.reqMul {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    (role : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HMEdgeSound κ c C h₀ e (hmStep role (.reqMul mId sp) hs) := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs with hg
  · have hnone : (hs.mulSlots mId).req role = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2
    obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ := h
    have hrm : ∀ m r sp', (hs.mulSlots m).req r = some sp' →
        ((hs.setMul mId { hs.mulSlots mId with
          req := Function.update (hs.mulSlots mId).req role (some sp) }).mulSlots m).req r =
          some sp' := fun m r sp' hq => by
      dsimp only [HComMulState.setMul]
      by_cases hm : m = mId
      · subst hm
        rw [Function.update_self]
        exact update_option_mono hnone hq
      · rwa [Function.update_of_ne hm]
    have hshEq : ∀ m, ((hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) }).mulSlots m).shares =
        (hs.mulSlots m).shares := fun m => by
      by_cases hm : m = mId <;> simp [HComMulState.setMul, hm]
    have hocEq : ∀ m, ((hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) }).mulSlots m).outCommitted =
        (hs.mulSlots m).outCommitted := fun m => by
      by_cases hm : m = mId <;> simp [HComMulState.setMul, hm]
    have hdEq : ∀ m, ((hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) }).mulSlots m).delivered =
        (hs.mulSlots m).delivered := fun m => by
      by_cases hm : m = mId <;> simp [HComMulState.setMul, hm]
    refine ⟨hcor, hcap, hcd, hop, fun m uv huv => ?_,
      fun m r ho => by
        rw [hshEq]
        exact hocs m r (by rwa [← hocEq]),
      fun m r ho sp' uv hq huv => ?_,
      fun m r hd => ?_⟩
    · obtain ⟨sp0, a, b, h0, h1, ha, hb, hx⟩ := hsh m uv (by rwa [← hshEq])
      exact ⟨sp0, a, b, hrm m 0 sp0 h0, hrm m 1 sp0 h1, ha, hb, hx⟩
    · rw [hshEq] at huv
      obtain ⟨sp0, _, _, h0, _, _, _, _⟩ := hsh m uv huv
      have hspeq : sp0 = sp' := Option.some.inj ((hrm m 0 sp0 h0).symm.trans hq)
      subst hspeq
      exact hoc m r (by rwa [← hocEq]) sp0 uv h0 huv
    · obtain ⟨sp0, uv, h0, huv, hu, hv⟩ := hdel m r (by rwa [← hdEq])
      exact ⟨sp0, uv, hrm m 0 sp0 h0, by rwa [hshEq], hu, hv⟩
  · exact h

/-- `HMSound` is preserved by `applyPairPeers` when `g` preserves `HMEdgeSound`. -/
theorem HMSound.applyPairPeers {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n} {hm : PairMap n}
    (h : HMSound κ c C h₀ hm) (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState)
    (hg : ∀ e role, edgeParty e role = i → HMEdgeSound κ c C h₀ e (hm e) →
      HMEdgeSound κ c C h₀ e (g role (edgeParty e (1 - role)) (hm e))) :
    HMSound κ c C h₀ (AuthGMWSim.applyPairPeers i g hm) := by
  rw [hmSound_iff_edge] at h ⊢
  intro e
  dsimp only [AuthGMWSim.applyPairPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact h e
  | some role => exact hg e role (pairEmb_of_pairIndex_eq_some hpi) (h e)

/-- `HMSound` is preserved by `Function.update` at `e` when the new edge state is sound. -/
theorem HMSound.update {n κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n} {hm : PairMap n}
    (h : HMSound κ c C h₀ hm) (e : Fin (pairCount n)) {hs' : HComMulState}
    (he : HMEdgeSound κ c C h₀ e hs') :
    HMSound κ c C h₀ (Function.update hm e hs') := by
  rw [hmSound_iff_edge] at h ⊢
  intro e'
  by_cases h' : e' = e
  · subst h'
    simpa using he
  · simpa [Function.update_of_ne h'] using h e'

/-! ### Write-once subroutine monotonicity `SubMono` -/

/-- Write-once monotonicity of `s.mh` and `s.hm` between `s` and `s'`. -/
structure SubMono {n : ℕ} (s s' : AuthGMWSimState n) : Prop where
  mhBits : ∀ k id b, (s.mh.bank k).bits id = some b → (s'.mh.bank k).bits id = some b
  hmBits : ∀ e r id b, ((s.hm e).hcomAnd.hcom.bank r).bits id = some b →
    ((s'.hm e).hcomAnd.hcom.bank r).bits id = some b
  hmReq : ∀ e mId r sp, ((s.hm e).mulSlots mId).req r = some sp →
    ((s'.hm e).mulSlots mId).req r = some sp
  hmShares : ∀ e mId uv, ((s.hm e).mulSlots mId).shares = some uv →
    ((s'.hm e).mulSlots mId).shares = some uv
  hmDeliv : ∀ e mId r, ((s.hm e).mulSlots mId).delivered r = true →
    ((s'.hm e).mulSlots mId).delivered r = true

section SubMonoLemmas

variable {n : ℕ} {s s' : AuthGMWSimState n}

/-- `SubMono` when `mh` and `hm` are unchanged. -/
theorem SubMono.of_eq (hmh : s'.mh = s.mh) (hhm : s'.hm = s.hm) : SubMono s s' :=
  ⟨fun _ _ _ h => by rwa [hmh], fun _ _ _ _ h => by rwa [hhm],
   fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm],
   fun _ _ _ h => by rwa [hhm]⟩

/-- `SubMono` is reflexive. -/
theorem SubMono.refl (s : AuthGMWSimState n) : SubMono s s := .of_eq rfl rfl

/-- `SubMono` preserves `mh` `bits.isSome`. -/
theorem SubMono.mh_isSome (hm : SubMono s s') {k : Fin n} {id : ℕ}
    (h : ((s.mh.bank k).bits id).isSome = true) : ((s'.mh.bank k).bits id).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  simp [hm.mhBits k id b hb]

/-- `SubMono` preserves `mhBit` on committed slots. -/
private theorem SubMono.mhBit_eq (hm : SubMono s s') {k : Fin n} {id : ℕ}
    (h : ((s.mh.bank k).bits id).isSome = true) : mhBit s'.mh k id = mhBit s.mh k id := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  simp [mhBit, hb, hm.mhBits k id b hb]

/-- `SubMono` preserves `pairBit`. -/
private theorem SubMono.pairBit (hm : SubMono s s') {i j : Fin n} (hne : i ≠ j) {id : ℕ} {b : Bool}
    (h : AuthGMWSim.pairBit s.hm i j hne id = some b) :
    AuthGMWSim.pairBit s'.hm i j hne id = some b :=
  hm.hmBits _ _ id b h

/-- `SubMono` preserves `pairBit.isSome`. -/
private theorem SubMono.pairBit_isSome (hm : SubMono s s') {i j : Fin n} (hne : i ≠ j) {id : ℕ}
    (h : (AuthGMWSim.pairBit s.hm i j hne id).isSome = true) :
    (AuthGMWSim.pairBit s'.hm i j hne id).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  simp [hm.pairBit hne hb]

/-- `SubMono` preserves `mulSlots.shares.isSome`. -/
private theorem SubMono.shares_isSome (hm : SubMono s s') {e : Fin (pairCount n)} {mId : ℕ}
    (h : ((s.hm e).mulSlots mId).shares.isSome = true) :
    ((s'.hm e).mulSlots mId).shares.isSome = true := by
  obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp h
  simp [hm.hmShares e mId uv huv]

/-- `SubMono` preserves `pairMulShare` on computed sessions. -/
theorem SubMono.pairMulShare_eq (hm : SubMono s s') {i j : Fin n} (hne : i ≠ j) {mId : ℕ}
    (h : ((s.hm (findPair i j hne)).mulSlots mId).shares.isSome = true) :
    pairMulShare s'.hm i j hne mId = pairMulShare s.hm i j hne mId := by
  obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp h
  rw [pairMulShare_eq_of_shares hne (hm.hmShares _ mId uv huv),
    pairMulShare_eq_of_shares hne huv]

/-- `mhCommit` is write-once on `bits`. -/
theorem mhCommit_bits_mono (mh : MultiHComState n) (i : Fin n) (id : ℕ) (b : Bool)
    {k : Fin n} {id' : ℕ} {v : Bool} (hv : (mh.bank k).bits id' = some v) :
    ((mhCommit mh i id b).bank k).bits id' = some v := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs with hg
  · dsimp only
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact update_option_mono (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2) hv
    · rwa [Function.update_of_ne hki]
  · exact hv

/-- `mhSetOpened` preserves `bits`. -/
theorem mhSetOpened_bits (mh : MultiHComState n) (i : Fin n) (ids : List ℕ) (v : Bool)
    (k : Fin n) : ((mhSetOpened mh i ids v).bank k).bits = (mh.bank k).bits := by
  by_cases hki : k = i <;> simp [mhSetOpened, hki]

/-- `SubMono` preserves `sacDeltaZ` when `sacReady` holds. -/
theorem SubMono.sacDeltaZ_eq (hm : SubMono s s') {κ : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {w w₁ w₂ : ℕ} (hr : sacReady κ C h₀ s w)
    (hwc : (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂))) :
    sacDeltaZ κ C s'.mh s'.hm w w₁ w₂ = sacDeltaZ κ C s.mh s.hm w w₁ w₂ := by
  obtain ⟨u₁, u₂, hwu, hbits, hmul⟩ := hr
  have heq := hwu.symm.trans hwc
  simp only [Option.some.injEq, AuthGMWWireOp.gate.injEq, AuthGMWGateOp.and.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact corruptMulDelta_congr C _ _
    (fun k hk => hm.mhBit_eq (hbits k hk).1)
    (fun k hk => hm.mhBit_eq (hbits k hk).2.1)
    (fun k hk => hm.mhBit_eq (hbits k hk).2.2)
    (fun k hk h hh hne => ⟨hm.pairMulShare_eq hne (hmul h hh k hk hne).1,
      hm.pairMulShare_eq hne (hmul h hh k hk hne).2⟩)

/-- `SubMono` preserves `sacDeltaC` when `sacRoundLocked` holds. -/
theorem SubMono.sacDeltaC_eq (hm : SubMono s s') {κ : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {w w₁ w₂ t : ℕ} (hl : sacRoundLocked κ C h₀ s w t)
    (hwc : (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂))) :
    sacDeltaC κ C s'.mh s'.hm w w₂ t = sacDeltaC κ C s.mh s.hm w w₂ t := by
  obtain ⟨⟨u₁, u₂, hwu, hbits, _⟩, _, hmp, hmul⟩ := hl
  have heq := hwu.symm.trans hwc
  simp only [Option.some.injEq, AuthGMWWireOp.gate.injEq, AuthGMWGateOp.and.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact corruptMulDelta_congr C _ _
    (fun k hk => hm.mhBit_eq (hmp k hk).1)
    (fun k hk => hm.mhBit_eq (hbits k hk).2.1)
    (fun k hk => hm.mhBit_eq (hmp k hk).2)
    (fun k hk h hh hne => ⟨hm.pairMulShare_eq hne (hmul h hh k hk hne).1,
      hm.pairMulShare_eq hne (hmul h hh k hk hne).2⟩)

/-- `SubMono` preserves `sacCoinSum` when `sacRoundLocked` and `h₀.sacCoinBit` is unchanged. -/
theorem SubMono.sacCoinSum_eq (hm : SubMono s s') {κ : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {w t : ℕ} (hl : sacRoundLocked κ C h₀ s w t)
    (hcb : (s'.st.party h₀).sacCoinBit (w, t) = (s.st.party h₀).sacCoinBit (w, t)) :
    sacCoinSum κ h₀ s' w t = sacCoinSum κ h₀ s w t := by
  dsimp only [sacCoinSum]
  rw [hcb]
  congr 1
  exact xorPeers_congr fun k hk => hm.mhBit_eq (hl.2.1 k hk)

/-- `SubMono` preserves `sacReady` when `h₀.wireCmd` is monotone. -/
private theorem SubMono.sacReady_mono (hm : SubMono s s') {κ : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {w : ℕ} (hwc : ∀ op, (s.st.party h₀).wireCmd w = some op → (s'.st.party h₀).wireCmd w = some op)
    (hr : sacReady κ C h₀ s w) : sacReady κ C h₀ s' w := by
  obtain ⟨w₁, w₂, hw, hb, hmul⟩ := hr
  exact ⟨w₁, w₂, hwc _ hw,
    fun k hk => ⟨hm.mh_isSome (hb k hk).1, hm.mh_isSome (hb k hk).2.1, hm.mh_isSome (hb k hk).2.2⟩,
    fun h hh k hk hne => ⟨hm.shares_isSome (hmul h hh k hk hne).1,
      hm.shares_isSome (hmul h hh k hk hne).2⟩⟩

/-- On a pivot-opened sacrifice round, `SubMono` preserves every peer's `mpGMWSacDIds` and
`mpGMWSacVIds` XORs as well as `pivotSacVVal`. -/
theorem SubMono.sacDV_eq (hm : SubMono s s') {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {sF : AuthGMWState n} (hI : Inv κ c C hH s sF)
    {w t w₁ w₂ : ℕ} (ho : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true)
    (hwc : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂))) (e d : Bool) :
    (∀ k, k ≠ pivot C hH →
      xorBits (s'.mh.bank k).bits (mpGMWSacDIds n κ w w₁ t e) =
        xorBits (s.mh.bank k).bits (mpGMWSacDIds n κ w w₁ t e)) ∧
    pivotSacVVal κ C (pivot C hH) s'.mh s'.hm w w₁ w₂ t e d =
      pivotSacVVal κ C (pivot C hH) s.mh s.hm w w₁ w₂ t e d := by
  let h₀ := pivot C hH
  obtain ⟨hl, hallCC⟩ := hI.sacRoundLocked_of_opened ho
  have hsp0 := (hI.pwf0.sacCoinComWF w t (hallCC h₀ (pivot_notMem hH))).2
  obtain ⟨hst0, ht, _⟩ := hI.pwf0.sacStartedWF w t (hI.pwf0.sacProdWF w t hsp0)
  have hr1 := hI.pwf0.startedDeps w _ hst0 hwc w₁ (by simp [AuthGMWWireOp.deps])
  have hr2 := hI.pwf0.startedDeps w _ hst0 hwc w₂ (by simp [AuthGMWWireOp.deps])
  have hpeer : ∀ k : Fin n,
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true := fun k => by
    by_cases hk : k ∈ C
    · have hc := hI.ss.sacCoinComInv h₀ (pivot_notMem hH) w t (hallCC h₀ (pivot_notMem hH)) k hk
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · obtain ⟨hsc, hsp⟩ := (hI.pwf k hk).sacCoinComWF w t (hallCC k hk)
      have hss := (hI.pwf k hk).sacProdWF w t hsp
      exact ⟨by rwa [hI.occ.mhOcc k hk w .share trivial],
        by rwa [hI.occ.mhOcc k hk w (.sacMask t) ht],
        by rwa [hI.occ.mhOcc k hk w (.sacProd t) ht]⟩
  refine ⟨fun k _ => xorBits_eq_of_mono ?_ (hm.mhBits k), ?_⟩
  · cases e <;> simp [mpGMWSacDIds, (hpeer k).2.1, hI.ready_mhShare_isSome hr1 k]
  · dsimp only [pivotSacVVal]
    rw [hm.sacDeltaC_eq hl hwc, hm.sacDeltaZ_eq hl.1 hwc]
    congr 2
    refine xorPeers_congr fun k _ => xorBits_eq_of_mono ?_ (hm.mhBits k)
    cases e <;> cases d <;>
      simp [mpGMWSacVIds, (hpeer k).1, (hpeer k).2.2, hI.ready_mhShare_isSome hr2 k]

/-- `syncBudget` and `noBadSync` are preserved under `SubMono` when corrupt-to-honest sync
challenges are unchanged. -/
theorem syncBudget_le_of_mono {κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
    {sF : AuthGMWState n} (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hch : ∀ sk, sk.sender ∈ C → sk.verifier ∉ C →
      s'.st.pub.syncChallenge sk = s.st.pub.syncChallenge sk) :
    (∀ sd ∈ C, ∀ v ∉ C, ∀ w < c, ∀ k, k.inBounds κ →
      syncEquiv κ s' sd v k w → syncAlive κ s' sd v k w → 0 < syncRem κ s' sd v k w) ∧
    syncBudget κ c C s' ≤ syncBudget κ c C s := by
  have hslot : ∀ sd ∈ C, ∀ v ∉ C, ∀ w < c, ∀ k, k.inBounds κ →
      (syncEquiv κ s' sd v k w → syncAlive κ s' sd v k w → 0 < syncRem κ s' sd v k w) ∧
      syncSlotBudget κ s' sd v k w ≤ syncSlotBudget κ s sd v k w := fun sd hsd v hv w hw k hk => by
    have hrem : syncRem κ s' sd v k w = syncRem κ s sd v k w := by
      dsimp only [syncRem]
      exact congrArg Finset.card (Finset.filter_congr fun t _ => by rw [hch _ hsd hv])
    have halRev : syncAlive κ s' sd v k w → syncAlive κ s sd v k w :=
      fun ha' t ht ⟨ch, hc, hne, bM, bP, rM, rP, h1, h2, h3, h4, hd⟩ =>
        ha' t ht ⟨ch, (hch _ hsd hv).trans hc, hne, bM, bP, rM, rP,
          hm.mhBits _ _ _ h1, hm.pairBit hne h2, hm.mhBits _ _ _ h3, hm.pairBit hne h4, hd⟩
    by_cases ha' : syncAlive κ s' sd v k w
    · have ha : syncAlive κ s sd v k w := halRev ha'
      by_cases heq : syncEquiv κ s sd v k w
      · obtain ⟨hne, bM, bP, h1, h2, hd⟩ := heq
        have heq' : syncEquiv κ s' sd v k w :=
          ⟨hne, bM, bP, hm.mhBits _ _ _ h1, hm.pairBit hne h2, hd⟩
        have heq0 : syncEquiv κ s sd v k w := ⟨hne, bM, bP, h1, h2, hd⟩
        exact ⟨fun _ _ => hrem ▸ hI.ss.noBadSync sd hsd v hv w hw k hk heq0 ha,
          by simp [syncSlotBudget, ha', ha, heq', heq0, hrem]⟩
      · by_cases heq' : syncEquiv κ s' sd v k w
        · have hfull : syncRem κ s sd v k w = κ + 1 := by
            have hnone : ∀ t < κ + 1, s.st.pub.syncChallenge ⟨sd, v, k, w, t⟩ = none := by
              intro t _
              cases hc : s.st.pub.syncChallenge ⟨sd, v, k, w, t⟩ with
              | none => rfl
              | some ch =>
                exfalso
                obtain ⟨_, hne, hbM, _, hbP, _⟩ :=
                  hI.ss.syncChalCom ⟨sd, v, k, w, t⟩ hsd hv (by simp [hc])
                obtain ⟨bM, h1⟩ := Option.isSome_iff_exists.mp hbM
                obtain ⟨bP, h2⟩ := Option.isSome_iff_exists.mp hbP
                obtain ⟨_, bM', bP', h1', h2', hd'⟩ := heq'
                have e1 : bM = bM' := Option.some.inj ((hm.mhBits _ _ _ h1).symm.trans h1')
                have e2 : bP = bP' := Option.some.inj ((hm.pairBit hne h2).symm.trans h2')
                exact heq ⟨hne, bM, bP, h1, h2, e1.symm ▸ e2.symm ▸ hd'⟩
            dsimp only [syncRem]
            rw [Finset.filter_true_of_mem fun t ht => by
              simp [hnone t (Finset.mem_range.mp ht)], Finset.card_range]
          exact ⟨fun _ _ => by omega, by simp [syncSlotBudget, ha', ha, heq', heq, hrem, hfull]⟩
        · exact ⟨fun h => absurd h heq', by simp [syncSlotBudget, ha', ha, heq', heq]⟩
    · exact ⟨fun _ h => absurd h ha', by simp [syncSlotBudget, ha']⟩
  refine ⟨fun sd hsd v hv w hw k hk => (hslot sd hsd v hv w hw k hk).1, ?_⟩
  refine Finset.sum_le_sum fun sd hsd => Finset.sum_le_sum fun v hv =>
    Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun ki _ => ?_
  exact (hslot sd hsd v (Finset.mem_sdiff.mp hv).2 w (Finset.mem_range.mp hw)
    (decodeSyncKind ki.val) (decodeSyncKind_inBounds ki.isLt)).2

/-- `sacBudget` and `noBadSac` are preserved under `SubMono` when `h₀.sacCoinOpened` is unchanged
and `h₀.sacCoinBit` is preserved on opened rounds. -/
theorem sacBudget_le_of_mono {κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
    {sF : AuthGMWState n} (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hwc : ∀ w op, (s.st.party (pivot C hH)).wireCmd w = some op →
      (s'.st.party (pivot C hH)).wireCmd w = some op)
    (hco : ∀ w t, (s'.st.party (pivot C hH)).sacCoinOpened (w, t) =
      (s.st.party (pivot C hH)).sacCoinOpened (w, t))
    (hcb : ∀ w t, (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true →
      (s'.st.party (pivot C hH)).sacCoinBit (w, t) =
        (s.st.party (pivot C hH)).sacCoinBit (w, t)) :
    (∀ w < c, sacEquiv κ C (pivot C hH) s' w → sacAlive κ C (pivot C hH) s' w →
      0 < sacRem κ (pivot C hH) s' w) ∧
    sacBudget κ c C (pivot C hH) s' ≤ sacBudget κ c C (pivot C hH) s := by
  let h₀ := pivot C hH
  have hslot : ∀ w < c,
      (sacEquiv κ C h₀ s' w → sacAlive κ C h₀ s' w → 0 < sacRem κ h₀ s' w) ∧
      sacSlotBudget κ C h₀ s' w ≤ sacSlotBudget κ C h₀ s w := fun w hw => by
    have hrem : sacRem κ h₀ s' w = sacRem κ h₀ s w := by
      dsimp only [sacRem]
      exact congrArg Finset.card (Finset.filter_congr fun t _ => by rw [hco w t])
    have halRev : sacAlive κ C h₀ s' w → sacAlive κ C h₀ s w := fun ha' t ht ho w₁ w₂ hww => by
      have hl := (hI.sacRoundLocked_of_opened ho).1
      have h' := ha' t ht ((hco w t).trans ho) w₁ w₂ (hwc w _ hww)
      rwa [hm.sacDeltaC_eq hl hww, hm.sacDeltaZ_eq hl.1 hww,
        hm.sacCoinSum_eq hl (hcb w t ho)] at h'
    by_cases ha' : sacAlive κ C h₀ s' w
    · have ha := halRev ha'
      by_cases heq : sacEquiv κ C h₀ s w
      · obtain ⟨hr, w₁, w₂, hww, hdz⟩ := heq
        have heq' : sacEquiv κ C h₀ s' w :=
          ⟨hm.sacReady_mono (hwc w) hr, w₁, w₂, hwc w _ hww,
            (hm.sacDeltaZ_eq hr hww).trans hdz⟩
        have heq0 : sacEquiv κ C h₀ s w := ⟨hr, w₁, w₂, hww, hdz⟩
        exact ⟨fun _ _ => hrem ▸ hI.ss.noBadSac w hw heq0 ha,
          by simp [sacSlotBudget, ha', ha, heq', heq0, hrem]⟩
      · by_cases heq' : sacEquiv κ C h₀ s' w
        · have hnr : ¬ sacReady κ C h₀ s w := fun hr => by
            have ⟨w₁, w₂, hww, _⟩ := hr
            obtain ⟨_, u₁, u₂, hwu', hdz'⟩ := heq'
            have hu := (hwc w _ hww).symm.trans hwu'
            simp only [Option.some.injEq, AuthGMWWireOp.gate.injEq, AuthGMWGateOp.and.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            exact heq ⟨hr, w₁, w₂, hww, (hm.sacDeltaZ_eq hr hww).symm.trans hdz'⟩
          have hfull : sacRem κ h₀ s w = κ + 1 := by
            dsimp only [sacRem]
            rw [Finset.filter_true_of_mem fun t _ => by
              cases ho : (s.st.party h₀).sacCoinOpened (w, t)
              · rfl
              · exact absurd (hI.sacRoundLocked_of_opened ho).1.1 hnr, Finset.card_range]
          exact ⟨fun _ _ => by omega, by simp [sacSlotBudget, ha', ha, heq', heq, hrem, hfull]⟩
        · exact ⟨fun h => absurd h heq', by simp [sacSlotBudget, ha', ha, heq', heq]⟩
    · exact ⟨fun _ h => absurd h ha', by simp [sacSlotBudget, ha']⟩
  refine ⟨fun w hw => (hslot w hw).1, ?_⟩
  dsimp only [sacBudget]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_le_sum fun w hw => (hslot w (Finset.mem_range.mp hw)).2

/-- Preserve `SyncSacWF.sacCoinComInv` under `SubMono` when honest `sacCoinCommitted` flags
are unchanged. -/
theorem SyncSacWF.sacCoinComInv_of_mono {κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    (hss : SyncSacWF κ c C h₀ s) (hm : SubMono s s')
    (hscc : ∀ i ∉ C, ∀ w t,
      (s'.st.party i).sacCoinCommitted (w, t) = (s.st.party i).sacCoinCommitted (w, t)) :
    ∀ i ∉ C, ∀ w t, (s'.st.party i).sacCoinCommitted (w, t) = true → ∀ k ∈ C,
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true ∧
      ∀ hne : k ≠ i, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some b ∧
        pairBit s'.hm k i hne (mpGMWPairSlot κ w (.sacMask t)) = some b :=
    fun i hi w t hc k hk => by
  obtain ⟨h1, h2, h3, h4⟩ := hss.sacCoinComInv i hi w t ((hscc i hi w t).symm.trans hc) k hk
  exact ⟨hm.mh_isSome h1, hm.mh_isSome h2, hm.mh_isSome h3, fun hne =>
    (h4 hne).imp fun _ ⟨ha, hb⟩ => ⟨hm.mhBits _ _ _ ha, hm.pairBit hne hb⟩⟩

/-- Combined `SyncSacWF` and `totalBudget` preservation for transitions that preserve
non-`sacCoinCommitted` sync/sacrifice invariants (with caller-supplied `sacCoinComInv`). -/
theorem syncSac_and_budget_of_mono {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {sF sF' : AuthGMWState n}
    (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hmhOp : ∀ k ∈ C, ∀ ids v, (s.mh.bank k).opened ids = some v →
      (s'.mh.bank k).opened ids = some v)
    (hhmOp : ∀ e r, edgeParty e r ∈ C → ∀ ids v,
      ((s.hm e).hcomAnd.hcom.bank r).opened ids = some v →
      ((s'.hm e).hcomAnd.hcom.bank r).opened ids = some v)
    (hch : ∀ sk, sk.sender ∈ C → sk.verifier ∉ C →
      s'.st.pub.syncChallenge sk = s.st.pub.syncChallenge sk)
    (hresp : ∀ sk z, sk.sender ∈ C → s.st.pub.syncResponse sk = some z →
      s'.st.pub.syncResponse sk = some z)
    (hsv : ∀ v ∉ C, ∀ sk, (s'.st.party v).syncVerified sk = (s.st.party v).syncVerified sk)
    (hrd : ∀ w, (s'.st.party (pivot C hH)).ready w = (s.st.party (pivot C hH)).ready w)
    (hscc : ∀ i ∉ C, ∀ w t, (s'.st.party i).sacCoinCommitted (w, t) = true → ∀ k ∈ C,
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true ∧
      ∀ hne : k ≠ i, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some b ∧
        pairBit s'.hm k i hne (mpGMWPairSlot κ w (.sacMask t)) = some b)
    (hwc : ∀ w op, (s.st.party (pivot C hH)).wireCmd w = some op →
      (s'.st.party (pivot C hH)).wireCmd w = some op)
    (hco : ∀ w t, (s'.st.party (pivot C hH)).sacCoinOpened (w, t) =
      (s.st.party (pivot C hH)).sacCoinOpened (w, t))
    (hdo : ∀ w t, (s'.st.party (pivot C hH)).sacDOpened (w, t) =
      (s.st.party (pivot C hH)).sacDOpened (w, t))
    (hvo : ∀ w t, (s'.st.party (pivot C hH)).sacVOpened (w, t) =
      (s.st.party (pivot C hH)).sacVOpened (w, t))
    (hvr : ∀ w t, (s'.st.party (pivot C hH)).sacVerified (w, t) =
      (s.st.party (pivot C hH)).sacVerified (w, t))
    (hcb : ∀ w t, (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true →
      (s'.st.party (pivot C hH)).sacCoinBit (w, t) =
        (s.st.party (pivot C hH)).sacCoinBit (w, t))
    (hcv : ∀ w t, (s.st.party (pivot C hH)).sacDOpened (w, t) = true →
      (s'.st.party (pivot C hH)).sacCoinVal (w, t) =
        (s.st.party (pivot C hH)).sacCoinVal (w, t) ∧
      s'.pivotSacD (w, t) = s.pivotSacD (w, t))
    (hdv : ∀ w t, (s.st.party (pivot C hH)).sacVOpened (w, t) = true →
      (s'.st.party (pivot C hH)).sacDVal (w, t) = (s.st.party (pivot C hH)).sacDVal (w, t) ∧
      s'.pivotSacV (w, t) = s.pivotSacV (w, t)) :
    SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let h₀ := pivot C hH
  obtain ⟨hnbSync, hbSync⟩ := syncBudget_le_of_mono hI hm hch
  obtain ⟨hnbSac, hbSac⟩ := sacBudget_le_of_mono hI hm hwc hco hcb
  have hwcBack : ∀ w t w₁ w₂, (s.st.party h₀).sacCoinOpened (w, t) = true →
      (s'.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) →
      (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) := fun w t w₁ w₂ ho h' => by
    have hsp := (hI.pwf0.sacCoinComWF w t (hI.pwf0.sacCoinOpenWF w t ho)).2
    obtain ⟨_, _, u₁, u₂, hu⟩ := hI.pwf0.sacStartedWF w t (hI.pwf0.sacProdWF w t hsp)
    exact hu.trans ((hwc w _ hu).symm.trans h')
  refine ⟨{
    syncChalCom := fun sk hsd hv hcs => by
      rw [hch sk hsd hv] at hcs
      obtain ⟨hval, hne, h1, h2, h3, h4⟩ := hI.ss.syncChalCom sk hsd hv hcs
      exact ⟨hval, hne, hm.mh_isSome h1, hm.mh_isSome h2,
        hm.pairBit_isSome hne h3, hm.pairBit_isSome hne h4⟩
    syncVerInv := fun sk hsd hv hvv => by
      rw [hsv sk.verifier hv sk] at hvv
      obtain ⟨hval, ch, z, hc, hz, hne, hmO, hpO⟩ := hI.ss.syncVerInv sk hsd hv hvv
      exact ⟨hval, ch, z, (hch sk hsd hv).trans hc, hresp sk z hsd hz, hne,
        hmhOp sk.sender hsd _ z hmO, hhmOp _ _ (by rwa [edgeParty_findPair_self hne]) _ z hpO⟩
    readySync := fun w hr j hj h hh hne => by
      obtain ⟨b, h1, h2⟩ := hI.ss.readySync w ((hrd w).symm.trans hr) j hj h hh hne
      exact ⟨b, hm.mhBits _ _ _ h1, hm.pairBit hne h2⟩
    sacCoinComInv := hscc
    sacCoinOpenInv := fun w t ho k hk =>
      hm.mh_isSome (hI.ss.sacCoinOpenInv w t ((hco w t).symm.trans ho) k hk)
    sacDOpenInv := fun w t hd => by
      have hd0 := (hdo w t).symm.trans hd
      have ho0 := hI.pwf0.sacDOpenWF w t hd0
      rw [(hcv w t hd0).1, hm.sacCoinSum_eq (hI.sacRoundLocked_of_opened ho0).1 (hcb w t ho0)]
      exact hI.ss.sacDOpenInv w t hd0
    sacVOpenInv := fun w t w₁ w₂ hv hww' => by
      have hv0 := (hvo w t).symm.trans hv
      have hd0 := hI.pwf0.sacVOpenWF w t hv0
      have ho0 := hI.pwf0.sacDOpenWF w t hd0
      have hww := hwcBack w t w₁ w₂ ho0 hww'
      obtain ⟨hde, hve⟩ := hI.ss.sacVOpenInv w t w₁ w₂ hv0 hww
      obtain ⟨hcv1, hcv2⟩ := hcv w t hd0
      obtain ⟨hdv1, hdv2⟩ := hdv w t hv0
      obtain ⟨hD, hV⟩ := hm.sacDV_eq hI ho0 hww ((s.st.party h₀).sacCoinVal (w, t))
        ((s.st.party h₀).sacDVal (w, t))
      refine ⟨?_, by rw [hdv2, hcv1, hdv1, hV, hve]⟩
      rw [hdv1, hcv2, hcv1, hde]
      congr 1
      exact (xorPeers_congr hD).symm
    sacVerInv := fun w t w₁ w₂ hvv hww' => by
      have hv0 := (hvr w t).symm.trans hvv
      have ho0 := hI.pwf0.sacDOpenWF w t (hI.pwf0.sacVOpenWF w t (hI.pwf0.sacVerWF w t hv0))
      have hww := hwcBack w t w₁ w₂ ho0 hww'
      have hl := (hI.sacRoundLocked_of_opened ho0).1
      rw [hm.sacDeltaC_eq hl hww, hm.sacDeltaZ_eq hl.1 hww, hm.sacCoinSum_eq hl (hcb w t ho0)]
      exact hI.ss.sacVerInv w t w₁ w₂ hv0 hww
    noBadSync := hnbSync
    noBadSac := hnbSac }, add_le_add hbSync hbSac⟩

/-- Convenience specialization of `syncSac_and_budget_of_mono` when `s'.st = s.st` and pivot
aux tables are unchanged. -/
theorem syncSac_and_budget_of_same_st {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {sF sF' : AuthGMWState n}
    (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hst : s'.st = s.st) (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hmhOp : ∀ k ∈ C, ∀ ids v, (s.mh.bank k).opened ids = some v →
      (s'.mh.bank k).opened ids = some v)
    (hhmOp : ∀ e r, edgeParty e r ∈ C → ∀ ids v,
      ((s.hm e).hcomAnd.hcom.bank r).opened ids = some v →
      ((s'.hm e).hcomAnd.hcom.bank r).opened ids = some v) :
    SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) :=
  syncSac_and_budget_of_mono hI hm hmhOp hhmOp
    (fun _ _ _ => by rw [hst]) (fun _ _ _ h => by rwa [hst]) (fun _ _ _ => by rw [hst])
    (fun _ => by rw [hst]) (hI.ss.sacCoinComInv_of_mono hm fun _ _ _ _ => by rw [hst])
    (fun _ _ h => by rwa [hst])
    (fun _ _ => by rw [hst]) (fun _ _ => by rw [hst]) (fun _ _ => by rw [hst])
    (fun _ _ => by rw [hst]) (fun _ _ _ => by rw [hst])
    (fun _ _ _ => ⟨by rw [hst], by rw [hpD]⟩) (fun _ _ _ => ⟨by rw [hst], by rw [hpV]⟩)

end SubMonoLemmas

/-! ### Single-pass pivot-reconstruction stability (`PivotStable`) -/

/-- Hypothesis bundle guaranteeing that every already-active reconstructed pivot value matches
between `(s, sF, ω)` and `(s', sF', ω')`. -/
structure PivotStable {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s s' : AuthGMWSimState n) (sF sF' : AuthGMWState n) (ω ω' : Coins n κ c) : Prop where
  sub : SubMono s s'
  wiresMono : ∀ w v, sF.wires w = some v → sF'.wires w = some v
  inVal0Mono : ∀ w, (s.st.party h₀).started w = true →
    (s.st.party h₀).wireCmd w = some (.input h₀) → sF'.inputVal w h₀ = sF.inputVal w h₀
  inShiftEq : ∀ w h, h ∉ C → ∀ hne : h₀ ≠ h,
    ((s.hm (findPair h₀ h hne)).mulSlots (mpGMWMulId κ w .input)).shares.isSome = true →
      inShift s' sF' w h = inShift s sF w h
  wc0Mono : ∀ w op, (s.st.party h₀).wireCmd w = some op → (s'.st.party h₀).wireCmd w = some op
  started0Mono : ∀ w, (s.st.party h₀).started w = true → (s'.st.party h₀).started w = true
  sc0Mono : ∀ w, (s.st.party h₀).shareCommitted w = true → (s'.st.party h₀).shareCommitted w = true
  ready0Mono : ∀ w, (s.st.party h₀).ready w = true → (s'.st.party h₀).ready w = true
  ready0Jump : ∀ w, (s.st.party h₀).ready w = false → (s'.st.party h₀).ready w = true →
    realReadyShare0 κ h₀ s' sF' w = realShare0 κ c C h₀ s sF ω w
  sacProd0Mono : ∀ w t, (s.st.party h₀).sacProdCommitted (w, t) = true →
    (s'.st.party h₀).sacProdCommitted (w, t) = true
  sacMaskEq : ∀ w t, (s.st.party h₀).sacStarted (w, t) = true →
    realSacMask0 κ c h₀ s' sF' ω' w t = realSacMask0 κ c h₀ s sF ω w t
  padEq : ∀ w h, h ∉ C → ∀ hne : h₀ ≠ h,
    ((s.hm (findPair h₀ h hne)).mulSlots (mpGMWMulId κ w (.pad 1))).shares.isSome = true →
      realPad0 κ c h₀ s' sF' ω' w h = realPad0 κ c h₀ s sF ω w h
  sacCoinEq : ∀ w t, (s.st.party h₀).sacCoinCommitted (w, t) = true →
    realSacCoin0 κ c h₀ s' ω' w t = realSacCoin0 κ c h₀ s ω w t
  syncMaskMatch : ∀ sk, (s.st.party h₀).syncMaskCommitted sk = true →
    realSyncLocalBit0 κ c C h₀ s' sF' ω' sk.wire sk.verifier sk.kind =
      realSyncLocalBit0 κ c C h₀ s sF ω sk.wire sk.verifier sk.kind →
    realSyncMask0 κ c C h₀ s' sF' ω' sk = realSyncMask0 κ c C h₀ s sF ω sk

section PivotStableLemmas

variable {n κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
  {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n} {ω ω' : Coins n κ c}

/-- `realReadyShare0` is preserved on every ready wire under `SubMono` and `wires` monotonicity. -/
theorem realReadyShare0_eq_of_mono (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hwm : ∀ w v, sF.wires w = some v → sF'.wires w = some v)
    {w : ℕ} (hr : (s.st.party (pivot C hH)).ready w = true) :
    realReadyShare0 κ (pivot C hH) s' sF' w = realReadyShare0 κ (pivot C hH) s sF w := by
  have hws : (sF.wires w).isSome = true := (hI.ideal.readyEq _ (pivot_notMem hH) w).symm.trans hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hws
  dsimp only [realReadyShare0]
  rw [hv, hwm w v hv]
  congr 1
  exact xorPeers_congr fun k _ => hm.mhBit_eq (hI.ready_mhShare_isSome hr k)

/-- Build `PivotStable` whenever the pivot's party state, aux tables, `pub`, and `ω` are unchanged
(and `sF.wires` / `inVal0` / `inShift` are preserved). -/
theorem PivotStable.of_same_pivot (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    (hp0 : s'.st.party (pivot C hH) = s.st.party (pivot C hH))
    (hpub : s'.st.pub = s.st.pub)
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwm : ∀ w v, sF.wires w = some v → sF'.wires w = some v)
    (hiv : ∀ w, (s.st.party (pivot C hH)).started w = true →
      (s.st.party (pivot C hH)).wireCmd w = some (.input (pivot C hH)) →
      sF'.inputVal w (pivot C hH) = sF.inputVal w (pivot C hH))
    (his : ∀ w h, h ∉ C → ∀ hne : pivot C hH ≠ h,
      ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).shares.isSome = true →
      inShift s' sF' w h = inShift s sF w h)
    (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF' ω ω :=
  { sub := hm, wiresMono := hwm, inVal0Mono := hiv, inShiftEq := his
    wc0Mono := fun _ _ h => by rwa [hp0]
    started0Mono := fun _ h => by rwa [hp0]
    sc0Mono := fun _ h => by rwa [hp0]
    ready0Mono := fun _ h => by rwa [hp0]
    ready0Jump := fun _ h0 h1 => by
      rw [hp0, h0] at h1
      cases h1
    sacProd0Mono := fun _ _ h => by rwa [hp0]
    sacMaskEq := fun w t hss => by
      simp only [realSacMask0, hp0, hpD]
      by_cases hd : (s.st.party (pivot C hH)).sacDOpened (w, t) = true
      · obtain ⟨hst, _, w₁, w₂, hwc⟩ := hI.pwf0.sacStartedWF w t hss
        have hr1 := hI.pwf0.startedDeps w _ hst hwc w₁ (by simp [AuthGMWWireOp.deps])
        simp only [hd, ↓reduceIte, hwc, realReadyShare0_eq_of_mono hI hm hwm hr1]
      · simp [hd]
    padEq := fun w h _ _ _ => by
      dsimp only [realPad0]
      rw [hp0, hpO]
      split_ifs with hos
      · have hr := hI.pwf0.openStartedWF w h (hI.pwf0.openSentWF w h hos).1
        rw [realReadyShare0_eq_of_mono hI hm hwm hr]
      · rfl
      · rfl
    sacCoinEq := fun w t _ => by simp only [realSacCoin0, hp0]
    syncMaskMatch := fun sk _ hloc => by simp only [realSyncMask0, hp0, hpub, hloc] }

/-- `realReadyShare0` stability. -/
theorem PivotStable.readyShare0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w : ℕ} (hr : (s.st.party (pivot C hH)).ready w = true) :
    realReadyShare0 κ (pivot C hH) s' sF' w = realReadyShare0 κ (pivot C hH) s sF w :=
  realReadyShare0_eq_of_mono hI hS.sub hS.wiresMono hr

/-- `realMulInputBit0` stability on any input slot of a `MulSpec` requested by the pivot. -/
private theorem PivotStable.mulInput0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hr0 : edgeParty e r0 = pivot C hH) {mId : ℕ} {sp : MulSpec}
    (hreq : ((s.hm e).mulSlots mId).req r0 = some sp) :
    realMulInputBit0 κ c (pivot C hH) s' sF' ω' (if r0 = 0 then sp.idA else sp.idB) =
      realMulInputBit0 κ c (pivot C hH) s sF ω (if r0 = 0 then sp.idA else sp.idB) := by
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
  rw [← henc, hI.occ.mulReq e r0 (hr0.symm ▸ pivot_notMem hH) _ _ hib, hr0] at hreq
  set w := (decodeMulId κ mId).1
  cases hm : (decodeMulId κ mId).2 with
  | input | pad _ =>
    rw [hm] at hreq
    dsimp only [honMulReq] at hreq
    split_ifs at hreq
    all_goals
      cases hreq
      fin_cases r0 <;> rfl
  | ab | ba =>
    rw [hm] at hreq
    dsimp only [honMulReq] at hreq
    split_ifs at hreq with hst
    split at hreq
    · rename_i w₁ w₂ hwc
      cases hreq
      have h1 := hI.pwf0.startedDeps w _ hst hwc w₁ (by simp [AuthGMWWireOp.deps])
      have h2 := hI.pwf0.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
      fin_cases r0 <;>
        simp [mpGMWSpecAB, mpGMWSpecBA, realMulInputBit0,
          decodePairSlot_encode (sl := .share) trivial, hS.readyShare0_eq hI h1,
          hS.readyShare0_eq hI h2]
    · cases hreq
  | sacAY t | sacYA t =>
    rw [hm] at hreq hib
    dsimp only [honMulReq] at hreq
    split_ifs at hreq with hss
    split at hreq
    · rename_i _ w₂ hwc
      cases hreq
      have hst := (hI.pwf0.sacStartedWF w t hss).1
      have h2 := hI.pwf0.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
      fin_cases r0 <;>
        simp [mpGMWSpecSacAY, mpGMWSpecSacYA, realMulInputBit0,
          decodePairSlot_encode (sl := .share) trivial,
          decodePairSlot_encode (sl := .sacMask t) hib,
          hS.readyShare0_eq hI h2, hS.sacMaskEq w t hss]
    · cases hreq

/-- `realMulShares` stability on every already-computed session of an edge incident to `h₀`. -/
theorem PivotStable.mulShares_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hr0 : edgeParty e r0 = pivot C hH) {mId : ℕ} {uv : Bool × Bool}
    (huv : ((s.hm e).mulSlots mId).shares = some uv) :
    realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s'.hm e).mulSlots mId) uv =
      realMulShares κ c C (pivot C hH) s sF ω e r0 mId ((s.hm e).mulSlots mId) uv := by
  obtain ⟨sp, a, b, hq0, hq1, ha, hb, _⟩ := hI.hm.sharesSound e mId uv huv
  have hreq : ((s.hm e).mulSlots mId).req r0 = some sp := by fin_cases r0 <;> assumption
  have hreq' := hS.sub.hmReq e mId r0 sp hreq
  have hpk : (((s'.hm e).hcomAnd.hcom.bank (1 - r0)).bits
        (if r0 = 0 then sp.idB else sp.idA)).getD false =
      (((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits
        (if r0 = 0 then sp.idB else sp.idA)).getD false := by
    fin_cases r0
    · simp [hb, hS.sub.hmBits e 1 sp.idB b hb]
    · simp [ha, hS.sub.hmBits e 0 sp.idA a ha]
  have hin0 := hS.mulInput0_eq hI hr0 hreq
  dsimp only [realMulShares]
  rw [hreq, hreq']
  dsimp only
  rw [hin0, hpk]
  by_cases hkC : edgeParty e (1 - r0) ∈ C
  · simp [hkC]
  · simp only [hkC, not_false_eq_true, ↓reduceIte]
    obtain ⟨hne, hfp, _⟩ := findPair_edgeParty hr0
    have henc := (decodeMulId_spec κ mId).2
    have hsh : ∀ mid, (decodeMulId κ mId).2 = mid →
        ((s.hm (findPair (pivot C hH) (edgeParty e (1 - r0)) hne)).mulSlots
          (mpGMWMulId κ (decodeMulId κ mId).1 mid)).shares.isSome = true := fun mid hd => by
      rw [hfp, ← hd, henc, huv]
      rfl
    cases hd : (decodeMulId κ mId).2 with
    | input => rw [hS.inShiftEq _ _ hkC hne (hsh _ hd)]
    | pad r =>
      by_cases hr1 : r = 1
      · subst hr1
        simp [hS.padEq _ _ hkC hne (hsh _ hd)]
      · simp [hr1]
    | ab | ba | sacAY _ | sacYA _ => rfl

/-- `realEdgeMulShare0` stability on every already-computed session. -/
theorem PivotStable.edgeMulShare0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hr0 : edgeParty e r0 = pivot C hH) {mId : ℕ}
    (hsh : ((s.hm e).mulSlots mId).shares.isSome = true) :
    realEdgeMulShare0 κ c C (pivot C hH) s' sF' ω' e r0 mId =
      realEdgeMulShare0 κ c C (pivot C hH) s sF ω e r0 mId := by
  obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp hsh
  dsimp only [realEdgeMulShare0]
  rw [huv, hS.sub.hmShares e mId uv huv]
  dsimp only
  rw [hS.mulShares_eq hI hr0 huv]

/-- `realMulShare0` stability on every already-delivered session. -/
theorem PivotStable.mulShare0_eq_of_deliv (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {k : Fin n} (hne : pivot C hH ≠ k) {mId : ℕ}
    (hd : ((s.hm (findPair (pivot C hH) k hne)).mulSlots mId).delivered
      (pairRoleOf (pivot C hH) k) = true) :
    realMulShare0 κ c C (pivot C hH) s' sF' ω' hne mId =
      realMulShare0 κ c C (pivot C hH) s sF ω hne mId := by
  obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _ hd
  exact hS.edgeMulShare0_eq hI (edgeParty_findPair_self hne) (by simp [huv])

/-- `realLocAnd0` stability on every started wire. -/
theorem PivotStable.locAnd0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w : ℕ} (hst : (s.st.party (pivot C hH)).started w = true) :
    realLocAnd0 κ (pivot C hH) s' sF' w = realLocAnd0 κ (pivot C hH) s sF w := by
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp
    (hI.ideal.wireCmdStarted _ (pivot_notMem hH) w hst).2
  dsimp only [realLocAnd0]
  rw [ite_eq_left (hS.started0Mono w hst), ite_eq_left hst, hS.wc0Mono w op hop, hop]
  rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;> try rfl
  have h1 := hI.pwf0.startedDeps w _ hst hop w₁ (by simp [AuthGMWWireOp.deps])
  have h2 := hI.pwf0.startedDeps w _ hst hop w₂ (by simp [AuthGMWWireOp.deps])
  simp only [hS.readyShare0_eq hI h1, hS.readyShare0_eq hI h2]

/-- `realCross0` stability on every `shareCommitted` wire. -/
theorem PivotStable.cross0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w : ℕ} (hsc : (s.st.party (pivot C hH)).shareCommitted w = true)
    (k : Fin n) :
    realCross0 κ c C (pivot C hH) s' sF' ω' w k = realCross0 κ c C (pivot C hH) s sF ω w k := by
  have hst := hI.pwf0.shareComStarted w hsc
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp
    (hI.ideal.wireCmdStarted _ (pivot_notMem hH) w hst).2
  dsimp only [realCross0]
  rw [ite_eq_left (hS.sc0Mono w hsc), ite_eq_left hsc, hS.wc0Mono w op hop, hop]
  rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;> try rfl
  by_cases hne : pivot C hH ≠ k
  · obtain ⟨d1, d2⟩ := hI.occ.andDeliv _ (pivot_notMem hH) w w₁ w₂ hsc hop k hne
    simp only [dite_eq_left hne, hS.mulShare0_eq_of_deliv hI hne d1,
      hS.mulShare0_eq_of_deliv hI hne d2]
  · simp [hne]

/-- `realSacProd0` stability on every `sacProdCommitted` round. -/
theorem PivotStable.sacProd0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w t : ℕ}
    (hsp : (s.st.party (pivot C hH)).sacProdCommitted (w, t) = true) :
    realSacProd0 κ c C (pivot C hH) s' sF' ω' w t =
      realSacProd0 κ c C (pivot C hH) s sF ω w t := by
  have hss := hI.pwf0.sacProdWF w t hsp
  obtain ⟨hst, _, w₁, w₂, hwc⟩ := hI.pwf0.sacStartedWF w t hss
  have hr2 := hI.pwf0.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
  dsimp only [realSacProd0]
  rw [ite_eq_left (hS.sacProd0Mono w t hsp), ite_eq_left hsp, hS.wc0Mono w _ hwc, hwc]
  dsimp only
  rw [hS.sacMaskEq w t hss, hS.readyShare0_eq hI hr2]
  congr 1
  refine xorPeers_congr fun k hk => ?_
  obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv _ (pivot_notMem hH) w t hsp k hk.symm
  simp only [dite_eq_left hk.symm, hS.mulShare0_eq_of_deliv hI hk.symm d1,
    hS.mulShare0_eq_of_deliv hI hk.symm d2]

/-- `realShare0` stability on every `shareCommitted` wire. -/
theorem PivotStable.share0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w : ℕ} (hsc : (s.st.party (pivot C hH)).shareCommitted w = true) :
    realShare0 κ c C (pivot C hH) s' sF' ω' w = realShare0 κ c C (pivot C hH) s sF ω w := by
  cases hr : (s.st.party (pivot C hH)).ready w
  · cases hr' : (s'.st.party (pivot C hH)).ready w
    · have hst := hI.pwf0.shareComStarted w hsc
      obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp
        (hI.ideal.wireCmdStarted (pivot C hH) (pivot_notMem hH) w hst).2
      dsimp only [realShare0]
      simp only [hr, hr', Bool.false_eq_true, ↓reduceIte, hsc, hS.sc0Mono w hsc,
        hS.wc0Mono w op hop, hop]
      cases op with
      | input owner =>
        by_cases hio : pivot C hH = owner
        · subst hio
          dsimp only
          simp only [↓reduceDIte, hS.inVal0Mono w hst hop]
          congr 1
          refine xorPeers_congr fun k hk => ?_
          have hd := hI.occ.inOwnerDeliv (pivot C hH) (pivot_notMem hH) w hsc hop k hk.symm
          simp only [dite_eq_left hk.symm, hS.mulShare0_eq_of_deliv hI hk.symm hd]
        · have hd := hI.occ.inOtherDeliv (pivot C hH) (pivot_notMem hH) w owner hsc hop hio
          simp only [dite_eq_right hio, hS.mulShare0_eq_of_deliv hI hio hd]
      | gate g =>
        cases g with
        | const _ => rfl
        | not w₁ =>
          have h1 := hI.pwf0.startedDeps w _ hst hop w₁ (by simp [AuthGMWWireOp.deps])
          simp [mpGMWLocalShare, hS.readyShare0_eq hI h1]
        | xor w₁ w₂ =>
          have h1 := hI.pwf0.startedDeps w _ hst hop w₁ (by simp [AuthGMWWireOp.deps])
          have h2 := hI.pwf0.startedDeps w _ hst hop w₂ (by simp [AuthGMWWireOp.deps])
          simp [mpGMWLocalShare, hS.readyShare0_eq hI h1, hS.readyShare0_eq hI h2]
        | and _ _ =>
          dsimp only
          rw [hS.locAnd0_eq hI hst]
          congr 1
          exact xorPeers_congr fun k _ => hS.cross0_eq hI hsc k
    · change (if (s'.st.party (pivot C hH)).ready w then _ else _) = _
      rw [ite_eq_left hr']
      exact hS.ready0Jump w hr hr'
  · simp only [realShare0, hr, hS.ready0Mono w hr, ↓reduceIte]
    exact hS.readyShare0_eq hI hr

/-- `realSyncLocalBit0` stability on every ready sync slot. -/
private theorem PivotStable.syncLocalBit0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {w : ℕ} (v : Fin n) {k : AuthGMWSyncKind}
    (hr : authGMWSyncSlotReady (s.st.party (pivot C hH)) w k = true) :
    realSyncLocalBit0 κ c C (pivot C hH) s' sF' ω' w v k =
      realSyncLocalBit0 κ c C (pivot C hH) s sF ω w v k := by
  cases k with
  | share => exact hS.share0_eq hI hr
  | locAnd =>
    dsimp only [authGMWSyncSlotReady] at hr
    split at hr
    · exact hS.locAnd0_eq hI hr
    · cases hr
  | cross =>
    dsimp only [authGMWSyncSlotReady] at hr
    split at hr
    · exact hS.cross0_eq hI hr v
    · cases hr
  | sacMask t =>
    dsimp only [authGMWSyncSlotReady] at hr
    split at hr
    · exact hS.sacMaskEq w t hr
    · cases hr

/-- `realSyncMask0` stability on every committed sync mask. -/
theorem PivotStable.syncMask0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {sk : AuthGMWSyncKey n}
    (hm : (s.st.party (pivot C hH)).syncMaskCommitted sk = true) :
    realSyncMask0 κ c C (pivot C hH) s' sF' ω' sk =
      realSyncMask0 κ c C (pivot C hH) s sF ω sk :=
  hS.syncMaskMatch sk hm (hS.syncLocalBit0_eq hI sk.verifier (hI.pwf0.syncMaskWF sk hm).2.2)

/-- `realMHBit0` stability on every already-committed pivot `fMultiHCom` slot. -/
theorem PivotStable.mhBit0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {id : ℕ}
    (h : ((s.mh.bank (pivot C hH)).bits id).isSome = true) :
    realMHBit0 κ c C (pivot C hH) s' sF' ω' id = realMHBit0 κ c C (pivot C hH) s sF ω id := by
  obtain ⟨hib, henc⟩ := decodeMultiSlot_spec n κ id
  rw [← henc, hI.occ.mhOcc _ (pivot_notMem hH) _ _ hib] at h
  dsimp only [realMHBit0]
  cases hd : (decodeMultiSlot n κ id).2 with
  | share =>
    rw [hd] at h
    exact hS.share0_eq hI h
  | locAnd =>
    rw [hd] at h
    exact hS.locAnd0_eq hI (Bool.and_eq_true_iff.mp h).1
  | cross p =>
    rw [hd] at h
    exact hS.cross0_eq hI (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 p
  | sacMask t =>
    rw [hd] at h
    exact hS.sacMaskEq _ t h
  | sacProd t =>
    rw [hd] at h
    exact hS.sacProd0_eq hI h
  | sacCoin t =>
    rw [hd] at h
    exact hS.sacCoinEq _ t h
  | mask v k r =>
    rw [hd] at h
    exact hS.syncMask0_eq hI h

/-- `realPairBit0` stability on every already-committed pivot pairwise slot. -/
theorem PivotStable.pairBit0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hr0 : edgeParty e r0 = pivot C hH) {id : ℕ}
    (h : (((s.hm e).hcomAnd.hcom.bank r0).bits id).isSome = true) :
    realPairBit0 κ c C (pivot C hH) s' sF' ω' e r0 id =
      realPairBit0 κ c C (pivot C hH) s sF ω e r0 id := by
  rcases decodePairSlot_cases κ id with rfl | ⟨w, sl, hib, rfl⟩
  · rfl
  · rw [hI.occ.pairOcc e r0 (hr0.symm ▸ pivot_notMem hH) w sl hib, hr0] at h
    dsimp only [realPairBit0]
    rw [decodePairSlot_encode hib]
    cases sl with
    | share => exact hS.share0_eq hI h
    | locAnd => exact hS.locAnd0_eq hI (Bool.and_eq_true_iff.mp h).1
    | cross => exact hS.cross0_eq hI (Bool.and_eq_true_iff.mp h).1 _
    | sacMask t => exact hS.sacMaskEq w t h
    | mask k r => exact hS.syncMask0_eq hI h
    | inShare | mulAB | mulBA | pad _ | sacMulAY _ | sacMulYA _ =>
      exact hS.edgeMulShare0_eq hI hr0 (hI.hm.outComShares e _ r0 h)

/-- `realPeerPairBit` stability on every already-committed non-pivot honest peer slot on `{h₀, h}`.
-/
theorem PivotStable.peerPairBit_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hr0 : edgeParty e r0 = pivot C hH) (hk : edgeParty e (1 - r0) ∉ C) {id : ℕ} (b : Bool)
    (h : (((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id).isSome = true) :
    realPeerPairBit κ c (pivot C hH) s' sF' ω' (edgeParty e (1 - r0)) id b =
      realPeerPairBit κ c (pivot C hH) s sF ω (edgeParty e (1 - r0)) id b := by
  rcases decodePairSlot_cases κ id with rfl | ⟨w, sl, hib, rfl⟩
  · rfl
  · dsimp only [realPeerPairBit]
    rw [decodePairSlot_encode hib]
    cases sl with
    | inShare =>
      rw [hI.occ.pairOcc e (1 - r0) hk w .inShare trivial] at h
      obtain ⟨hne, hfp, _⟩ := findPair_edgeParty hr0
      have hsh := hI.hm.outComShares e (mpGMWMulId κ w .input) (1 - r0) h
      dsimp only
      rw [hS.inShiftEq w _ hk hne (hfp.symm ▸ hsh)]
    | pad r =>
      by_cases hr1 : r = 1
      · subst hr1
        rw [hI.occ.pairOcc e (1 - r0) hk w (.pad 1) trivial] at h
        obtain ⟨hne, hfp, _⟩ := findPair_edgeParty hr0
        have hsh := hI.hm.outComShares e (mpGMWMulId κ w (.pad 1)) (1 - r0) h
        simp [hS.padEq w _ hk hne (hfp.symm ▸ hsh)]
      · simp [hr1]
    | _ => rfl

/-- `mkRealMH` update when `s'.mh` only changes `h₀`'s non-`bits` fields or non-pivot banks. -/
theorem PivotStable.mkRealMH_bank0_bits_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF)
    (hb0 : (s'.mh.bank (pivot C hH)).bits = (s.mh.bank (pivot C hH)).bits) :
    ((mkRealMH κ c C (pivot C hH) s' sF' ω').bank (pivot C hH)).bits =
      ((mkRealMH κ c C (pivot C hH) s sF ω).bank (pivot C hH)).bits := by
  funext id
  dsimp only [mkRealMH, liftMH]
  simp only [Function.update_self, hb0]
  cases hb : (s.mh.bank (pivot C hH)).bits id with
  | none => rfl
  | some _ => simp [hS.mhBit0_eq hI (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]

/-- `mkRealMH` is unchanged whenever `s'.mh = s.mh` and `PivotStable` holds. -/
theorem PivotStable.mkRealMH_eq_of_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) (hmh : s'.mh = s.mh) :
    mkRealMH κ c C (pivot C hH) s' sF' ω' = mkRealMH κ c C (pivot C hH) s sF ω := by
  have hb0 := hS.mkRealMH_bank0_bits_eq hI (by rw [hmh])
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hk : k = pivot C hH
  · subst hk
    refine MultiHComBank.ext ?_ hb0 ?_ ?_ ?_ ?_ <;> simp [mkRealMH, liftMH, hmh]
  · simp [mkRealMH, liftMH, Function.update_of_ne hk, hmh]

/-- `mkRealMH` after `mhSetOpened` on any party `k`. -/
theorem PivotStable.mkRealMH_setOpened (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) (k : Fin n) (ids : List ℕ) (v : Bool)
    (hmh : s'.mh = mhSetOpened s.mh k ids v) :
    mkRealMH κ c C (pivot C hH) s' sF' ω' =
      mhSetOpened (mkRealMH κ c C (pivot C hH) s sF ω) k ids v := by
  have hb0 := hS.mkRealMH_bank0_bits_eq hI (by rw [hmh, mhSetOpened_bits])
  refine MultiHComState.ext (funext fun j => ?_)
  by_cases hj : j = pivot C hH
  · subst hj
    refine MultiHComBank.ext ?_ (by rw [hb0, mhSetOpened_bits]) ?_ ?_ ?_ ?_ <;>
      (by_cases hk : pivot C hH = k <;> simp [mkRealMH, liftMH, mhSetOpened, hmh, hk])
  · by_cases hjk : j = k
    · subst hjk
      simp [mkRealMH, liftMH, mhSetOpened, hmh, hj]
    · simp [mkRealMH, liftMH, mhSetOpened, hmh, hj, hjk]

/-- `mkRealMH` after changing only a non-pivot bank `k ≠ h₀`. -/
theorem PivotStable.mkRealMH_upd_other (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {k : Fin n} (hk : k ≠ pivot C hH) (bk' : MultiHComBank n)
    (hmh : s'.mh = { bank := Function.update s.mh.bank k bk' }) :
    mkRealMH κ c C (pivot C hH) s' sF' ω' =
      { bank := Function.update (mkRealMH κ c C (pivot C hH) s sF ω).bank k bk' } := by
  have hb0 := hS.mkRealMH_bank0_bits_eq hI (by simp [hmh, Function.update_of_ne hk.symm])
  refine MultiHComState.ext (funext fun j => ?_)
  by_cases hj : j = pivot C hH
  · subst hj
    refine MultiHComBank.ext ?_ (by simpa [Function.update_of_ne hk.symm] using hb0) ?_ ?_ ?_ ?_ <;>
      simp [mkRealMH, liftMH, hmh, Function.update_of_ne hk.symm]
  · by_cases hjk : j = k
    · subst hjk
      simp [mkRealMH, liftMH, hmh, hk]
    · simp [mkRealMH, liftMH, hmh, hj, hjk]

/-- Reconstructing an unchanged pivot pairwise-bank slot at `(s', sF', ω')` matches `mkRealHMEdge`
at `(s, sF, ω)`. -/
theorem PivotStable.map_pairBit0_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0) (id : ℕ) :
    (((s.hm e).hcomAnd.hcom.bank r0).bits id).map
        (fun _ => realPairBit0 κ c C (pivot C hH) s' sF' ω' e r0 id) =
      ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank r0).bits id := by
  simp only [mkRealHMEdge, liftEdge, hpi, ↓reduceIte]
  cases hb : ((s.hm e).hcomAnd.hcom.bank r0).bits id with
  | none => rfl
  | some _ =>
    simp [hS.pairBit0_eq hI (pairEmb_of_pairIndex_eq_some hpi)
      (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]

/-- Reconstructing an unchanged peer pairwise-bank slot at `(s', sF', ω')` matches `mkRealHMEdge`
at `(s, sF, ω)`. -/
theorem PivotStable.map_peerPairBit_eq
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0) (id : ℕ) :
    (if edgeParty e (1 - r0) ∈ C then ((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id
     else (((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id).map
       (realPeerPairBit κ c (pivot C hH) s' sF' ω' (edgeParty e (1 - r0)) id)) =
      ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank (1 - r0)).bits id := by
  have hne : (1 - r0 : Fin 2) ≠ r0 := by fin_cases r0 <;> decide
  simp only [mkRealHMEdge, liftEdge, hpi, hne, ↓reduceIte]
  by_cases hkC : edgeParty e (1 - r0) ∈ C
  · simp [hkC]
  · simp only [hkC, ↓reduceIte]
    cases hb : ((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id with
    | none => rfl
    | some b =>
      simp [hS.peerPairBit_eq hI (pairEmb_of_pairIndex_eq_some hpi) hkC b
        (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]

/-- `mkRealHMEdge` is unchanged at `e` whenever `s'.hm e = s.hm e` and `PivotStable` holds. -/
theorem PivotStable.mkRealHMEdge_eq_of_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} (he : s'.hm e = s.hm e) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e = mkRealHMEdge κ c C (pivot C hH) s sF ω e := by
  dsimp only [mkRealHMEdge, liftEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => exact he
  | some r0 =>
    have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
    refine HComMulState.ext (by simp [he]) ?_ (funext fun mId => ?_)
    · dsimp only
      refine congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) (by simp [he])
      rw [he]
      by_cases hrr : r = r0
      · subst hrr
        simp only [↓reduceIte]
        exact HComState.ext rfl
          (funext fun id => by
            simpa [mkRealHMEdge, liftEdge, hpi] using hS.map_pairBit0_eq hI hpi id)
          rfl rfl rfl rfl
      · have hro : r = 1 - r0 := by fin_cases r <;> fin_cases r0 <;> simp_all
        subst hro
        by_cases hkC : edgeParty e (1 - r0) ∈ C
        · simp [hrr, hkC]
        · simp only [hrr, hkC, ↓reduceIte]
          exact HComState.ext rfl (funext fun id => by
            simpa [mkRealHMEdge, liftEdge, hpi, hrr, hkC] using hS.map_peerPairBit_eq hI hpi id)
            rfl rfl rfl rfl
    · dsimp only
      refine MulSlot.ext (by simp [he]) ?_ (by simp [he]) (by simp [he]) (by simp [he])
      cases huv : ((s.hm e).mulSlots mId).shares with
      | none => simp [he, huv]
      | some uv =>
        have huv' : ((s'.hm e).mulSlots mId).shares = some uv := he ▸ huv
        simp only [huv', Option.map_some, hS.mulShares_eq hI hr0 huv]

/-- `mkRealHMEdge` is unchanged across all edges when `s'.hm = s.hm`. -/
theorem PivotStable.mkRealHM_eq_of_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) (hhm : s'.hm = s.hm) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' = mkRealHMEdge κ c C (pivot C hH) s sF ω :=
  funext fun e => hS.mkRealHMEdge_eq_of_eq hI (congrFun hhm e)

/-- `mkRealHMEdge` on an edge `e` after modifying `s.hm e` with identical `shares` and
pointwise-matched `bits` (covers `commit`, `openLin`, `proveAnd`, `reqMul`, `hcomAnd`, `deliverMul`,
`abortMul`, `commitMulOut`). -/
theorem PivotStable.mkRealHMEdge_of_bank_mul
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r0 : Fin 2}
    (hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0)
    {target : HComMulState}
    (hcor : (s'.hm e).corrupt = target.corrupt)
    (hand : (s'.hm e).hcomAnd.andSlots = target.hcomAnd.andSlots)
    (hbkMeta : ∀ r,
      ((s'.hm e).hcomAnd.hcom.bank r).cap = (target.hcomAnd.hcom.bank r).cap ∧
      ((s'.hm e).hcomAnd.hcom.bank r).comDelivered = (target.hcomAnd.hcom.bank r).comDelivered ∧
      ((s'.hm e).hcomAnd.hcom.bank r).opened = (target.hcomAnd.hcom.bank r).opened ∧
      ((s'.hm e).hcomAnd.hcom.bank r).openDelivered = (target.hcomAnd.hcom.bank r).openDelivered ∧
      ((s'.hm e).hcomAnd.hcom.bank r).aborted = (target.hcomAnd.hcom.bank r).aborted)
    (hbits0 : ∀ id, (((s'.hm e).hcomAnd.hcom.bank r0).bits id).map
        (fun _ => realPairBit0 κ c C (pivot C hH) s' sF' ω' e r0 id) =
      (target.hcomAnd.hcom.bank r0).bits id)
    (hbits1 : ∀ id,
      (if edgeParty e (1 - r0) ∈ C then ((s'.hm e).hcomAnd.hcom.bank (1 - r0)).bits id
       else (((s'.hm e).hcomAnd.hcom.bank (1 - r0)).bits id).map
         (realPeerPairBit κ c (pivot C hH) s' sF' ω' (edgeParty e (1 - r0)) id)) =
      (target.hcomAnd.hcom.bank (1 - r0)).bits id)
    (hmulMeta : ∀ mId,
      ((s'.hm e).mulSlots mId).req = (target.mulSlots mId).req ∧
      ((s'.hm e).mulSlots mId).outCommitted = (target.mulSlots mId).outCommitted ∧
      ((s'.hm e).mulSlots mId).delivered = (target.mulSlots mId).delivered ∧
      ((s'.hm e).mulSlots mId).aborted = (target.mulSlots mId).aborted)
    (hmulSh : ∀ mId,
      ((s'.hm e).mulSlots mId).shares = ((s.hm e).mulSlots mId).shares →
      (target.mulSlots mId).shares =
        ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).mulSlots mId).shares)
    (hmulNew : ∀ mId,
      ((s'.hm e).mulSlots mId).shares ≠ ((s.hm e).mulSlots mId).shares →
      (((s'.hm e).mulSlots mId).shares.map
        (realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s'.hm e).mulSlots mId))) =
        (target.mulSlots mId).shares) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e = target := by
  have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
  dsimp only [mkRealHMEdge, liftEdge]
  rw [hpi]
  refine HComMulState.ext hcor ?_ (funext fun mId => ?_)
  · dsimp only
    refine congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) hand
    obtain ⟨hc, hcd, hop, hod, hab⟩ := hbkMeta r
    by_cases hrr : r = r0
    · subst hrr
      simp only [↓reduceIte]
      exact HComState.ext hc (funext hbits0) hcd hop hod hab
    · have hro : r = 1 - r0 := by fin_cases r <;> fin_cases r0 <;> simp_all
      subst hro
      by_cases hkC : edgeParty e (1 - r0) ∈ C <;>
        simp only [hrr, hkC, ↓reduceIte] <;>
        exact HComState.ext hc (funext fun id => by simpa [hkC] using hbits1 id) hcd hop hod hab
  · obtain ⟨hq, hoc, hd, ha⟩ := hmulMeta mId
    refine MulSlot.ext hq ?_ hoc hd ha
    by_cases hse : ((s'.hm e).mulSlots mId).shares = ((s.hm e).mulSlots mId).shares
    · rw [hmulSh mId hse]
      dsimp only [mkRealHMEdge, liftEdge]
      rw [hpi]
      dsimp only
      rw [hse]
      cases huv : ((s.hm e).mulSlots mId).shares with
      | none => rfl
      | some uv => simp [hS.mulShares_eq hI hr0 huv]
    · exact hmulNew mId hse

/-- Helper: `mkRealHMEdge` when an edge updates only bank `role` (via `fSim` in the simulation and
`fReal` in the reconstructed real edge), preserving `corrupt`, `andSlots`, the other bank, and all
`mulSlots`. -/
private theorem PivotStable.mkRealHMEdge_of_bank_upd
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} (role : Fin 2)
    (fSim fReal : HComState → HComState)
    (he :
      let eS := s.hm e
      let b := eS.hcomAnd.hcom.bank
      s'.hm e = { eS with hcomAnd := { eS.hcomAnd with
        hcom := ⟨Function.update b role (fSim (b role))⟩ } })
    (hnone : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = none →
      fSim ((s.hm e).hcomAnd.hcom.bank role) = fReal ((s.hm e).hcomAnd.hcom.bank role))
    (hmeta : ∀ bS bR : HComState, bS.cap = bR.cap → bS.comDelivered = bR.comDelivered →
      bS.opened = bR.opened → bS.openDelivered = bR.openDelivered → bS.aborted = bR.aborted →
      (fSim bS).cap = (fReal bR).cap ∧ (fSim bS).comDelivered = (fReal bR).comDelivered ∧
      (fSim bS).opened = (fReal bR).opened ∧ (fSim bS).openDelivered = (fReal bR).openDelivered ∧
      (fSim bS).aborted = (fReal bR).aborted)
    (hbits0 : ∀ r0, pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0 →
      r0 = role → ∀ id, ((fSim ((s.hm e).hcomAnd.hcom.bank role)).bits id).map
          (fun _ => realPairBit0 κ c C (pivot C hH) s' sF' ω' e role id) =
        (fReal ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank role)).bits id)
    (hbits1 : ∀ r0, pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0 →
      1 - r0 = role → ∀ id,
        (if edgeParty e role ∈ C then (fSim ((s.hm e).hcomAnd.hcom.bank role)).bits id
         else ((fSim ((s.hm e).hcomAnd.hcom.bank role)).bits id).map
           (realPeerPairBit κ c (pivot C hH) s' sF' ω' (edgeParty e role) id)) =
        (fReal ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank role)).bits id) :
    let eR := mkRealHMEdge κ c C (pivot C hH) s sF ω e
    let bR := eR.hcomAnd.hcom.bank
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e = { eR with hcomAnd := { eR.hcomAnd with
      hcom := ⟨Function.update bR role (fReal (bR role))⟩ } } := by
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => simp [mkRealHMEdge, liftEdge, hpi, he, hnone hpi]
  | some r0 =>
    refine hS.mkRealHMEdge_of_bank_mul hI hpi (by simp [he, mkRealHMEdge, liftEdge, hpi])
      (by simp [he, mkRealHMEdge, liftEdge, hpi]) (fun r => ?_) (fun id => ?_) (fun id => ?_)
      (fun _ => by simp [he, mkRealHMEdge, liftEdge, hpi]) (fun _ _ => rfl)
      (fun _ hne => absurd (by simp [he]) hne)
    · obtain ⟨hc, hcd, hop, hod, hab, _⟩ :=
        (mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e).2.2.2.1 r
      by_cases h : r = role
      · subst h
        simpa [he] using hmeta _ _ hc.symm hcd.symm hop.symm hod.symm hab.symm
      · simp [he, h, hc, hcd, hop, hod, hab]
    · by_cases h : r0 = role
      · subst h
        simpa [he] using hbits0 r0 hpi rfl id
      · simp only [he, Function.update_of_ne h]
        exact hS.map_pairBit0_eq hI hpi id
    · by_cases h : 1 - r0 = role
      · simpa [he, h] using hbits1 r0 hpi h id
      · simp only [he, Function.update_of_ne h]
        exact hS.map_peerPairBit_eq hI hpi id

/-- Helper: `mkRealHMEdge` after `hmSetOpened` on a single edge `e`. -/
theorem PivotStable.mkRealHMEdge_setOpened (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} (role : Fin 2) (ids : List ℕ) (v : Bool)
    (he : s'.hm e = hmSetOpened (s.hm e) role ids v) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e =
      hmSetOpened (mkRealHMEdge κ c C (pivot C hH) s sF ω e) role ids v :=
  hS.mkRealHMEdge_of_bank_upd hI role
    (fun bk => { bk with opened := Function.update bk.opened ids (some v) })
    (fun bk => { bk with opened := Function.update bk.opened ids (some v) })
    he (fun _ => rfl) (fun _ _ hc hcd hop hod hab => by simp [hc, hcd, hop, hod, hab])
    (fun r0 hpi h id => by
      subst h
      exact hS.map_pairBit0_eq hI hpi id)
    (fun r0 hpi h id => by
      simpa [h] using hS.map_peerPairBit_eq hI hpi id)

/-- Helper: `mkRealHMEdge` after `setBankBit` on a fresh slot of `role` (for either `role = r0` or
`role = 1 - r0`). -/
theorem PivotStable.mkRealHMEdge_setBankBit (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {role : Fin 2} {id : ℕ} {bSim bReal : Bool}
    (he : s'.hm e = (s.hm e).setBankBit role id bSim)
    (hval : ∀ r0, pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0 →
      (role = r0 → realPairBit0 κ c C (pivot C hH) s' sF' ω' e r0 id = bReal) ∧
      (role ≠ r0 → (if edgeParty e (1 - r0) ∈ C then bSim
        else realPeerPairBit κ c (pivot C hH) s' sF' ω' (edgeParty e (1 - r0)) id bSim) = bReal))
    (hvalNone : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = none →
      bSim = bReal) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e =
      (mkRealHMEdge κ c C (pivot C hH) s sF ω e).setBankBit role id bReal := by
  refine hS.mkRealHMEdge_of_bank_upd hI role
    (fun bk => { bk with bits := Function.update bk.bits id (some bSim) })
    (fun bk => { bk with bits := Function.update bk.bits id (some bReal) })
    he (fun h => by simp [hvalNone h])
    (fun _ _ hc hcd hop hod hab => by simp [hc, hcd, hop, hod, hab])
    (fun r0 hpi hrr id' => ?_) (fun r0 hpi hrr id' => ?_)
  · by_cases hid : id' = id
    · subst hid
      subst hrr
      simp [(hval r0 hpi).1 rfl]
    · subst hrr
      simp only [Function.update_of_ne hid]
      exact hS.map_pairBit0_eq hI hpi id'
  · by_cases hid : id' = id
    · subst hid
      have hne : role ≠ r0 := hrr ▸ (by fin_cases r0 <;> decide)
      by_cases hkC : edgeParty e (1 - r0) ∈ C <;>
        simpa [← hrr, hkC] using (hval r0 hpi).2 hne
    · simp only [Function.update_of_ne hid]
      simpa [hrr] using hS.map_peerPairBit_eq hI hpi id'

/-- Helper: `mkRealHMEdge` after `setMul` changing only non-`shares` fields of `mId`. -/
theorem PivotStable.mkRealHMEdge_setMul_meta (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {mId : ℕ} {f : MulSlot → MulSlot}
    (hfSh : ∀ sl, (f sl).shares = sl.shares)
    (hfMeta : ∀ sl₁ sl₂, sl₁.req = sl₂.req → sl₁.outCommitted = sl₂.outCommitted →
      sl₁.delivered = sl₂.delivered → sl₁.aborted = sl₂.aborted →
      (f sl₁).req = (f sl₂).req ∧ (f sl₁).outCommitted = (f sl₂).outCommitted ∧
        (f sl₁).delivered = (f sl₂).delivered ∧ (f sl₁).aborted = (f sl₂).aborted)
    (he : s'.hm e = (s.hm e).setMul mId (f ((s.hm e).mulSlots mId))) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' e =
      (mkRealHMEdge κ c C (pivot C hH) s sF ω e).setMul mId
        (f ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).mulSlots mId)) := by
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => simp [mkRealHMEdge, liftEdge, hpi, he]
  | some r0 =>
    refine hS.mkRealHMEdge_of_bank_mul hI hpi
      (by simp [he, HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
      (by simp [he, HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
      (fun r => by
        obtain ⟨_, _, _, hbm, _⟩ := mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e
        obtain ⟨hc, hcd, hop, hod, hab, _⟩ := hbm r
        simp [he, HComMulState.setMul, hc, hcd, hop, hod, hab])
      (fun id => by
        simp only [he, HComMulState.setMul]
        exact hS.map_pairBit0_eq hI hpi id)
      (fun id => by
        simp only [he, HComMulState.setMul]
        exact hS.map_peerPairBit_eq hI hpi id)
      (fun m => by
        by_cases hm : m = mId
        · subst hm
          simp only [he, HComMulState.setMul, Function.update_self]
          exact hfMeta _ _ (by simp [mkRealHMEdge, liftEdge, hpi])
            (by simp [mkRealHMEdge, liftEdge, hpi]) (by simp [mkRealHMEdge, liftEdge, hpi])
            (by simp [mkRealHMEdge, liftEdge, hpi])
        · simp [he, HComMulState.setMul, Function.update_of_ne hm, mkRealHMEdge, liftEdge, hpi])
      (fun m _ => by
        by_cases hm : m = mId
        · subst hm
          simp [HComMulState.setMul, hfSh]
        · simp [HComMulState.setMul, Function.update_of_ne hm])
      (fun m hne => absurd (by
        by_cases hm : m = mId
        · subst hm
          simp [he, HComMulState.setMul, hfSh]
        · simp [he, HComMulState.setMul, Function.update_of_ne hm]) hne)

/-- All seven reconstructed pivot-value functions are globally equal when `h₀`'s active flags are
unchanged (using `PartyWF` to show inactive entries are `false` on both sides). -/
theorem PivotStable.pivot_vals_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF)
    (hst : (s'.st.party (pivot C hH)).started = (s.st.party (pivot C hH)).started)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted = (s.st.party (pivot C hH)).shareCommitted)
    (hrd : ∀ w, (s.st.party (pivot C hH)).shareCommitted w = false →
      (s'.st.party (pivot C hH)).ready w = false)
    (hss : (s'.st.party (pivot C hH)).sacStarted = (s.st.party (pivot C hH)).sacStarted)
    (hdo : ∀ w t, (s.st.party (pivot C hH)).sacStarted (w, t) = false →
      (s'.st.party (pivot C hH)).sacDOpened (w, t) = false)
    (hsp : (s'.st.party (pivot C hH)).sacProdCommitted =
      (s.st.party (pivot C hH)).sacProdCommitted)
    (hcc : (s'.st.party (pivot C hH)).sacCoinCommitted =
      (s.st.party (pivot C hH)).sacCoinCommitted)
    (hco : ∀ w t, (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = false →
      (s'.st.party (pivot C hH)).sacCoinOpened (w, t) = false)
    (hsm : (s'.st.party (pivot C hH)).syncMaskCommitted =
      (s.st.party (pivot C hH)).syncMaskCommitted) :
    let h₀ := pivot C hH
    realShare0 κ c C h₀ s' sF' ω' = realShare0 κ c C h₀ s sF ω ∧
    realLocAnd0 κ h₀ s' sF' = realLocAnd0 κ h₀ s sF ∧
    (fun wk : ℕ × Fin n => realCross0 κ c C h₀ s' sF' ω' wk.1 wk.2) =
      (fun wk => realCross0 κ c C h₀ s sF ω wk.1 wk.2) ∧
    realSyncMask0 κ c C h₀ s' sF' ω' = realSyncMask0 κ c C h₀ s sF ω ∧
    (fun wt : ℕ × ℕ => realSacMask0 κ c h₀ s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacMask0 κ c h₀ s sF ω wt.1 wt.2) ∧
    (fun wt : ℕ × ℕ => realSacProd0 κ c C h₀ s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacProd0 κ c C h₀ s sF ω wt.1 wt.2) ∧
    (fun wt : ℕ × ℕ => realSacCoin0 κ c h₀ s' ω' wt.1 wt.2) =
      (fun wt => realSacCoin0 κ c h₀ s ω wt.1 wt.2) := by
  dsimp only
  refine ⟨funext fun w => ?_, funext fun w => ?_, funext fun ⟨w, k⟩ => ?_,
    funext fun sk => ?_, funext fun ⟨w, t⟩ => ?_, funext fun ⟨w, t⟩ => ?_,
    funext fun ⟨w, t⟩ => ?_⟩
  · cases h : (s.st.party (pivot C hH)).shareCommitted w
    · have hr0 : (s.st.party (pivot C hH)).ready w = false :=
        Bool.eq_false_iff.mpr fun hr => by simp [hI.pwf0.readyShareCom w hr] at h
      simp [realShare0, hsc, h, hr0, hrd w h]
    · exact hS.share0_eq hI h
  · cases h : (s.st.party (pivot C hH)).started w
    · simp [realLocAnd0, hst, h]
    · exact hS.locAnd0_eq hI h
  · cases h : (s.st.party (pivot C hH)).shareCommitted w
    · simp [realCross0, hsc, h]
    · exact hS.cross0_eq hI h k
  · cases h : (s.st.party (pivot C hH)).syncMaskCommitted sk
    · simp [realSyncMask0, hsm, h]
    · exact hS.syncMask0_eq hI h
  · cases h : (s.st.party (pivot C hH)).sacStarted (w, t)
    · have hd0 : (s.st.party (pivot C hH)).sacDOpened (w, t) = false :=
        Bool.eq_false_iff.mpr fun hd => by
          have := hI.pwf0.sacProdWF w t
            (hI.pwf0.sacCoinComWF w t (hI.pwf0.sacCoinOpenWF w t (hI.pwf0.sacDOpenWF w t hd))).2
          simp [this] at h
      simp [realSacMask0, hss, h, hd0, hdo w t h]
    · exact hS.sacMaskEq w t h
  · cases h : (s.st.party (pivot C hH)).sacProdCommitted (w, t)
    · simp [realSacProd0, hsp, h]
    · exact hS.sacProd0_eq hI h
  · cases h : (s.st.party (pivot C hH)).sacCoinCommitted (w, t)
    · have ho0 : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = false :=
        Bool.eq_false_iff.mpr fun ho => by simp [hI.pwf0.sacCoinOpenWF w t ho] at h
      simp [realSacCoin0, hcc, h, ho0, hco w t h]
    · exact hS.sacCoinEq w t h

/-- `mkRealParty` at `h₀` is unchanged when `s'.st.party h₀ = s.st.party h₀` and `sF`'s `h₀`-facing
fields are unchanged. -/
theorem PivotStable.mkRealParty_pivot_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF)
    (hp0 : s'.st.party (pivot C hH) = s.st.party (pivot C hH))
    (hwc : ∀ w, sF'.wireCmd w (pivot C hH) = sF.wireCmd w (pivot C hH))
    (hiv : ∀ w, sF'.inputVal w (pivot C hH) = sF.inputVal w (pivot C hH))
    (hov : ∀ w r, sF'.openVote w r (pivot C hH) = sF.openVote w r (pivot C hH))
    (hop : ∀ w, (if sF'.opened w (pivot C hH) then sF'.wires w else none) =
      (if sF.opened w (pivot C hH) then sF.wires w else none)) :
    mkRealParty κ c C (pivot C hH) s' sF' ω' (pivot C hH) =
      mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hS.pivot_vals_eq hI
    (by rw [hp0]) (by rw [hp0])
    (fun w h => by
      rw [hp0]
      exact Bool.eq_false_iff.mpr fun hr => by simp [hI.pwf0.readyShareCom w hr] at h)
    (by rw [hp0])
    (fun w t h => by
      rw [hp0]
      exact Bool.eq_false_iff.mpr fun hd => by
        have := hI.pwf0.sacProdWF w t
          (hI.pwf0.sacCoinComWF w t (hI.pwf0.sacCoinOpenWF w t (hI.pwf0.sacDOpenWF w t hd))).2
        simp [this] at h)
    (by rw [hp0]) (by rw [hp0])
    (fun w t h => by
      rw [hp0]
      exact Bool.eq_false_iff.mpr fun ho => by simp [hI.pwf0.sacCoinOpenWF w t ho] at h)
    (by rw [hp0])
  dsimp only [mkRealParty]
  simp only [pivot_notMem hH, ↓reduceIte, hp0, v1, v2, v3, v4, v5, v6, v7,
    funext hwc, funext hiv, show (fun wr : ℕ × Fin n => sF'.openVote wr.1 wr.2 (pivot C hH)) =
      (fun wr => sF.openVote wr.1 wr.2 (pivot C hH)) from funext fun ⟨w, r⟩ => hov w r,
    funext hop]

/-- `mkRealParty` is unchanged for all parties when `s'.st.party = s.st.party` and `sF' = sF`. -/
theorem PivotStable.mkRealParty_eq_of_eq (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hI : Inv κ c C hH s sF) (hp : s'.st.party = s.st.party) :
    mkRealParty κ c C (pivot C hH) s' sF ω' = mkRealParty κ c C (pivot C hH) s sF ω := by
  funext i
  by_cases hi : i ∈ C
  · simp [mkRealParty, hi]
  · by_cases h0 : i = pivot C hH
    · subst h0
      exact hS.mkRealParty_pivot_eq hI (congrFun hp _) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl)
    · simp [mkRealParty, hi, h0, hp]

end PivotStableLemmas

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
