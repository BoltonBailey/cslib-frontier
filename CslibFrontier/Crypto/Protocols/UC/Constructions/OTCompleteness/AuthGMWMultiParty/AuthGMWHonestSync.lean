/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestDefs
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSyncExec

/-!
# Six-Pair Honest Sync Runner for `authGMWProtocol 3 cap`

Proves `runs_envHonestSync6`, executing all six ordered-pair `(κ + 1)`-round cross-functionality
sync schedules (`envHonestSync6 κ k w`) for honest parties (`C = ∅`) and establishing `SyncEffect`.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envHonestSync6`: six-pair honest sync runner yielding
  `SyncEffect k w st st' sub sub'`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

private structure SyncPre {cap : ℕ → ℕ} {κ : ℕ} (k : AuthGMWSyncKind) (w : ℕ)
    (bit : Fin 3 → Fin 3 → Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  hw : w < cap κ
  hk : k.inBounds κ
  hready : ∀ s, authGMWSyncSlotReady (st.party s) w k = true
  hloc : ∀ s v, s ≠ v → authGMWSyncLocalBit (st.party s) w v k = bit s v
  hnc : ∀ s v r, s ≠ v → r < κ + 1 → (st.party s).syncMaskCommitted ⟨s, v, k, w, r⟩ = false
  hch : ∀ s v r, s ≠ v → r < κ + 1 → st.pub.syncChallenge ⟨s, v, k, w, r⟩ = none
  hrsp : ∀ s v r, s ≠ v → r < κ + 1 → st.pub.syncResponse ⟨s, v, k, w, r⟩ = none
  hver : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, k, w, r⟩ = false
  hmData : ∀ s v, s ≠ v →
    ((mhSt sub).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some (bit s v)
  hpData : ∀ s v, s ≠ v → ((pairSt sub (edge3 s v)).hcomAnd.hcom.bank (pairRoleOf s v)).bits
    (mpGMWPairSlot κ w k.pairSlot) = some (bit s v)
  hmMask : ∀ s v r, s ≠ v → r < κ + 1 →
    ((mhSt sub).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none
  hpMask : ∀ s v r, s ≠ v → r < κ + 1 →
    ((pairSt sub (edge3 s v)).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w (.mask k r)) = none

private structure SyncAccInv {cap : ℕ → ℕ} {κ : ℕ} (done : List (Fin 3 × Fin 3))
    (k : AuthGMWSyncKind) (w : ℕ) (st st1 : AuthGMWHybridState 3)
    (sub sub1 : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub1
  party : ∃ M B V : Fin 3 → AuthGMWSyncKey 3 → Bool, ∀ i, st1.party i =
    { st.party i with syncMaskCommitted := M i, syncMaskBit := B i, syncVerified := V i }
  verified : ∀ s v r, (s, v) ∈ done → r < κ + 1 →
    (st1.party v).syncVerified ⟨s, v, k, w, r⟩ = true
  maskOther : ∀ i (sk : AuthGMWSyncKey 3),
    (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
    (st1.party i).syncMaskCommitted sk = (st.party i).syncMaskCommitted sk
  verOther : ∀ i (sk : AuthGMWSyncKey 3),
    (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
    (st1.party i).syncVerified sk = (st.party i).syncVerified sk
  chOther : ∀ sk : AuthGMWSyncKey 3,
    (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
    st1.pub.syncChallenge sk = st.pub.syncChallenge sk
  respOther : ∀ sk : AuthGMWSyncKey 3,
    (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
    st1.pub.syncResponse sk = st.pub.syncResponse sk
  mhBits : ∀ i slot,
    (∀ v r, (i, v) ∈ done → r < κ + 1 → slot ≠ mpGMWMultiSlot 3 κ w (.mask v k r)) →
    ((mhSt sub1).bank i).bits slot = ((mhSt sub).bank i).bits slot
  mhComDel : ∀ i x, ((mhSt sub).bank i).comDelivered x = true →
    ((mhSt sub1).bank i).comDelivered x = true
  mhOpened : ∀ i ids val,
    (∀ (v' : Fin 3) r ch, r < κ + 1 → ids ≠ mpGMWSyncCheckIds κ w v' k r ch) →
    ((mhSt sub).bank i).opened ids = some val → ((mhSt sub1).bank i).opened ids = some val
  mhOpenDel : ∀ i x, ((mhSt sub).bank i).openDelivered x = true →
    ((mhSt sub1).bank i).openDelivered x = true
  pBits : ∀ e role slot,
    (∀ s' v', s' ≠ v' → (s', v') ∈ done → edge3 s' v' = e → pairRoleOf s' v' = role →
      ∀ r < κ + 1, slot ≠ mpGMWPairSlot κ w (.mask k r)) →
    ((pairSt sub1 e).hcomAnd.hcom.bank role).bits slot =
      ((pairSt sub e).hcomAnd.hcom.bank role).bits slot
  pComDel : ∀ e role x, ((pairSt sub e).hcomAnd.hcom.bank role).comDelivered x = true →
    ((pairSt sub1 e).hcomAnd.hcom.bank role).comDelivered x = true
  pOpened : ∀ e role ids val,
    (∀ r' ch, r' < κ + 1 → ids ≠ mpGMWPairCheckIds κ w k r' ch) →
    ((pairSt sub e).hcomAnd.hcom.bank role).opened ids = some val →
    ((pairSt sub1 e).hcomAnd.hcom.bank role).opened ids = some val
  pOpenDel : ∀ e role x, ((pairSt sub e).hcomAnd.hcom.bank role).openDelivered x = true →
    ((pairSt sub1 e).hcomAnd.hcom.bank role).openDelivered x = true
  pAnd : ∀ e, (pairSt sub1 e).hcomAnd.andSlots = (pairSt sub e).hcomAnd.andSlots
  pMul : ∀ e, (pairSt sub1 e).mulSlots = (pairSt sub e).mulSlots

private theorem syncSlotReady_of_party_eq {p₁ p₀ : AuthGMWPartyState 3}
    {M B V : AuthGMWSyncKey 3 → Bool}
    (hp : p₁ = { p₀ with syncMaskCommitted := M, syncMaskBit := B, syncVerified := V })
    (w : ℕ) (k : AuthGMWSyncKind) :
    authGMWSyncSlotReady p₁ w k = authGMWSyncSlotReady p₀ w k := by
  subst hp
  cases k <;> rfl

private theorem syncLocalBit_of_party_eq {p₁ p₀ : AuthGMWPartyState 3}
    {M B V : AuthGMWSyncKey 3 → Bool}
    (hp : p₁ = { p₀ with syncMaskCommitted := M, syncMaskBit := B, syncVerified := V })
    (w : ℕ) (v : Fin 3) (k : AuthGMWSyncKind) :
    authGMWSyncLocalBit p₁ w v k = authGMWSyncLocalBit p₀ w v k := by
  subst hp
  cases k <;> rfl

private theorem syncAccInv_refl {cap : ℕ → ℕ} {κ : ℕ} (k : AuthGMWSyncKind) (w : ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) :
    SyncAccInv [] k w st st sub sub :=
  ⟨hwf,
    ⟨fun i => (st.party i).syncMaskCommitted, fun i => (st.party i).syncMaskBit,
      fun i => (st.party i).syncVerified, fun _ => rfl⟩,
    fun _ _ _ h => absurd h (List.not_mem_nil),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h,
    fun _ _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h,
    fun _ => rfl, fun _ => rfl⟩

private theorem sk_not_done_tail {done : List (Fin 3 × Fin 3)} {s v : Fin 3}
    {k : AuthGMWSyncKind} {w : ℕ} {sk : AuthGMWSyncKey 3}
    (hsk : sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) :
    sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done := by
  rcases hsk with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr fun hm => h3 (List.mem_cons_of_mem _ hm))

private theorem sk_not_here {done : List (Fin 3 × Fin 3)} {s v : Fin 3}
    {k : AuthGMWSyncKind} {w κ : ℕ} {sk : AuthGMWSyncKey 3}
    (hsk : sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) :
    ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1) := by
  intro ⟨h1, h2, h3, h4, _⟩
  rcases hsk with h1' | h2' | h3'
  · exact h1' h3
  · exact h2' h4
  · exact h3' (List.mem_cons.mpr (.inl (Prod.ext h1 h2)))

private theorem syncAccInv_party_fields_step {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w κ : ℕ)
    {st st1 st2 : AuthGMWHybridState 3} {M B V : Fin 3 → AuthGMWSyncKey 3 → Bool}
    (hp1 : ∀ i, st1.party i =
      { st.party i with syncMaskCommitted := M i, syncMaskBit := B i, syncVerified := V i })
    (hver1 : ∀ s' v' r, (s', v') ∈ done → r < κ + 1 →
      (st1.party v').syncVerified ⟨s', v', k, w, r⟩ = true)
    {mb : AuthGMWSyncKey 3 → Bool}
    (hp2 : st2.party = Function.update
      (Function.update st1.party s { st1.party s with
        syncMaskCommitted := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party s).syncMaskCommitted sk
        syncMaskBit := mb })
      v { st1.party v with
        syncVerified := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party v).syncVerified sk }) :
    (∃ M' B' V' : Fin 3 → AuthGMWSyncKey 3 → Bool, ∀ i, st2.party i =
      { st.party i with syncMaskCommitted := M' i, syncMaskBit := B' i, syncVerified := V' i }) ∧
    (∀ s' v' r, (s', v') ∈ (s, v) :: done → r < κ + 1 →
      (st2.party v').syncVerified ⟨s', v', k, w, r⟩ = true) := by
  let M' := Function.update M s fun sk =>
    if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
    then true else M s sk
  let B' := Function.update B s mb
  let V' := Function.update V v fun sk =>
    if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
    then true else V v sk
  refine ⟨⟨M', B', V', fun i => ?_⟩, fun s' v' r hmem hr => ?_⟩
  · by_cases hiv : i = v
    · simp only [hiv, hp2, hp1, Function.update_self, M', B', V', Function.update_of_ne hne.symm]
    · by_cases his : i = s
      · simp only [his, hp2, hp1, Function.update_of_ne (his ▸ hiv), Function.update_self, M', B',
          V']
      · simp only [hp2, hp1, Function.update_of_ne hiv, Function.update_of_ne his, M', B', V']
  · rw [hp2]
    rcases List.mem_cons.mp hmem with hpair | hmem'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      simp only [Function.update_self]
      rw [ite_eq_left ⟨trivial, trivial, trivial, trivial, hr⟩]
    · by_cases hv : v' = v
      · rw [hv, Function.update_self]
        by_cases hcond : s' = s ∧ v = v ∧ k = k ∧ w = w ∧ r < κ + 1
        · dsimp only
          rw [ite_eq_left hcond]
        · dsimp only
          rw [ite_eq_right hcond]
          exact hv ▸ hver1 s' v' r hmem' hr
      · by_cases hs : v' = s
        · rw [hs, Function.update_of_ne (hs ▸ hv), Function.update_self]
          exact hs ▸ hver1 s' v' r hmem' hr
        · simp only [Function.update_of_ne hv, Function.update_of_ne hs]
          exact hver1 s' v' r hmem' hr

private theorem syncAccInv_party_other_step {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (k : AuthGMWSyncKind) (w κ : ℕ)
    {st st1 st2 : AuthGMWHybridState 3}
    (hm1 : ∀ i (sk : AuthGMWSyncKey 3),
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
      (st1.party i).syncMaskCommitted sk = (st.party i).syncMaskCommitted sk)
    (hv1 : ∀ i (sk : AuthGMWSyncKey 3),
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ done) →
      (st1.party i).syncVerified sk = (st.party i).syncVerified sk)
    {mb : AuthGMWSyncKey 3 → Bool}
    (hp2 : st2.party = Function.update
      (Function.update st1.party s { st1.party s with
        syncMaskCommitted := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party s).syncMaskCommitted sk
        syncMaskBit := mb })
      v { st1.party v with
        syncVerified := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party v).syncVerified sk }) :
    (∀ i (sk : AuthGMWSyncKey 3),
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) →
      (st2.party i).syncMaskCommitted sk = (st.party i).syncMaskCommitted sk) ∧
    (∀ i (sk : AuthGMWSyncKey 3),
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) →
      (st2.party i).syncVerified sk = (st.party i).syncVerified sk) := by
  refine ⟨fun i sk hsk => ?_, fun i sk hsk => ?_⟩
  · have hsk0 := sk_not_done_tail hsk
    have hnot := sk_not_here (κ := κ) hsk
    rw [hp2]
    by_cases hiv : i = v
    · rw [hiv, Function.update_self]
      exact hm1 v sk hsk0
    · by_cases his : i = s
      · rw [his, Function.update_of_ne (his ▸ hiv), Function.update_self]
        dsimp only
        rw [ite_eq_right hnot]
        exact hm1 s sk hsk0
      · simp only [Function.update_of_ne hiv, Function.update_of_ne his]
        exact hm1 i sk hsk0
  · have hsk0 := sk_not_done_tail hsk
    have hnot := sk_not_here (κ := κ) hsk
    rw [hp2]
    by_cases hiv : i = v
    · rw [hiv, Function.update_self]
      dsimp only
      rw [ite_eq_right hnot]
      exact hv1 v sk hsk0
    · by_cases his : i = s
      · rw [his, Function.update_of_ne (his ▸ hiv), Function.update_self]
        exact hv1 s sk hsk0
      · simp only [Function.update_of_ne hiv, Function.update_of_ne his]
        exact hv1 i sk hsk0

private theorem syncAccInv_mh_step {cap : ℕ → ℕ} {κ : ℕ} {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ)
    {sub sub1 sub2 : AuthGMWSubState 3 cap κ ∅}
    (hmh1 : ∀ i slot,
      (∀ v' r, (i, v') ∈ done → r < κ + 1 → slot ≠ mpGMWMultiSlot 3 κ w (.mask v' k r)) →
      ((mhSt sub1).bank i).bits slot = ((mhSt sub).bank i).bits slot)
    (hcd1 : ∀ i x, ((mhSt sub).bank i).comDelivered x = true →
      ((mhSt sub1).bank i).comDelivered x = true)
    (hop1 : ∀ i ids val,
      (∀ (v' : Fin 3) r ch, r < κ + 1 → ids ≠ mpGMWSyncCheckIds κ w v' k r ch) →
      ((mhSt sub).bank i).opened ids = some val → ((mhSt sub1).bank i).opened ids = some val)
    (hod1 : ∀ i x, ((mhSt sub).bank i).openDelivered x = true →
      ((mhSt sub1).bank i).openDelivered x = true)
    (hfr : SyncAllSubFrame s v hne k w sub1 sub2) :
    (∀ i slot,
      (∀ v' r, (i, v') ∈ (s, v) :: done → r < κ + 1 → slot ≠ mpGMWMultiSlot 3 κ w (.mask v' k r)) →
      ((mhSt sub2).bank i).bits slot = ((mhSt sub).bank i).bits slot) ∧
    (∀ i x, ((mhSt sub).bank i).comDelivered x = true →
      ((mhSt sub2).bank i).comDelivered x = true) ∧
    (∀ i ids val,
      (∀ (v' : Fin 3) r ch, r < κ + 1 → ids ≠ mpGMWSyncCheckIds κ w v' k r ch) →
      ((mhSt sub).bank i).opened ids = some val → ((mhSt sub2).bank i).opened ids = some val) ∧
    (∀ i x, ((mhSt sub).bank i).openDelivered x = true →
      ((mhSt sub2).bank i).openDelivered x = true) := by
  refine ⟨fun i slot hsl => ?_, fun i x hx => ?_, fun i ids val hids hop => ?_, fun i x hx => ?_⟩
  · have hsl1 : ∀ v' r, (i, v') ∈ done → r < κ + 1 → slot ≠ mpGMWMultiSlot 3 κ w (.mask v' k r) :=
      fun v' r hv' => hsl v' r (List.mem_cons_of_mem _ hv')
    by_cases his : i = s
    · subst his
      have hsls : ∀ r < κ + 1, slot ≠ mpGMWMultiSlot 3 κ w (.mask v k r) :=
        fun r hr => hsl v r (List.mem_cons_self) hr
      exact (hfr.mhBitsOther slot hsls).trans (hmh1 i slot hsl1)
    · rw [← sub_zero_bank, hfr.otherMHBank i his, sub_zero_bank]
      exact hmh1 i slot hsl1
  · by_cases his : i = s
    · subst his
      exact hfr.mhComDelMono x (hcd1 i x hx)
    · rw [← sub_zero_bank, hfr.otherMHBank i his, sub_zero_bank]
      exact hcd1 i x hx
  · by_cases his : i = s
    · subst his
      exact hfr.mhOpenedPres ids val (fun r hr ch => hids v r ch hr) (hop1 i ids val hids hop)
    · rw [← sub_zero_bank, hfr.otherMHBank i his, sub_zero_bank]
      exact hop1 i ids val hids hop
  · by_cases his : i = s
    · subst his
      exact hfr.mhOpenDelMono x (hod1 i x hx)
    · rw [← sub_zero_bank, hfr.otherMHBank i his, sub_zero_bank]
      exact hod1 i x hx

private theorem pairBank_eq_of_ne {cap : ℕ → ℕ} {κ : ℕ} {s v : Fin 3} {hne : s ≠ v}
    {k : AuthGMWSyncKind} {w : ℕ} {sub1 sub2 : AuthGMWSubState 3 cap κ ∅}
    (hfr : SyncAllSubFrame s v hne k w sub1 sub2) {e : Fin (pairCount 3)} {role : Fin 2}
    (h : e ≠ findPair s v hne ∨ role ≠ pairRoleOf s v) :
    (pairSt sub2 e).hcomAnd.hcom.bank role = (pairSt sub1 e).hcomAnd.hcom.bank role := by
  by_cases he : e = findPair s v hne
  · subst he
    have hrole : role ≠ pairRoleOf s v := h.resolve_left (fun h0 => h0 rfl)
    rw [← sub_succ_hcomAnd, hfr.otherPairBank role hrole, sub_succ_hcomAnd]
  · have hes : e.succ ≠ (findPair s v hne).succ := fun h0 => he (Fin.succ_inj.mp h0)
    rw [← sub_succ_hcomAnd, hfr.otherSess e.succ (Fin.succ_ne_zero e) hes, sub_succ_hcomAnd]

private theorem syncAccInv_pair_step {cap : ℕ → ℕ} {κ : ℕ} {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ)
    {st st1 : AuthGMWHybridState 3} {sub sub1 sub2 : AuthGMWSubState 3 cap κ ∅}
    (hacc : SyncAccInv done k w st st1 sub sub1)
    (hfr : SyncAllSubFrame s v hne k w sub1 sub2) :
    (∀ e role slot,
      (∀ s' v', s' ≠ v' → (s', v') ∈ (s, v) :: done → edge3 s' v' = e → pairRoleOf s' v' = role →
        ∀ r < κ + 1, slot ≠ mpGMWPairSlot κ w (.mask k r)) →
      ((pairSt sub2 e).hcomAnd.hcom.bank role).bits slot =
        ((pairSt sub e).hcomAnd.hcom.bank role).bits slot) ∧
    (∀ e role x, ((pairSt sub e).hcomAnd.hcom.bank role).comDelivered x = true →
      ((pairSt sub2 e).hcomAnd.hcom.bank role).comDelivered x = true) ∧
    (∀ e role ids val,
      (∀ r' ch, r' < κ + 1 → ids ≠ mpGMWPairCheckIds κ w k r' ch) →
      ((pairSt sub e).hcomAnd.hcom.bank role).opened ids = some val →
      ((pairSt sub2 e).hcomAnd.hcom.bank role).opened ids = some val) ∧
    (∀ e role x, ((pairSt sub e).hcomAnd.hcom.bank role).openDelivered x = true →
      ((pairSt sub2 e).hcomAnd.hcom.bank role).openDelivered x = true) ∧
    (∀ e, (pairSt sub2 e).hcomAnd.andSlots = (pairSt sub e).hcomAnd.andSlots) ∧
    (∀ e, (pairSt sub2 e).mulSlots = (pairSt sub e).mulSlots) := by
  refine ⟨fun e role slot hsl => ?_, fun e role x hx => ?_, fun e role ids val hids hop => ?_,
    fun e role x hx => ?_, fun e => ?_, fun e => ?_⟩
  · have hsl1 : ∀ s' v', s' ≠ v' → (s', v') ∈ done → edge3 s' v' = e → pairRoleOf s' v' = role →
        ∀ r < κ + 1, slot ≠ mpGMWPairSlot κ w (.mask k r) :=
      fun s' v' hne' hm' => hsl s' v' hne' (List.mem_cons_of_mem _ hm')
    by_cases h : e = findPair s v hne ∧ role = pairRoleOf s v
    · rcases h with ⟨rfl, rfl⟩
      have hslsv := hsl s v hne List.mem_cons_self (findPair_eq_edge3 s v hne).symm rfl
      exact (hfr.pairBitsOther slot hslsv).trans (hacc.pBits _ _ slot hsl1)
    · rw [pairBank_eq_of_ne hfr (not_and_or.mp h)]
      exact hacc.pBits e role slot hsl1
  · by_cases h : e = findPair s v hne ∧ role = pairRoleOf s v
    · rcases h with ⟨rfl, rfl⟩
      exact hfr.pairComDelMono x (hacc.pComDel _ _ x hx)
    · rw [pairBank_eq_of_ne hfr (not_and_or.mp h)]
      exact hacc.pComDel e role x hx
  · by_cases h : e = findPair s v hne ∧ role = pairRoleOf s v
    · rcases h with ⟨rfl, rfl⟩
      exact hfr.pairOpenedPres ids val (fun r hr ch => hids r ch hr) (hacc.pOpened _ _ _ _ hids hop)
    · rw [pairBank_eq_of_ne hfr (not_and_or.mp h)]
      exact hacc.pOpened e role ids val hids hop
  · by_cases h : e = findPair s v hne ∧ role = pairRoleOf s v
    · rcases h with ⟨rfl, rfl⟩
      exact hfr.pairOpenDelMono x (hacc.pOpenDel _ _ x hx)
    · rw [pairBank_eq_of_ne hfr (not_and_or.mp h)]
      exact hacc.pOpenDel e role x hx
  · by_cases he : e = findPair s v hne
    · subst he
      exact hfr.pairAndEq.trans (hacc.pAnd _)
    · have hes : e.succ ≠ (findPair s v hne).succ := fun h0 => he (Fin.succ_inj.mp h0)
      rw [← sub_succ_hcomAnd, hfr.otherSess e.succ (Fin.succ_ne_zero e) hes, sub_succ_hcomAnd]
      exact hacc.pAnd e
  · by_cases he : e = findPair s v hne
    · subst he
      exact hfr.pairMulEq.trans (hacc.pMul _)
    · have hes : e.succ ≠ (findPair s v hne).succ := fun h0 => he (Fin.succ_inj.mp h0)
      rw [← sub_succ_mulSlots, hfr.otherSess e.succ (Fin.succ_ne_zero e) hes, sub_succ_mulSlots]
      exact hacc.pMul e

private theorem syncAccInv_step_post {cap : ℕ → ℕ} {κ : ℕ} {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ)
    {st st1 st2 : AuthGMWHybridState 3} {sub sub1 sub2 : AuthGMWSubState 3 cap κ ∅}
    (hacc : SyncAccInv done k w st st1 sub sub1)
    {mb : AuthGMWSyncKey 3 → Bool}
    (hp2 : st2.party = Function.update
      (Function.update st1.party s { st1.party s with
        syncMaskCommitted := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party s).syncMaskCommitted sk
        syncMaskBit := mb })
      v { st1.party v with
        syncVerified := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st1.party v).syncVerified sk })
    (hpub2 : ∀ sk,
      ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1) →
      st2.pub.syncChallenge sk = st1.pub.syncChallenge sk ∧
      st2.pub.syncResponse sk = st1.pub.syncResponse sk)
    (hfr : SyncAllSubFrame s v hne k w sub1 sub2) :
    SyncAccInv ((s, v) :: done) k w st st2 sub sub2 := by
  rcases hacc.party with ⟨_, _, _, hp1⟩
  obtain ⟨hp', hver'⟩ := syncAccInv_party_fields_step s v hne k w κ hp1 hacc.verified hp2
  obtain ⟨hmk', hvk'⟩ := syncAccInv_party_other_step s v k w κ hacc.maskOther hacc.verOther hp2
  have hchk' : ∀ sk : AuthGMWSyncKey 3,
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) →
      st2.pub.syncChallenge sk = st.pub.syncChallenge sk := fun sk hsk =>
    (hpub2 sk (sk_not_here (κ := κ) hsk)).1.trans (hacc.chOther sk (sk_not_done_tail hsk))
  have hrk' : ∀ sk : AuthGMWSyncKey 3,
      (sk.kind ≠ k ∨ sk.wire ≠ w ∨ (sk.sender, sk.verifier) ∉ (s, v) :: done) →
      st2.pub.syncResponse sk = st.pub.syncResponse sk := fun sk hsk =>
    (hpub2 sk (sk_not_here (κ := κ) hsk)).2.trans (hacc.respOther sk (sk_not_done_tail hsk))
  obtain ⟨hmh', hcd', hop', hod'⟩ :=
    syncAccInv_mh_step s v hne k w hacc.mhBits hacc.mhComDel hacc.mhOpened hacc.mhOpenDel hfr
  obtain ⟨hpb', hpcd', hpop', hpod', hpa', hpm'⟩ := syncAccInv_pair_step s v hne k w hacc hfr
  exact ⟨hfr.wf, hp', hver', hmk', hvk', hchk', hrk', hmh', hcd', hop', hod', hpb', hpcd', hpop',
    hpod', hpa', hpm'⟩

private theorem runs_syncPair_step {cap : ℕ → ℕ} {κ : ℕ} {done : List (Fin 3 × Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ)
    (bit : Fin 3 → Fin 3 → Bool) {st st1 : AuthGMWHybridState 3}
    {sub sub1 : AuthGMWSubState 3 cap κ ∅}
    (hpre : SyncPre k w bit st sub) (hacc : SyncAccInv done k w st st1 sub sub1)
    (hnot : (s, v) ∉ done) :
    AuthGMWRunsUnit cap κ ∅ st1 sub1 (authGMWEnvSyncHonestAll κ s v hne k w) fun st2 sub2 =>
      SyncAccInv ((s, v) :: done) k w st st2 sub sub2 := by
  rcases hacc.party with ⟨_, _, _, hp1⟩
  have hready1 : authGMWSyncSlotReady (st1.party s) w k = true :=
    (syncSlotReady_of_party_eq (hp1 s) w k).trans (hpre.hready s)
  have hloc1 : authGMWSyncLocalBit (st1.party s) w v k = bit s v :=
    (syncLocalBit_of_party_eq (hp1 s) w v k).trans (hpre.hloc s v hne)
  have hnc1 : ∀ r < κ + 1, (st1.party s).syncMaskCommitted ⟨s, v, k, w, r⟩ = false := fun r hr =>
    (hacc.maskOther s ⟨s, v, k, w, r⟩ (.inr (.inr hnot))).trans (hpre.hnc s v r hne hr)
  have hch1 : ∀ r < κ + 1, st1.pub.syncChallenge ⟨s, v, k, w, r⟩ = none := fun r hr =>
    (hacc.chOther ⟨s, v, k, w, r⟩ (.inr (.inr hnot))).trans (hpre.hch s v r hne hr)
  have hrsp1 : ∀ r < κ + 1, st1.pub.syncResponse ⟨s, v, k, w, r⟩ = none := fun r hr =>
    (hacc.respOther ⟨s, v, k, w, r⟩ (.inr (.inr hnot))).trans (hpre.hrsp s v r hne hr)
  have hver1 : ∀ r < κ + 1, (st1.party v).syncVerified ⟨s, v, k, w, r⟩ = false := fun r hr =>
    (hacc.verOther v ⟨s, v, k, w, r⟩ (.inr (.inr hnot))).trans (hpre.hver s v r hne hr)
  have hmData1 :
      ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some (bit s v) := by
    rw [sub_zero_bank, hacc.mhBits s _ fun v' r _ hr => syncData_ne_mask_multi hpre.hk hr]
    exact hpre.hmData s v hne
  have hpData1 : ((sub1 (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w k.pairSlot) = some (bit s v) := by
    simp only [sub_succ_hcomAnd, findPair_eq_edge3 s v hne]
    rw [hacc.pBits _ _ _ fun _ _ _ _ _ _ r hr => syncData_ne_mask_pair hpre.hk hr]
    exact hpre.hpData s v hne
  have hmMask1 :
      ∀ r < κ + 1, ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none := by
    intro r hr
    rw [sub_zero_bank, hacc.mhBits s _ fun v' r' hv' hr' => ?_]
    · exact hpre.hmMask s v r hne hr
    · have hneV : v ≠ v' := fun hv => hnot (hv ▸ hv')
      intro h
      have h2 := (mpGMWMultiSlot_inj (n := 3) (s₁ := .mask v k r) (s₂ := .mask v' k r')
        ⟨hpre.hk, hr⟩ ⟨hpre.hk, hr'⟩ h).2
      cases h2
      exact hneV rfl
  have hpMask1 : ∀ r < κ + 1,
      ((sub1 (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k r)) = none := by
    intro r hr
    simp only [sub_succ_hcomAnd, findPair_eq_edge3 s v hne]
    rw [hacc.pBits _ _ _ fun s' v' hne' hm' he hr' => ?_]
    · exact hpre.hpMask s v r hne hr
    · obtain ⟨rfl, rfl⟩ := edge3_role_inj hne' hne he hr'
      exact absurd hm' hnot
  exact (runs_authGMWSyncHonestAll s v hne k w (bit s v) hacc.wf (Finset.notMem_empty s)
    (Finset.notMem_empty v) hpre.hw hpre.hk hready1 hloc1 hnc1 hch1 hrsp1 hver1 hmData1 hpData1
    hmMask1 hpMask1).mono fun _ _ ⟨⟨_, hp2⟩, hpub2, hfr⟩ =>
      syncAccInv_step_post s v hne k w hacc hp2 hpub2 hfr

private theorem syncAccInv_to_syncEffect {cap : ℕ → ℕ} {κ : ℕ} {done : List (Fin 3 × Fin 3)}
    (k : AuthGMWSyncKind) (w : ℕ) {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (hk : k.inBounds κ) (hdone : ∀ s v : Fin 3, s ≠ v → (s, v) ∈ done)
    (hacc : SyncAccInv done k w st st' sub sub') :
    SyncEffect k w st st' sub sub' := by
  refine ⟨hacc.wf, hacc.party, fun s v r hne hr => hacc.verified s v r (hdone s v hne) hr,
    fun i sk h => hacc.maskOther i sk (Or.elim h Or.inl (Or.inr ∘ Or.inl)),
    fun i sk h => hacc.verOther i sk (Or.elim h Or.inl (Or.inr ∘ Or.inl)),
    fun sk h => hacc.chOther sk (Or.elim h Or.inl (Or.inr ∘ Or.inl)),
    fun sk h => hacc.respOther sk (Or.elim h Or.inl (Or.inr ∘ Or.inl)),
    fun i w' sl hsl hoth => hacc.mhBits i _ fun v r _ hr => ?_,
    hacc.mhComDel, hacc.mhOpened, hacc.mhOpenDel,
    fun e r w' sl hsl hoth => hacc.pBits e r _ fun _ _ _ _ _ _ r' hr' => ?_,
    fun e r => hacc.pBits e r mpGMWPairZero fun _ _ _ _ _ _ r' _ =>
      (mpGMWPairZero_eq_pairSlot κ w (.mask k r')).mp,
    hacc.pComDel, hacc.pOpened, hacc.pOpenDel, hacc.pAnd, hacc.pMul⟩
  · intro h
    obtain ⟨hw', hmask⟩ := mpGMWMultiSlot_inj (s₁ := sl) (s₂ := .mask v k r) hsl ⟨hk, hr⟩ h
    rcases hoth with hne | hnomask
    · exact hne hw'
    · exact hnomask v r hmask
  · intro h
    obtain ⟨hw', hmask⟩ := mpGMWPairSlot_inj (s₁ := sl) (s₂ := .mask k r') hsl ⟨hk, hr'⟩ h
    rcases hoth with hne | hnomask
    · exact hne hw'
    · exact hnomask r' hmask

/-- Execute all six ordered-pair honest sync schedules (`envHonestSync6 κ k w`), producing
`SyncEffect k w st st' sub sub'`. -/
theorem runs_envHonestSync6 {cap : ℕ → ℕ} {κ : ℕ} (k : AuthGMWSyncKind) (w : ℕ)
    (bit : Fin 3 → Fin 3 → Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (hw : w < cap κ) (hk : k.inBounds κ)
    (hready : ∀ s, authGMWSyncSlotReady (st.party s) w k = true)
    (hloc : ∀ s v, s ≠ v → authGMWSyncLocalBit (st.party s) w v k = bit s v)
    (hnc : ∀ s v r, s ≠ v → r < κ + 1 → (st.party s).syncMaskCommitted ⟨s, v, k, w, r⟩ = false)
    (hch : ∀ s v r, s ≠ v → r < κ + 1 → st.pub.syncChallenge ⟨s, v, k, w, r⟩ = none)
    (hrsp : ∀ s v r, s ≠ v → r < κ + 1 → st.pub.syncResponse ⟨s, v, k, w, r⟩ = none)
    (hver : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, k, w, r⟩ = false)
    (hmData : ∀ s v, s ≠ v →
      ((mhSt sub).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some (bit s v))
    (hpData : ∀ s v, s ≠ v → ((pairSt sub (edge3 s v)).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w k.pairSlot) = some (bit s v))
    (hmMask : ∀ s v r, s ≠ v → r < κ + 1 →
      ((mhSt sub).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none)
    (hpMask : ∀ s v r, s ≠ v → r < κ + 1 →
      ((pairSt sub (edge3 s v)).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k r)) = none) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestSync6 κ k w) fun st' sub' =>
      SyncEffect k w st st' sub sub' := by
  let hpre : SyncPre k w bit st sub :=
    ⟨hw, hk, hready, hloc, hnc, hch, hrsp, hver, hmData, hpData, hmMask, hpMask⟩
  unfold envHonestSync6
  refine AuthGMWRunsUnit.bind (runs_syncPair_step 0 1 (by decide) k w bit hpre
    (syncAccInv_refl k w hwf) (by decide)) fun _ _ h1 => ?_
  refine AuthGMWRunsUnit.bind (runs_syncPair_step 0 2 (by decide) k w bit hpre h1
    (by decide)) fun _ _ h2 => ?_
  refine AuthGMWRunsUnit.bind (runs_syncPair_step 1 0 (by decide) k w bit hpre h2
    (by decide)) fun _ _ h3 => ?_
  refine AuthGMWRunsUnit.bind (runs_syncPair_step 1 2 (by decide) k w bit hpre h3
    (by decide)) fun _ _ h4 => ?_
  refine AuthGMWRunsUnit.bind (runs_syncPair_step 2 0 (by decide) k w bit hpre h4
    (by decide)) fun _ _ h5 => ?_
  exact (runs_syncPair_step 2 1 (by decide) k w bit hpre h5 (by decide)).mono fun _ _ h6 =>
    syncAccInv_to_syncEffect k w hk (by decide) h6

end Cslib.Crypto.Protocols.UC

end
