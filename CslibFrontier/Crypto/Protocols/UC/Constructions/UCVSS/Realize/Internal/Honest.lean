/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Realize.Internal.Kernel

/-!
# Honest-Dealer Kernel Intertwining for `UCVSS` (`dealer ∉ C`)

Internal honest-dealer realization proof under `Cslib.Crypto.Protocols.UC.UCVSS.Internal`
(privately imported by `CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Realize.lean`).
Shows exact `0`-error execution equality between `vssProtocol` and `(fvssCommitted, vssSim)`
whenever `dealer ∉ C` and `C.card ≤ params.threshold`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.Internal.eval_exec_vssProtocol_eq_ideal_honest`: exact
  `0`-error execution equality in the honest-dealer regime (`dealer ∉ C`,
  `C.card ≤ params.threshold`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS.Internal

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Crypto.Protocols.UC

attribute [local simp] VSSNetState.stepRouted_inr

private theorem honestBcast_poll_map_cases {n : ℕ} {M Out : Type} {sender i : Fin n}
    {b : BroadcastState n M} (h : HonestBcast b) {f : BroadcastOutput M → Out}
    (hf : Function.Injective f) :
    (∀ {m}, (b.onInput sender i .poll).1.map f = some (f (.delivered (some m))) →
        b.submitted = some m) ∧
      ((b.onInput sender i .poll).1.map f = none ∨
        ∃ m, (b.onInput sender i .poll).1.map f = some (f (.delivered (some m)))) := by
  dsimp only [BroadcastState.onInput]
  split_ifs
  · cases ho : b.outcome with
    | none => exact ⟨by simp, Or.inl rfl⟩
    | some v =>
      obtain ⟨m, hm, rfl⟩ := h.2 v ho
      exact ⟨fun hp =>
          Option.some.inj (BroadcastOutput.delivered.inj (hf (Option.some.inj hp))) ▸ hm,
        Or.inr ⟨m, rfl⟩⟩
  · exact ⟨by simp, Or.inl rfl⟩

section HonestKernel

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  {ctx : VSSCtx n F G}

private theorem honestBcast_commit_poll_cases (i : Fin n) {stN : ctx.NState}
    (h : HonestBcast stN.commitBcast) :
    (∀ {Cv}, (stN.onInput ctx.dealer ctx.codec i .pollCommit).1 =
          some (.commitOut (.delivered (some Cv))) → stN.commitBcast.submitted = some Cv) ∧
      ((stN.onInput ctx.dealer ctx.codec i .pollCommit).1 = none ∨
        ∃ Cv, (stN.onInput ctx.dealer ctx.codec i .pollCommit).1 =
          some (.commitOut (.delivered (some Cv)))) :=
  honestBcast_poll_map_cases h fun _ _ => VSSSubOut.commitOut.inj

private noncomputable def rSimOf (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (s : F) (σT : Fin n → F) : Shamir.Randomness ctx.params :=
  Shamir.interpCoeffs ctx.params ctx.T hT.le s fun j => σT j.val

private theorem share_rSimOf (hT : ctx.T.card = ctx.params.threshold) (s : F) (σT : Fin n → F)
    {j : Fin n} (hj : j ∈ ctx.T) : Shamir.share ctx.params (rSimOf ctx hT s σT) s j = σT j :=
  Shamir.share_interpCoeffs ctx.params ctx.T hT.le s (fun k => σT k.val) ⟨j, hj⟩

private noncomputable def overrideSharesNet (ctx : VSSCtx n F G)
    (r : Shamir.Randomness ctx.params) (s : F) (net : ctx.NState) : ctx.NState :=
  { net with
    shareChan := fun j =>
      let c := net.shareChan j
      if j ∈ ctx.C then c
      else { c with msg := some (ctx.codec.enc (Shamir.share ctx.params r s j)) } }

private theorem overrideSharesNet_update_shareChan (r : Shamir.Randomness ctx.params) (s : F)
    (j : Fin n) (net : ctx.NState) (c' : SmtState) :
    { overrideSharesNet ctx r s net with
        shareChan := Function.update (overrideSharesNet ctx r s net).shareChan j
          (if j ∈ ctx.C then c'
            else { c' with msg := some (ctx.codec.enc (Shamir.share ctx.params r s j)) }) } =
      overrideSharesNet ctx r s
        { net with shareChan := Function.update net.shareChan j c' } := by
  simp only [overrideSharesNet]
  congr 1
  funext k
  by_cases hkj : k = j <;> simp [hkj]

private noncomputable def honestHybridOf (ctx : VSSCtx n F G)
    (hT : ctx.T.card = ctx.params.threshold) (st : ctx.SState) (stF : VSSState n F) :
    ctx.HState :=
  let rand := if st.hybrid.dealerSent then
      match stF.submitted, st.simTShares with
      | some s, some σT => some (rSimOf ctx hT s σT)
      | _, _ => none
    else none
  { dealerInput := stF.submitted, dealerRand := rand, dealerSent := st.hybrid.dealerSent
    dealerResolved := st.hybrid.dealerResolved, checked := st.hybrid.checked
    partyShare := fun j => match stF.submitted, rand with
      | some s, some r =>
        if st.hybrid.checked j then some (Shamir.share ctx.params r s j) else none
      | _, _ => none
    dealOut := st.hybrid.dealOut, dealCommit := st.hybrid.dealCommit
    openReq := fun j => if j ∈ ctx.C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)
    openSent := st.hybrid.openSent, openOut := st.hybrid.openOut }

private noncomputable def honestNetOf (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (sent : Bool) (sub : Option F) (simT : Option (Fin n → F)) (net : ctx.NState) : ctx.NState :=
  if sent then
    match sub, simT with
    | some s, some σT => overrideSharesNet ctx (rSimOf ctx hT s σT) s net
    | _, _ => net
  else net

private theorem honestNetOf_map_eq {α : Type} (hT : ctx.T.card = ctx.params.threshold)
    (sent : Bool) (sub : Option F) (simT : Option (Fin n → F)) (net : ctx.NState)
    (f : ctx.NState → α) (hf : ∀ r s net, f (overrideSharesNet ctx r s net) = f net) :
    f (honestNetOf ctx hT sent sub simT net) = f net := by
  dsimp only [honestNetOf]
  split_ifs
  · cases sub <;> cases simT <;> simp [hf]
  · rfl

@[local simp] private theorem honestNetOf_pollCommit (hT : ctx.T.card = ctx.params.threshold)
    (i : Fin n) (sent : Bool) (sub : Option F) (simT : Option (Fin n → F)) (net : ctx.NState) :
    ((honestNetOf ctx hT sent sub simT net).onInput ctx.dealer ctx.codec i .pollCommit).1 =
      (net.onInput ctx.dealer ctx.codec i .pollCommit).1 :=
  honestNetOf_map_eq hT sent sub simT net
    (fun s => (s.onInput ctx.dealer ctx.codec i .pollCommit).1) fun _ _ _ => rfl

@[local simp] private theorem honestNetOf_pollComplainMap (hT : ctx.T.card = ctx.params.threshold)
    (i : Fin n) (sent : Bool) (sub : Option F) (simT : Option (Fin n → F)) (net : ctx.NState) :
    pollComplainMap i (honestNetOf ctx hT sent sub simT net) = pollComplainMap i net :=
  honestNetOf_map_eq hT sent sub simT net (pollComplainMap i) fun _ _ _ => rfl

private def IsBcastSubIn {d : ℕ} : VSSSubIn n F G d → Prop
  | .sendShare .. | .flushShare .. | .recvShare => False
  | _ => True

private theorem honestNetOf_bcast_snd {hT : ctx.T.card = ctx.params.threshold} {i : Fin n}
    {x : VSSSubIn n F G ctx.params.threshold} (hx : IsBcastSubIn x)
    {sent : Bool} {sub : Option F} {simT : Option (Fin n → F)} {net : ctx.NState} :
    ((honestNetOf ctx hT sent sub simT net).onInput ctx.dealer ctx.codec i x).2 =
      honestNetOf ctx hT sent sub simT (net.onInput ctx.dealer ctx.codec i x).2 := by
  dsimp only [honestNetOf]
  split_ifs
  · rcases sub with _ | s <;> rcases simT with _ | σT <;> try rfl
    cases x <;> simp_all [IsBcastSubIn, VSSNetState.onInput, overrideSharesNet]
  · rfl

private theorem honestNetOf_recvShare {hT : ctx.T.card = ctx.params.threshold} {i : Fin n}
    (hi : i ∉ ctx.C) {sent : Bool} {sub : Option F} {simT : Option (Fin n → F)}
    {net : ctx.NState} :
    ((honestNetOf ctx hT sent sub simT net).onInput ctx.dealer ctx.codec i .recvShare).2 =
      honestNetOf ctx hT sent sub simT (net.onInput ctx.dealer ctx.codec i .recvShare).2 := by
  dsimp only [honestNetOf]
  split_ifs
  · rcases sub with _ | s <;> rcases simT with _ | σT <;> try rfl
    simpa [VSSNetState.onInput, overrideSharesNet, hi, SmtState.input] using
      overrideSharesNet_update_shareChan (ctx := ctx) (rSimOf ctx hT s σT) s i net
        { net.shareChan i with receiverActive := true }
  · rfl

private noncomputable def honestProj (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold) :
    ctx.Proj := fun s =>
  (honestHybridOf ctx hT s.1 s.2,
    honestNetOf ctx hT s.1.hybrid.dealerSent s.2.submitted s.1.simTShares s.1.net)

private structure InvHonest (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) : Prop extends SharedOpenInv ctx st stF where
  notSent : ¬st.hybrid.dealerSent →
    stF.dealOutcome = none ∧ (∀ j, st.hybrid.checked j = false) ∧
      (∀ j ∉ ctx.C, st.hybrid.dealOut j = none) ∧
      st.net.commitBcast.submitted = none ∧ st.net.resolveBcast.submitted = none ∧
      ∀ j, (st.net.shareChan j).msg = none
  sentOk : st.hybrid.dealerSent = true →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      st.net.commitBcast.submitted =
        some (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s) ∧
      (∀ j, (st.net.shareChan j).msg = some (ctx.codec.enc (if j ∈ ctx.T then σT j else 0)))
  commitHonest : HonestBcast st.net.commitBcast
  resolveHonest : HonestBcast st.net.resolveBcast
  notResolved : ¬st.hybrid.dealerResolved → st.net.resolveBcast.submitted = none
  resolveSubmitted : ∀ rm, st.net.resolveBcast.submitted = some rm →
    ∃ σT, st.simTShares = some σT ∧ (∀ k, (st.net.complainBcast k).outcome.isSome) ∧
      rm = fun j =>
        if (st.net.complainBcast j).outcome.getD none == some true then some (σT j) else none
  complainHonest : ∀ j ∉ ctx.C, HonestBcast (st.net.complainBcast j) ∧
    ((st.net.complainBcast j).submitted = none ∨ (st.net.complainBcast j).submitted = some false) ∧
    ((st.net.complainBcast j).submitted = some false → st.hybrid.checked j = true)
  dealOutcomeSync :
    stF.dealOutcome = none ∨ ∃ s, stF.submitted = some s ∧ stF.dealOutcome = some (some s)
  dealChecked : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true → st.hybrid.checked j = true

section WithHT

variable {hT : ctx.T.card = ctx.params.threshold}

private theorem InvHonest.sent_of_commit {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) {Cv : Fin (ctx.params.threshold + 1) → G}
    (h : st.net.commitBcast.submitted = some Cv) : st.hybrid.dealerSent = true := by
  by_contra hns
  simp [(inv.notSent hns).2.2.2.1] at h

private theorem InvHonest.sent_of_dealOut {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) {j : Fin n} (hj : j ∉ ctx.C) {b : Bool}
    (h : st.hybrid.dealOut j = some b) : st.hybrid.dealerSent = true := by
  by_contra hns
  simp [(inv.notSent hns).2.2.1 j hj] at h

private theorem InvHonest.of_netStep {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) {net : ctx.NState} (hm : NetStepRel st.net net)
    (hc : net.commitBcast.submitted = st.net.commitBcast.submitted)
    (hr : net.resolveBcast.submitted = st.net.resolveBcast.submitted)
    (hco : ∀ j ∉ ctx.C, (net.complainBcast j).submitted = (st.net.complainBcast j).submitted)
    (hmsg : ∀ j, (net.shareChan j).msg = (st.net.shareChan j).msg) :
    InvHonest ctx hT { st with net := net } stF :=
  { inv with
    notSent := fun hn => let ⟨h1, h2, h3, h4, h5, h6⟩ := inv.notSent hn
      ⟨h1, h2, h3, hc.trans h4, hr.trans h5, fun j => (hmsg j).trans (h6 j)⟩
    sentOk := fun hd => let ⟨s, σT, hs, hsim, hcb, hm'⟩ := inv.sentOk hd
      ⟨s, σT, hs, hsim, hc.trans hcb, fun j => (hmsg j).trans (hm' j)⟩
    commitHonest := inv.commitHonest.of_stepRel hm.1
    resolveHonest := inv.resolveHonest.of_stepRel hm.2.2
    notResolved := fun hn => hr.trans (inv.notResolved hn)
    resolveSubmitted := fun rm hrm =>
      let ⟨σT, hsim, hks, hrmeq⟩ := inv.resolveSubmitted rm (hr.symm.trans hrm)
      let ⟨hks', hfn⟩ := hm.complainOutcome_eq hks
      ⟨σT, hsim, hks', hrmeq.trans (congrArg (fun f j =>
        if f j == some true then some (σT j) else none) hfn.symm)⟩
    complainHonest := fun j hj => let ⟨h1, h2, h3⟩ := inv.complainHonest j hj
      ⟨h1.of_stepRel (hm.2.1 j), hco j hj ▸ h2, hco j hj ▸ h3⟩ }

private theorem invHonest_init (hd : ctx.dealer ∉ ctx.C) :
    InvHonest ctx hT { net := ctx.initNet } { corrupt := ctx.C } :=
  ⟨SharedOpenInv.init, fun _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩,
    nofun, HonestBcast.init hd, HonestBcast.init hd, fun _ => rfl,
    nofun, fun _ hj => ⟨HonestBcast.init hj, Or.inl rfl, nofun⟩, Or.inl rfl, nofun⟩

private theorem invHonest_openOps : SharedOpenOps ctx (InvHonest ctx hT) (honestProj ctx hT) where
  toShared inv := inv.toSharedOpenInv
  proj_eq st stF _ :=
    ⟨fun _ h => by simp [honestProj, honestHybridOf, h], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [honestProj, VSSHybridState.partyView, honestHybridOf],
      honestNetOf_map_eq hT st.hybrid.dealerSent stF.submitted st.simTShares st.net
        VSSNetState.openBcast fun _ _ _ => rfl⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.insertOpenReq hv hdd }, by
      dsimp only [honestProj, honestHybridOf, honestNetOf]
      simp only [Prod.mk.injEq, VSSHybridState.mk.injEq, true_and, and_true]
      exact update_openReq_insert ctx.C _ _ hi⟩
  deliverOpen inv hi hdi hv hw :=
    ⟨{ inv with
        toSharedOpenInv := inv.toSharedOpenInv.deliverOpen hv hw
        notSent := fun hn => False.elim (hn (inv.sent_of_dealOut hi hdi)) }, rfl⟩

private theorem invHonest_step_party_deal (hd : ctx.dealer ∉ ctx.C) (m : F)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inl (ctx.dealer, .deal m)) := by
  cases hsub : stF.submitted with
  | none =>
    have hns : ¬st.hybrid.dealerSent := fun h => by
      obtain ⟨_, _, hs, _⟩ := inv.sentOk h
      simp [hsub] at hs
    have hdo := (inv.notSent hns).1
    exact step_party_deal (honestProj ctx hT) hd m (stF' := { stF with submitted := some m })
      (by simp [honestProj, honestHybridOf, honestNetOf, hsub, Bool.eq_false_iff.mpr hns])
      (by simp [VSSState.onInput, hsub, hdo])
      { inv with sentOk := fun hs => False.elim (hns hs), dealOutcomeSync := Or.inl hdo }
  | some s =>
    exact step_party_deal (honestProj ctx hT) hd m
      (by simp [honestProj, honestHybridOf, hsub]) (by simp [VSSState.onInput, hsub]) inv

private theorem overrideSharesNet_stepRouted (hd : ctx.dealer ∉ ctx.C)
    (r : Shamir.Randomness ctx.params) (s : F) (subQ : ctx.SubQ) (net : ctx.NState)
    (hmsg : ∀ j, (net.shareChan j).msg.isSome = true) :
    ctx.stepNet subQ (overrideSharesNet ctx r s net) =
      ((ctx.stepNet subQ net).1, overrideSharesNet ctx r s (ctx.stepNet subQ net).2) := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · have hne : i ≠ ctx.dealer := fun he => hd (he ▸ hi)
      cases x
      case recvShare =>
        refine Prod.ext (by simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi,
          VSSNetState.onInput, overrideSharesNet]) ?_
        simpa [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, VSSNetState.onInput,
          overrideSharesNet] using overrideSharesNet_update_shareChan (ctx := ctx) r s i net _
      all_goals
        simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, overrideSharesNet,
          VSSNetState.onInput, hne]
    · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi]
  · cases bq with
    | shareB j q =>
      by_cases hj : j ∈ ctx.C
      · refine Prod.ext (by simp [VSSCtx.stepNet, VSSNetState.onBackdoor, overrideSharesNet, hj]) ?_
        simpa [VSSCtx.stepNet, VSSNetState.onBackdoor, overrideSharesNet, hj] using
          overrideSharesNet_update_shareChan (ctx := ctx) r s j net _
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
        let w' := some (ctx.codec.enc (Shamir.share ctx.params r s j))
        have hbd : (SmtState.backdoor q { net.shareChan j with msg := w' }).1 =
              (SmtState.backdoor q (net.shareChan j)).1 ∧
            (SmtState.backdoor q { net.shareChan j with msg := w' }).2 =
              { (SmtState.backdoor q (net.shareChan j)).2 with msg := w' } := by
          cases q <;> simp [SmtState.backdoor, hw, w']
          split_ifs <;> simp [hw]
        refine Prod.ext (by simp [VSSCtx.stepNet, VSSNetState.onBackdoor, overrideSharesNet, hj,
          hbd.1, w']) ?_
        simpa [VSSCtx.stepNet, VSSNetState.onBackdoor, overrideSharesNet, hj, hbd.2, w'] using
          overrideSharesNet_update_shareChan (ctx := ctx) r s j net
            (SmtState.backdoor q (net.shareChan j)).2
    | commitB _ | complainB _ _ | resolveB _ | openB _ =>
      simp [VSSCtx.stepNet, overrideSharesNet, VSSNetState.onBackdoor]

private theorem vssNet_stepRouted_preserves (hd : ctx.dealer ∉ ctx.C) (subQ : ctx.SubQ)
    (net : ctx.NState) :
    let s' := (ctx.stepNet subQ net).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    ∀ j, (s'.shareChan j).msg = (net.shareChan j).msg := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · have hne : i ≠ ctx.dealer := fun he => hd (he ▸ hi)
      have hsub := (vssNet_onInput_ne_submitted ctx.dealer ctx.codec hi x net).2 hd
      refine ⟨by simpa [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi] using hsub.1,
        by simpa [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi] using hsub.2, fun j => ?_⟩
      cases x
      case recvShare =>
        by_cases hji : j = i <;>
          simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, VSSNetState.onInput,
            SmtState.input, hji]
      all_goals
        simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, VSSNetState.onInput, hne]
    · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi]
  · cases bq with
    | commitB q => exact ⟨BroadcastState.onBackdoor_submitted_eq q _, rfl, fun _ => rfl⟩
    | resolveB q => exact ⟨rfl, BroadcastState.onBackdoor_submitted_eq q _, fun _ => rfl⟩
    | complainB _ _ | openB _ => exact ⟨rfl, rfl, fun _ => rfl⟩
    | shareB j q =>
      refine ⟨rfl, rfl, fun k => ?_⟩
      rcases eq_or_ne k j with rfl | hkj
      · cases q <;> simp [VSSCtx.stepNet, VSSNetState.onBackdoor, SmtState.backdoor]
        split_ifs <;> rfl
      · simp [VSSCtx.stepNet, VSSNetState.onBackdoor, hkj]

private theorem invHonest_step_subNet (hd : ctx.dealer ∉ ctx.C) (subQ : ctx.SubQ)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inr (.inr (.inr subQ))) := by
  have hr : ctx.stepNet subQ
        (honestNetOf ctx hT st.hybrid.dealerSent stF.submitted st.simTShares st.net) =
      ((ctx.stepNet subQ st.net).1,
        honestNetOf ctx hT st.hybrid.dealerSent stF.submitted st.simTShares
          (ctx.stepNet subQ st.net).2) := by
    by_cases hds : st.hybrid.dealerSent
    · obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
      simpa [honestNetOf, hds, hsub, hsim] using
        overrideSharesNet_stepRouted hd (rSimOf ctx hT s σT) s subQ st.net fun j => by simp [hmsg j]
    · simp [honestNetOf, hds]
  obtain ⟨hpc, hpr, hpm⟩ := vssNet_stepRouted_preserves hd subQ st.net
  exact step_subNet (honestProj ctx hT) subQ rfl hr
    (inv.of_netStep (netStepRel_stepRouted subQ st.net) hpc hpr
      (fun j hj => stepRouted_complainBcast_submitted subQ hj) hpm)

private theorem flushSharesNet_overrideSharesNet (r : Shamir.Randomness ctx.params) (s : F)
    (ps : List (Fin n)) (net : ctx.NState) (hmsg : ∀ j, (net.shareChan j).msg.isSome = true) :
    flushSharesNet ctx.dealer ctx.codec ps (overrideSharesNet ctx r s net) =
      overrideSharesNet ctx r s (flushSharesNet ctx.dealer ctx.codec ps net) := by
  induction ps generalizing net with
  | nil => rfl
  | cons a rest ih =>
    have hfl : (ctx.netIn ctx.dealer (.flushShare a) (overrideSharesNet ctx r s net)).2 =
        overrideSharesNet ctx r s (ctx.netIn ctx.dealer (.flushShare a) net).2 := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg a)
      by_cases ha : a ∈ ctx.C
      · simpa [VSSCtx.netIn, VSSNetState.onInput, overrideSharesNet, ha] using
          overrideSharesNet_update_shareChan (ctx := ctx) r s a net _
      · by_cases harm : (net.shareChan a).armed
        · simpa [VSSCtx.netIn, VSSNetState.onInput, overrideSharesNet, ha, SmtState.input, hw,
            harm] using overrideSharesNet_update_shareChan (ctx := ctx) r s a net
              { net.shareChan a with armed := true, live := true }
        · simp [VSSCtx.netIn, VSSNetState.onInput, overrideSharesNet, ha, SmtState.input, hw, harm]
    dsimp only [flushSharesNet]
    rw [List.foldl_cons, hfl]
    exact ih _ fun j => by
      have hm1 := flushSharesNet_shareChan_msg ctx.dealer ctx.codec [a] net j
      rw [flushSharesNet, List.foldl_cons, List.foldl_nil] at hm1
      simpa [hm1] using hmsg j

private theorem sendDummy_facts (hC : ctx.C.card ≤ ctx.params.threshold) (s : F)
    (σT : ↥ctx.T → F) (net : ctx.NState) (hnone : ∀ j, (net.shareChan j).msg = none) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ ctx.T then σT ⟨j, hj⟩ else 0
    let C_vec := Shamir.Feldman.interpCoeffCommitOfShares ctx.params ctx.g ctx.T (s • ctx.g) σT
    let net₁ := (ctx.netIn ctx.dealer (.sendCommit C_vec) net).2
    Shamir.interpCoeffs ctx.params ctx.T hT.le s (fun j => σT j) = rSimOf ctx hT s σDummy ∧
      C_vec = Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σDummy) s ∧
      sendSharesNet ctx.dealer ctx.codec (Shamir.share ctx.params (rSimOf ctx hT s σDummy) s)
          (List.finRange n) net₁ = overrideSharesNet ctx (rSimOf ctx hT s σDummy) s
          (sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁) ∧
      ∀ j, ((sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁).shareChan j).msg =
        some (ctx.codec.enc (σDummy j)) := by
  intro σDummy C_vec net₁
  have hr : Shamir.interpCoeffs ctx.params ctx.T hT.le s (fun j => σT j) =
      rSimOf ctx hT s σDummy := congrArg (Shamir.interpCoeffs ctx.params ctx.T hT.le s)
        (funext fun ⟨j, hj⟩ => by simp [σDummy, hj])
  have h1 := sendSharesNet_fields ctx.dealer ctx.codec
    (Shamir.share ctx.params (rSimOf ctx hT s σDummy) s) (List.finRange n) net₁
  have h2 := sendSharesNet_fields ctx.dealer ctx.codec σDummy (List.finRange n) net₁
  have hnet₁ : ∀ j, (net₁.shareChan j).msg = none := fun j => by
    simp [net₁, VSSCtx.netIn, VSSNetState.onInput, hnone j]
  refine ⟨hr, (Shamir.Feldman.interpCoeffCommitOfShares_interpCoeffs ctx.params ctx.g hT.le s
      σT).trans (by rw [hr]), ?_, fun j => by
    rw [h2.2.2.2.2 j]
    by_cases harm : (net₁.shareChan j).armed <;> simp [SmtState.input, hnet₁ j, harm]⟩
  rcases h1eq : sendSharesNet ctx.dealer ctx.codec
      (Shamir.share ctx.params (rSimOf ctx hT s σDummy) s) (List.finRange n) net₁ with
      ⟨_, _, _, _, _⟩
  rcases h2eq : sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁ with
      ⟨_, _, _, _, _⟩
  rw [h1eq] at h1
  rw [h2eq] at h2
  dsimp only at h1 h2
  simp only [overrideSharesNet, VSSNetState.mk.injEq, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1,
    h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, true_and, and_true]
  funext j
  rw [h1.2.2.2.2 j, h2.2.2.2.2 j]
  by_cases hj : j ∈ ctx.C
  · simp [hj, share_rSimOf hT s σDummy ((ctx.T_spec hC).1 hj)]
  · by_cases harm : (net₁.shareChan j).armed <;> simp [hj, SmtState.input, hnet₁ j, harm]

private theorem invHonest_step_dealer (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inr (.inr (.inl .stepDealer))) := by
  by_cases hds : st.hybrid.dealerSent = true
  · obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
    exact step_pure (honestProj ctx hT)
      (st' := { st with net := flushSharesNet ctx.dealer ctx.codec (List.finRange n) st.net })
      (.inr (.inl .ack))
      (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
      (by simp [honestProj, honestHybridOf, honestNetOf, hd, hds, hsub, hsim,
        flushSharesNet_overrideSharesNet _ s _ st.net fun j => by simp [hmsg j]])
      (by simp [simHandle_stepDealer, simStepDealer, hd, hds])
      (inv.of_netStep (by simpa [NetStepRel] using NetStepRel.refl st.net)
        (by simp) (by simp) (fun _ _ => by simp) fun _ => by simp)
  have hns : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
  have hS : simHandle ctx (.inr (.inl .stepDealer)) st =
      ProbOracleComp.query (.inr .poll) >>= simStepDealerCont ctx st := by
    simp [simHandle_stepDealer, simStepDealer, hd, hns]
  cases hsub : stF.submitted with
  | none =>
    exact step_poll_ret (honestProj ctx hT) .stepDealer (simStepDealerCont ctx st)
      (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
      (by simp [honestProj, honestHybridOf, honestNetOf, hd, hns, hsub])
      hS (by simp [simStepDealerCont, VSSState.status, hsub]) inv
  | some s =>
    obtain ⟨-, hchk, -, hcb0, hres0, hch⟩ := inv.notSent hds
    let fSim : (↥ctx.T → F) → ctx.FullR × ctx.SState := fun σT =>
      let σ : Fin n → F := fun j => if hj : j ∈ ctx.T then σT ⟨j, hj⟩ else 0
      (.inr (.inl .ack), ⟨{ st.hybrid with dealerSent := true }, sendSharesNet ctx.dealer ctx.codec
        σ (List.finRange n) (ctx.netIn ctx.dealer (.sendCommit
          (Shamir.Feldman.interpCoeffCommitOfShares ctx.params ctx.g ctx.T (s • ctx.g) σT))
            st.net).2, some σ⟩)
    have hR : Machine.closeEval ((ctx.idealM.handle (.inr (.inr (.inl .stepDealer)))).run (st, stF))
        = (ProbComp.uniform (↥ctx.T → F)).eval.map fun σT => ((fSim σT).1, (fSim σT).2, stF) :=
      (step_poll_eval _ hS (by
        simp only [simStepDealerCont, VSSState.status, hsub, Option.map_some]
        exact (ProbOracleComp.runWith_sample_bind _ _ _ stF).trans <|
          (congrArg (PMF.bind _) (funext fun _ => ProbOracleComp.runWith_pure _ _ _)).trans
            (PMF.bind_pure_comp _ _))).trans (PMF.map_comp _ _ _)
    refine ⟨(PMF.pure_bind _ _).trans ((closeEval_real_stepDealer ctx.dealer ctx.params ctx.g
        ctx.codec ctx.κ ctx.C _ _).trans ?_), fun y hy => ?_⟩
    · simp only [hd, hns, hsub, hR, honestHybridOf, honestNetOf, Bool.false_eq_true, ↓reduceIte,
        PMF.pure_map, ProbComp.eval_uniform, ← Shamir.uniformOfFintype_map_interpCoeffs ctx.params
        hT s, PMF.map_comp, Function.comp_def, fSim]
      refine (congrArg (PMF.map · _) (funext fun σT => ?_)).trans (PMF.map_comp _ _ _).symm
      obtain ⟨hr_eq, hc_eq, hsend, -⟩ := sendDummy_facts (hT := hT) hC s σT st.net hch
      simp only [hr_eq, stepDealerWithRand, ← hc_eq, hsend]
      exact congrArg (Sum.inr (Sum.inl VSSHybridNetR.ack), ·)
        (by simp [honestProj, honestHybridOf, honestNetOf, hsub, hchk])
    · obtain ⟨σT, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
      obtain ⟨-, hcb_eq, -, hmsg⟩ := sendDummy_facts (hT := hT) hC s σT st.net hch
      dsimp only [fSim, VSSCtx.netIn, VSSNetState.onInput]
      exact { inv with
        notSent := nofun
        sentOk := fun _ => ⟨s, _, hsub, rfl, hcb_eq ▸ by
          simp [BroadcastState.onInput, hcb0, inv.commitHonest.outcome_eq_none hcb0],
          fun j => (hmsg j).trans (by by_cases hj : j ∈ ctx.T <;> simp [hj])⟩
        commitHonest := by
          simpa using inv.commitHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
        resolveHonest := by simpa using inv.resolveHonest
        notResolved := fun hn => by simpa using inv.notResolved hn
        resolveSubmitted := fun _ hr => by simp [hres0] at hr
        complainHonest := fun j hj => by simpa using inv.complainHonest j hj }

private theorem invHonest_step_partyCheck (hd : ctx.dealer ∉ ctx.C) (i : Fin n) (hi : i ∉ ctx.C)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    (hchkF : st.hybrid.checked i = false) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  let r2 := (ctx.netIn i .recvShare st.net).2
  have hm2 : NetStepRel st.net r2 := vssNet_onInput_broadcastStepRel _ _ _ _ _
  have hInv2 : InvHonest ctx hT { st with net := r2 } stF :=
    inv.of_netStep hm2 rfl rfl (fun _ _ => rfl) fun j => by
      by_cases hji : j = i <;> simp [r2, VSSCtx.netIn, VSSNetState.onInput, SmtState.input, hji]
  obtain ⟨hpc1, hp | ⟨Cv, hp⟩⟩ := honestBcast_commit_poll_cases (ctx := ctx) i inv.commitHonest
  · exact step_check (honestProj ctx hT) i hi
      (by simp [honestProj, stepPartyCheckPure, honestHybridOf, hchkF, hp, honestNetOf_recvShare hi,
        r2, VSSCtx.netIn])
      (by simp [simStepPartyCheck, hi, hchkF, hd, hp, r2, VSSCtx.netIn]) hInv2
  have hds := inv.sent_of_commit (hpc1 hp)
  obtain ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
  let r := rSimOf ctx hT s σT
  have hrecv (b : Bool) (hdel : (st.net.shareChan i).delivered = b) :
      ((honestNetOf ctx hT st.hybrid.dealerSent stF.submitted st.simTShares st.net).onInput
          ctx.dealer ctx.codec i .recvShare).1 =
        (if b then some (.shareOut (ctx.codec.enc (Shamir.share ctx.params r s i))) else none) ∧
      (st.net.onInput ctx.dealer ctx.codec i .recvShare).1 =
        (if b then some (.shareOut (ctx.codec.enc (if i ∈ ctx.T then σT i else 0))) else none) :=
    by cases b <;> simp [honestNetOf, hds, hsub, hsim, overrideSharesNet, VSSNetState.onInput, hi,
      r, SmtState.input, hmsg i, hdel]
  cases hdel : (st.net.shareChan i).delivered
  · exact step_check (honestProj ctx hT) i hi
      (by simp [honestProj, stepPartyCheckPure, honestHybridOf, hchkF, hp, honestNetOf_recvShare hi,
        (hrecv false hdel).1, r2, VSSCtx.netIn])
      (by simp [simStepPartyCheck, hi, hchkF, hd, hp, (hrecv false hdel).2, r2, VSSCtx.netIn]) hInv2
  · have hCeq : Cv = Shamir.Feldman.commit ctx.params ctx.g r s := by grind [hpc1 hp]
    let r3 := (ctx.netIn i (.sendComplain false) r2).2
    let st' : ctx.SState :=
      ⟨{ st.hybrid with checked := Function.update st.hybrid.checked i true }, r3, st.simTShares⟩
    have hm3 : NetStepRel st.net r3 := hm2.trans (vssNet_onInput_broadcastStepRel _ _ _ _ _)
    refine step_check (honestProj ctx hT) i hi (st' := st') ?_
      (by simp [simStepPartyCheck, hi, hchkF, hd, hp, (hrecv true hdel).2, r2, r3, st',
        VSSCtx.netIn])
      { hInv2 with
        notSent := fun hn => False.elim (hn hds)
        resolveSubmitted := fun rm hr =>
          let ⟨σ', hsim', hks, hrm⟩ := inv.resolveSubmitted rm hr
          let ⟨hks', hfn⟩ := hm3.complainOutcome_eq hks
          ⟨σ', hsim', hks', hrm.trans (funext fun j => by rw [congrFun hfn j])⟩
        complainHonest := fun j hj => by
          simp only [st', r3, r2, VSSCtx.netIn, VSSNetState.onInput]
          rcases eq_or_ne j i with rfl | hji
          · obtain ⟨hb, hsub0, -⟩ := inv.complainHonest j hj
            refine ⟨by simpa using hb.of_stepRel (broadcastStepRel_onInput _ _ _ _),
              .inr (hsub0.elim (fun h => by simp [BroadcastState.onInput, h, hb.outcome_eq_none h])
                fun h => by simp [BroadcastState.onInput, h]),
              fun _ => by simp⟩
          · simpa [hji] using inv.complainHonest j hj
        dealChecked := fun j hj hdt => (eq_or_ne j i).elim (fun h => by simp [st', h])
          fun hji => by simpa [st', hji] using inv.dealChecked j hj hdt }
    simp only [honestProj, stepPartyCheckPure, honestHybridOf, hchkF, Bool.false_eq_true,
      ↓reduceIte, VSSNetState.onInput_pollCommit_snd, honestNetOf_pollCommit, hp,
      honestNetOf_recvShare hi, (hrecv true hdel).1, ShareCodec.dec_enc, hCeq,
      Shamir.Feldman.verifyShare_commit, honestNetOf_bcast_snd (x := .sendComplain false) trivial,
      r2, r3, st', VSSCtx.netIn]
    simp only [hds, hsub, hsim, ↓reduceIte, Prod.mk.injEq, VSSHybridState.mk.injEq, true_and,
      and_true, r]
    funext j
    by_cases hji : j = i <;> simp [hji]

private theorem pollComplainMap_true_mem_corrupt {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) {i j : Fin n} {compl : Fin n → Option Bool}
    (hpc : pollComplainMap i st.net = some compl) (hj : compl j = some true) : j ∈ ctx.C := by
  obtain ⟨hk, hkeq⟩ := pollComplainMap_props i hpc
  have hjk := congrFun hkeq j
  by_contra hjC
  obtain ⟨v, ho'⟩ := Option.isSome_iff_exists.mp (hk j)
  obtain ⟨m, hm, rfl⟩ := (inv.complainHonest j hjC).1.2 v ho'
  rw [hj, ho', Option.getD_some] at hjk
  obtain rfl : m = true := Option.some.inj hjk.symm
  rcases (inv.complainHonest j hjC).2.1 with hs | hs <;> simp [hs] at hm

private theorem invHonest_step_dealerResolve (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) (hds : st.hybrid.dealerSent = true)
    (hdr0 : st.hybrid.dealerResolved = false) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl .stepDealerResolve))) := by
  obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
  by_cases hact : ∃ compl, pollComplainMap ctx.dealer st.net = some compl ∧ hasComplaint compl
  · obtain ⟨compl, hpc, hc⟩ := hact
    let resMap : Fin n → Option F := fun j => if compl j == some true then some (σT j) else none
    let r' := (ctx.netIn ctx.dealer (.sendResolve resMap) st.net).2
    have hres_eq : (fun j => if compl j = some true then
        some (Shamir.share ctx.params (rSimOf ctx hT s σT) s j) else none) = resMap :=
      funext fun j => by
        by_cases hj : compl j = some true
        · have hmem := (ctx.T_spec hC).1 (pollComplainMap_true_mem_corrupt inv hpc hj)
          simp [resMap, hj, share_rSimOf hT s σT hmem]
        · simp [resMap, hj]
    have hsub0 := inv.notResolved (by simp [hdr0])
    obtain ⟨hks, hcompl⟩ := pollComplainMap_props ctx.dealer hpc
    exact step_resolve (honestProj ctx hT) hd
      (st' := { st with hybrid := { st.hybrid with dealerResolved := true }, net := r' })
      (by simp [honestProj, stepDealerResolvePure, honestHybridOf, hds, hdr0, hsub, hsim, hpc,
        hc, hres_eq, honestNetOf_bcast_snd (x := .sendResolve resMap) trivial, r', VSSCtx.netIn])
      (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hc, resMap, r', VSSCtx.netIn])
      { inv with
        notSent := fun hn => False.elim (hn hds)
        notResolved := fun hn => False.elim (hn rfl)
        resolveHonest := by
          simpa [r', VSSCtx.netIn, VSSNetState.onInput] using
            inv.resolveHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
        resolveSubmitted := fun rm hrm => ⟨σT, hsim, hks, Option.some.inj (hrm.symm.trans (by
          simp [r', VSSCtx.netIn, VSSNetState.onInput, BroadcastState.onInput, hsub0,
            inv.resolveHonest.outcome_eq_none hsub0, resMap, hcompl, beq_iff_eq]))⟩ }
  · rcases hpc : pollComplainMap ctx.dealer st.net with _ | compl
    · exact step_resolve (honestProj ctx hT) hd
        (by simp [honestProj, stepDealerResolvePure, honestHybridOf, hds, hdr0, hsub, hsim, hpc])
        (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc]) inv
    · have hcF : hasComplaint compl = false :=
        Bool.eq_false_iff.mpr fun h => hact ⟨compl, hpc, h⟩
      exact step_resolve (honestProj ctx hT) hd
        (by simp [honestProj, stepDealerResolvePure, honestHybridOf, hds, hdr0, hsub, hsim, hpc,
          hcF])
        (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hcF]) inv

private theorem finishDeal_honest_cases {i : Fin n} (hi : i ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) (hdoN : st.hybrid.dealOut i = none) :
    ctx.stepFin i (honestHybridOf ctx hT st stF)
        (honestNetOf ctx hT st.hybrid.dealerSent stF.submitted st.simTShares st.net) =
      honestProj ctx hT ({ st with hybrid := (ctx.stepFin i st.hybrid st.net).1 }, stF) ∧
    (ctx.stepFin i st.hybrid st.net = (st.hybrid, st.net) ∨
      ∃ s σT, st.hybrid.dealerSent = true ∧ stF.submitted = some s ∧ st.simTShares = some σT ∧
        st.hybrid.checked i = true ∧ (ctx.stepFin i st.hybrid st.net).1.dealOut i = some true ∧
        (ctx.stepFin i st.hybrid st.net).1.dealCommit i =
          some (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s)) := by
  obtain ⟨hcp1, hrc_cases⟩ := honestBcast_commit_poll_cases (ctx := ctx) i inv.commitHonest
  obtain ⟨hpr1, hrr_cases⟩ := honestBcast_poll_map_cases (sender := ctx.dealer) (i := i)
    inv.resolveHonest (f := VSSSubOut.resolveOut) fun _ _ => VSSSubOut.resolveOut.inj
  have hrr_eq : ((honestNetOf ctx hT st.hybrid.dealerSent stF.submitted st.simTShares
        st.net).onInput ctx.dealer ctx.codec i .pollResolve).1 =
      (st.net.onInput ctx.dealer ctx.codec i .pollResolve).1 :=
    honestNetOf_map_eq hT st.hybrid.dealerSent stF.submitted st.simTShares st.net
      (fun net => (net.onInput ctx.dealer ctx.codec i .pollResolve).1) fun _ _ _ => rfl
  simp only [VSSCtx.stepFin, stepFinishDealPure, honestProj, honestHybridOf, hdoN,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, VSSNetState.onInput_pollCommit_snd,
    honestNetOf_pollCommit, honestNetOf_pollComplainMap]
  rcases hrc_cases with hrc | ⟨Cv, hrc⟩
  · simp [hrc]
  have hds := inv.sent_of_commit (hcp1 hrc)
  obtain ⟨s, σT, hsub, hsim, hcb, _⟩ := inv.sentOk hds
  obtain rfl : Cv = Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s := by
    grind [hcp1 hrc]
  simp only [hrc]
  cases hpc : pollComplainMap i st.net with
  | none => simp
  | some compl =>
    obtain ⟨⟨-, hout⟩, hsub', hchk⟩ := inv.complainHonest i hi
    replace hchk := hchk <| hsub'.resolve_left fun hn => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((pollComplainMap_props i hpc).1 i)
      obtain ⟨_, hm, _⟩ := hout v hv
      simp [hn] at hm
    cases hhc : hasComplaint compl with
    | false =>
      exact ⟨by simp [hhc], Or.inr ⟨s, σT, hds, hsub, hsim, hchk, by simp [hhc], by simp [hhc]⟩⟩
    | true =>
      have hci : (compl i == some true) = false := Bool.eq_false_iff.mpr fun h =>
        hi (pollComplainMap_true_mem_corrupt inv hpc (beq_iff_eq.mp h))
      simp only [hhc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finishDealOfReplies, hrr_eq,
        VSSNetState.onInput_pollResolve_snd]
      rcases hrr_cases with hrr | ⟨rm, hrr⟩
      · simp [show (st.net.onInput ctx.dealer ctx.codec i .pollResolve).1 = none from hrr]
      · have hrr' : (st.net.onInput ctx.dealer ctx.codec i .pollResolve).1 =
            some (.resolveOut (.delivered (some rm))) := hrr
        obtain ⟨σT', hsim', _, hrm⟩ := inv.resolveSubmitted rm (hpr1 hrr)
        obtain rfl : σT' = σT := Option.some.inj (hsim'.symm.trans hsim)
        have hvr : validResMap ctx.params ctx.g
            (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT') s) compl rm = true := by
          rw [validResMap, List.all_eq_true]
          intro j _
          by_cases hc : compl j = some true
          · have hrmj : rm j = some (σT' j) := by
              simp [hrm, ← congrFun (pollComplainMap_props i hpc).2 j, hc]
            simp [hc, hrmj, ← share_rSimOf hT s σT'
              ((ctx.T_spec hC).1 (pollComplainMap_true_mem_corrupt inv hpc hc)),
              Shamir.Feldman.verifyShare_commit]
          · simp [hc]
        exact ⟨by simp [hrr', hvr, hci],
          Or.inr ⟨s, σT', hds, hsub, hsim', hchk, by simp [hrr', hvr], by simp [hrr', hvr]⟩⟩

private theorem invHonest_step_finishDeal (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) (i : Fin n) (hi : i ∉ ctx.C)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    (hdoN : st.hybrid.dealOut i = none) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  obtain ⟨heq, hcases⟩ := finishDeal_honest_cases hi hC inv hdoN
  rcases hcases with hp_eq | ⟨s, σT, hds, hsub, _, hchk, hp, hcom⟩
  · exact step_fin_pure (honestProj ctx hT) i hi hdoN (by simp [hp_eq, hdoN]) heq
      (by simpa [hp_eq] using inv)
  obtain ⟨hfs, hfr, -, -, hfc, -, -, hoo, hfo, -⟩ :=
    stepFinishDealPure_fields ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
  let stF' : VSSState n F :=
    { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered }
  exact step_fin_backdoor (honestProj ctx hT) i hi hdoN hp .finalizeDeal (by simp [hd])
    (stF' := stF') heq
    (by
      rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hdoF⟩
      · simp [VSSState.onBackdoor, hsub, hd, inv.corruptEq, h0, stF']
      · simp [VSSState.onBackdoor, hsub, hdoF, Option.some.inj (hs'.symm.trans hsub), stF'])
    { inv with
      toSharedOpenInv := inv.toSharedOpenInv.deliverDeal hoo
        (fun j hji => ⟨(hfo j hji).1, (hfo j hji).2.1⟩) hp
        (fun x hx => by rcases inv.dealOutcomeSync with h0 | ⟨_, _, _⟩ <;> grind) nofun
        fun _ => ⟨_, s, hcom, rfl, Shamir.Feldman.commit_zero ctx.params ctx.g
          (rSimOf ctx hT s σT) s⟩
      notSent := fun hn => False.elim (hn (hfs.trans hds))
      sentOk := fun _ => inv.sentOk hds
      notResolved := fun hn => inv.notResolved (hfr ▸ hn)
      complainHonest := fun j hj => by simpa [VSSCtx.stepFin, hfc] using inv.complainHonest j hj
      dealOutcomeSync := Or.inr ⟨s, hsub, rfl⟩
      dealChecked := fun j hj hdt => by
        rcases eq_or_ne j i with rfl | hji
        · exact congrFun hfc j ▸ hchk
        · exact congrFun hfc j ▸ inv.dealChecked j hj ((hfo j hji).1 ▸ hdt) }

private theorem invHonest_step_open_active (hd : ctx.dealer ∉ ctx.C) (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    (hi : i ∉ ctx.C) (hos : st.hybrid.openSent i = false) (hdo : st.hybrid.dealOut i = some true)
    (hmem : i ∈ stF.openReqs) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepOpen i)))) := by
  have hchk := inv.dealChecked i hi hdo
  have hds := inv.sent_of_dealOut hi hdo
  obtain ⟨s, σT, hsub, hsim, -, -⟩ := inv.sentOk hds
  obtain ⟨_, v, -, hv, -⟩ := inv.dealTrueOk i hi hdo
  have hdoF : stF.dealOutcome = some (some s) := by
    rcases inv.dealOutcomeSync with h0 | ⟨_, _, _⟩ <;> grind
  let r := rSimOf ctx hT s σT
  exact step_open_poll (honestProj ctx hT) i hi hos hdo
    (st' := { st with
      hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
      net := (ctx.netIn i (.sendOpen (Shamir.share ctx.params r s i)) st.net).2 })
    (by simp [honestProj, stepOpenPure, honestHybridOf, hi, hmem, hos, hdo, hds, hsub, hsim, hchk,
      honestNetOf_bcast_snd (x := .sendOpen (Shamir.share ctx.params r s i)) trivial, r,
      VSSCtx.netIn])
    (by simp [simOpenCont, VSSState.status, inv.openReqHonest ⟨i, hi, hmem⟩, hdoF, hmem, hd, hsim,
      hT, r, rSimOf])
    { inv with notSent := fun hn => False.elim (hn hds) }

end WithHT

/-- Exact `0`-error execution equality in the honest-dealer regime (`dealer ∉ C` and
`C.card ≤ params.threshold`). -/
theorem eval_exec_vssProtocol_eq_ideal_honest (hg : ctx.g ≠ 0) (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {α : Type}
    (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR) α) :
    (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  have hT := (ctx.T_spec hC).2
  exact eval_exec_vssProtocol_eq_of_ops hg (invHonest_openOps (hT := hT))
    (by simp [honestProj, honestHybridOf, honestNetOf])
    (invHonest_init (hT := hT) hd)
    (fun m _ _ inv hd' => invHonest_step_party_deal hd' m inv)
    (fun _ _ inv hd' => invHonest_step_dealer hd' hC inv)
    (fun i _ _ inv hi hchk => invHonest_step_partyCheck hd i hi inv hchk)
    (fun _ _ inv hd' hds hdr => invHonest_step_dealerResolve hd' hC inv hds hdr)
    (fun i _ _ inv hi hdn => invHonest_step_finishDeal hd hC i hi inv hdn)
    (fun i _ _ inv hi hos hdo hmem => invHonest_step_open_active hd i inv hi hos hdo hmem)
    (fun subQ _ _ inv => invHonest_step_subNet hd subQ inv) program

end HonestKernel

end Cslib.Crypto.Protocols.UC.UCVSS.Internal
