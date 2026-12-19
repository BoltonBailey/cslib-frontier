/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Realize.Internal.Kernel

/-!
# Corrupt-Dealer Kernel Intertwining for `UCVSS` (`dealer ∈ C`)

Internal corrupt-dealer realization proof under `Cslib.Crypto.Protocols.UC.UCVSS.Internal`
(privately imported by `CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Realize.lean`).
Shows exact `0`-error execution equality between `vssProtocol` and `(fvssCommitted, vssSim)`
whenever `dealer ∈ C` and `params.threshold + C.card < n`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.Internal.eval_exec_vssProtocol_eq_ideal_corrupt`: exact
  `0`-error execution equality in the corrupt-dealer regime (`dealer ∈ C`,
  `params.threshold + C.card < n`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS.Internal

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Crypto.Protocols.UC

section CorruptKernel

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  {ctx : VSSCtx n F G}

private def netAborted (ctx : VSSCtx n F G) (stN : ctx.NState) : Prop :=
  stN.commitBcast.outcome = some none ∨
    ∃ C_vec, stN.commitBcast.outcome = some (some C_vec) ∧
      (∃ k, (stN.complainBcast k).outcome = some (some true)) ∧
      (stN.resolveBcast.outcome = some none ∨
        ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
          (∀ k, (stN.complainBcast k).outcome.isSome) ∧
          ¬validResMap ctx.params ctx.g C_vec
            (fun k => (stN.complainBcast k).outcome.getD none) rm)

private def netCommitted (ctx : VSSCtx n F G) (stN : ctx.NState)
    (C_vec : Fin (ctx.params.threshold + 1) → G) : Prop :=
  stN.commitBcast.outcome = some (some C_vec) ∧
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
    let compl := fun k => (stN.complainBcast k).outcome.getD none
    (¬hasComplaint compl ∨ ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
      validResMap ctx.params ctx.g C_vec compl rm = true)

private theorem netAborted_mono {s₁ s₂ : ctx.NState} (hm : NetStepRel s₁ s₂)
    (h : netAborted ctx s₁) : netAborted ctx s₂ := by
  rcases h with h0 | ⟨Cv, hC, ⟨k, hk⟩, hr0 | ⟨rm, hrm, hks, hbad⟩⟩
  · exact Or.inl (hm.1.outcome_mono none h0)
  · exact Or.inr ⟨Cv, hm.1.outcome_mono _ hC, ⟨k, (hm.2.1 k).outcome_mono _ hk⟩,
      Or.inl (hm.2.2.outcome_mono none hr0)⟩
  · obtain ⟨hks', hfn⟩ := hm.complainOutcome_eq hks
    exact Or.inr ⟨Cv, hm.1.outcome_mono _ hC, ⟨k, (hm.2.1 k).outcome_mono _ hk⟩,
      Or.inr ⟨rm, hm.2.2.outcome_mono _ hrm, hks', hfn ▸ hbad⟩⟩

private theorem netCommitted_mono {s₁ s₂ : ctx.NState} {Cv : Fin (ctx.params.threshold + 1) → G}
    (hm : NetStepRel s₁ s₂) (h : netCommitted ctx s₁ Cv) : netCommitted ctx s₂ Cv :=
  let ⟨hC, hks, hok⟩ := h
  let ⟨hks', hfn⟩ := hm.complainOutcome_eq hks
  ⟨hm.1.outcome_mono _ hC, hks',
    hfn ▸ hok.imp id fun ⟨rm, hrm, hval⟩ => ⟨rm, hm.2.2.outcome_mono _ hrm, hval⟩⟩

private theorem not_netAborted_of_netCommitted {stN : ctx.NState}
    {Cv : Fin (ctx.params.threshold + 1) → G}
    (hc : netCommitted ctx stN Cv) (ha : netAborted ctx stN) : False := by
  rcases hc with ⟨hC, _, hok⟩
  rcases ha with h0 | ⟨Cv', hC', ⟨k, hk⟩, hres⟩
  · grind
  · obtain rfl : Cv = Cv' := by grind
    have hcomp : hasComplaint (fun j => (stN.complainBcast j).outcome.getD none) = true :=
      List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases hok with hnc | ⟨rm, hrm, hval⟩
    · exact hnc hcomp
    · rcases hres with hr0 | ⟨rm', hrm', _, hbad⟩ <;> grind

private def HonestComplainBcastInv (ctx : VSSCtx n F G) (j : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) : Prop :=
  HonestBcast (stN.complainBcast j) ∧
    (!stH.checked j →
      (stN.complainBcast j).submitted = none ∧ (stN.complainBcast j).outcome = none ∧
        stH.partyShare j = none) ∧
    ((stN.complainBcast j).submitted = some false →
      ∃ Cv σ, stN.commitBcast.outcome = some (some Cv) ∧
        stH.partyShare j = some σ ∧ Shamir.Feldman.verifyShare ctx.params ctx.g Cv j σ)

private def vssProj (ctx : VSSCtx n F G) : ctx.Proj := fun s =>
  ({ s.1.hybrid with
      openReq := fun j => if j ∈ ctx.C then s.1.hybrid.openReq j else decide (j ∈ s.2.openReqs) },
    s.1.net)

private structure InvCorrupt (ctx : VSSCtx n F G)
    (st : ctx.SState) (stF : VSSState n F) : Prop extends SharedOpenInv ctx st stF where
  complainHonest : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j st.hybrid st.net
  dealAbortNet : stF.dealOutcome = some none → netAborted ctx st.net
  dealOkNet : ∀ v, stF.dealOutcome = some (some v) →
    ∃ Cv, netCommitted ctx st.net Cv ∧ v • ctx.g = Cv 0

private theorem invCorrupt_init : InvCorrupt ctx { net := ctx.initNet } { corrupt := ctx.C } :=
  ⟨SharedOpenInv.init, fun _ hj => ⟨HonestBcast.init hj, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩,
    nofun, nofun⟩

private theorem invCorrupt_openOps (hd : ctx.dealer ∈ ctx.C) :
    SharedOpenOps ctx (InvCorrupt ctx) (vssProj ctx) where
  toShared inv := inv.toSharedOpenInv
  proj_eq _ _ _ := ⟨fun h _ => (h hd).elim, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.insertOpenReq hv hdd }, by
      dsimp only [vssProj]
      congr 2
      exact update_openReq_insert ctx.C _ _ hi⟩
  deliverOpen inv _ _ hv hw :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.deliverOpen hv hw }, rfl⟩

private theorem invCorrupt_of_netStep {st : ctx.SState} {stF : VSSState n F}
    (inv : InvCorrupt ctx st stF) {stH' : ctx.HState} {stN' : ctx.NState}
    (hm : NetStepRel st.net stN') (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH' stN')
    (hoo : stH'.openOut = st.hybrid.openOut) (hdo : stH'.dealOut = st.hybrid.dealOut)
    (hdc : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true →
      stH'.dealCommit j = st.hybrid.dealCommit j) :
    InvCorrupt ctx { st with hybrid := stH', net := stN' } stF :=
  { inv with
    dealtMem := hdo ▸ inv.dealtMem, dealFalseAbort := hdo ▸ inv.dealFalseAbort
    dealTrueOk := fun j hj hd =>
      let ⟨Cv, v, hdc', hdo', hvg⟩ := inv.dealTrueOk j hj (hdo ▸ hd)
      ⟨Cv, v, (hdc j hj (hdo ▸ hd)).trans hdc', hdo', hvg⟩
    openOutSync := hoo ▸ inv.openOutSync, complainHonest := hc
    dealAbortNet := fun h => netAborted_mono hm (inv.dealAbortNet h)
    dealOkNet := fun v hv => let ⟨Cv, hnc, hvg⟩ := inv.dealOkNet v hv
      ⟨Cv, netCommitted_mono hm hnc, hvg⟩ }

private theorem honestComplainBcastInv_of_unchanged {j : Fin n} {stH stH' : ctx.HState}
    {stN stN' : ctx.NState} (h : HonestComplainBcastInv ctx j stH stN)
    (hc : stH'.checked j = stH.checked j)
    (hp : (stN.complainBcast j).outcome ≠ some (some true) → stH'.partyShare j = stH.partyShare j)
    (hcb : stN'.complainBcast j = stN.complainBcast j)
    (hcm : ∀ v, stN.commitBcast.outcome = some v → stN'.commitBcast.outcome = some v) :
    HonestComplainBcastInv ctx j stH' stN' :=
  let ⟨⟨hsc, hout⟩, hbef, hsub⟩ := h
  ⟨⟨hcb ▸ hsc, hcb ▸ hout⟩,
   fun hchk => let ⟨a, b, c⟩ := hbef (hc ▸ hchk)
    ⟨hcb ▸ a, hcb ▸ b, (hp (by simp [b])).trans c⟩,
   fun hsf => let ⟨Cv, σ, hCv, hps, hv⟩ := hsub (hcb ▸ hsf)
    ⟨Cv, σ, hcm (some Cv) hCv, (hp fun hco => by
      obtain ⟨_, _, _⟩ := hout (some true) hco
      grind).trans hps, hv⟩⟩

private theorem honestComplainBcastInv_stepRouted (subQ : ctx.SubQ) {stH : ctx.HState}
    {stN : ctx.NState} {j : Fin n} (hj : j ∉ ctx.C) (h : HonestComplainBcastInv ctx j stH stN) :
    HonestComplainBcastInv ctx j stH (ctx.stepNet subQ stN).2 :=
  let ⟨hb0, hbef, hsubF⟩ := h
  let hnet := netStepRel_stepRouted (ctx := ctx) subQ stN
  let hb' := hb0.of_stepRel (hnet.2.1 j)
  let hcb := stepRouted_complainBcast_submitted (ctx := ctx) (stN := stN) subQ hj
  ⟨hb', fun hchk => let ⟨h1, _, h3⟩ := hbef hchk
      ⟨hcb.trans h1, hb'.outcome_eq_none (hcb.trans h1), h3⟩,
    fun hsf => let ⟨Cv, σ, hCv, hps, hv⟩ := hsubF (hcb.symm.trans hsf)
      ⟨Cv, σ, hnet.1.outcome_mono (some Cv) hCv, hps, hv⟩⟩

private theorem stepPartyCheckPure_props (i : Fin n) (stH : ctx.HState) (stN : ctx.NState)
    (hchk : stH.checked i = false) (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH stN) :
    let p := stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i stH stN
    (∃ c ps, p.1 = { stH with checked := c, partyShare := ps }) ∧ NetStepRel stN p.2 ∧
      ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j p.1 p.2 := by
  simp only [stepPartyCheckPure, hchk, Bool.false_eq_true, ↓reduceIte,
    VSSNetState.onInput_pollCommit_snd]
  have h12 : NetStepRel stN (ctx.netIn i .recvShare stN).2 :=
    vssNet_onInput_broadcastStepRel ctx.dealer ctx.codec i .recvShare stN
  have hnone : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH (ctx.netIn i .recvShare stN).2 :=
    fun j hj => honestComplainBcastInv_of_unchanged (hc j hj) rfl (fun _ => rfl) rfl (fun _ => id)
  rcases hrc : (ctx.netIn i .pollCommit stN).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  rcases (ctx.netIn i .recvShare stN).1 with
    _ | ⟨_ | w | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  have leaf (b : Bool) (ps : Fin n → Option F) (hps : ∀ j ≠ i, ps j = stH.partyShare j)
      (hb : b = false → ∃ σ, ps i = some σ ∧ Shamir.Feldman.verifyShare ctx.params ctx.g Cv i σ) :
      let s' := (ctx.netIn i (.sendComplain b) (ctx.netIn i .recvShare stN).2).2
      let h' := { stH with checked := Function.update stH.checked i true, partyShare := ps }
      (∃ c ps', h' = { stH with checked := c, partyShare := ps' }) ∧ NetStepRel stN s' ∧
        ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j h' s' := by
    refine ⟨⟨_, _, rfl⟩, h12.trans (vssNet_onInput_broadcastStepRel _ _ _ _ _), fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨hb0, hbef, -⟩ := hc j hj
      obtain ⟨h1, h2, -⟩ := hbef (by simp [hchk])
      refine ⟨by simpa [VSSNetState.onInput] using
          hb0.of_stepRel (broadcastStepRel_onInput j j (.broadcast b) (stN.complainBcast j)),
        fun hfalse => by simp at hfalse, fun hsf => ?_⟩
      obtain ⟨σ, hσ, hv⟩ := hb <| Option.some.inj
        (by simpa [VSSNetState.onInput, BroadcastState.onInput, h1, h2] using hsf.symm)
      exact ⟨Cv, σ, by grind [VSSNetState.onInput], hσ, hv⟩
    · exact honestComplainBcastInv_of_unchanged (hc j hj) (by simp [hji])
        (fun _ => hps j hji) (by simp [VSSNetState.onInput, hji]) (fun _ => id)
  dsimp only
  cases ctx.codec.dec w with
  | none => exact leaf true stH.partyShare (fun _ _ => rfl) nofun
  | some σ =>
    dsimp only
    split_ifs with hv
    · exact leaf false _ (fun j hji => Function.update_of_ne hji _ _) fun _ => ⟨σ, by simp, hv⟩
    · exact leaf true stH.partyShare (fun _ _ => rfl) nofun

private theorem verifyShare_honestShareAtDeal {i : Fin n} {stH : ctx.HState} {stN : ctx.NState}
    {Cv : Fin (ctx.params.threshold + 1) → G} {compl : Fin n → Option Bool}
    (hCv : stN.commitBcast.outcome = some (some Cv)) (hpc : pollComplainMap i stN = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm))) ∧
        validResMap ctx.params ctx.g Cv compl rm = true)
    {k : Fin n} (hk : HonestComplainBcastInv ctx k stH stN) :
    Shamir.Feldman.verifyShare ctx.params ctx.g Cv k (honestShareAtDeal ctx i stH stN k) := by
  obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc
  obtain ⟨⟨-, hout⟩, -, hsub⟩ := hk
  obtain ⟨v, ho⟩ := Option.isSome_iff_exists.mp (hks k)
  obtain ⟨b, hsb, rfl⟩ := hout v ho
  have hck : compl k = some b := by simp [hcompl, ho]
  simp only [honestShareAtDeal, VSSCtx.netIn, VSSNetState.onInput_pollCommit_snd, hpc,
    Option.getD_some, hck]
  cases b
  · obtain ⟨Cv', σ, hCv', hps, hver⟩ := hsub hsb
    obtain rfl : Cv = Cv' := by grind
    simpa [hps] using hver
  · obtain ⟨rm, _, hval⟩ := hres.resolve_left <| not_not.mpr <|
      List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hck]⟩
    have hkval := (List.all_eq_true.mp hval) k (List.mem_finRange k)
    cases hrm : rm k <;> simp_all

private theorem stepFinishDealPure_some (hSum : ctx.params.threshold + ctx.C.card < n) {i : Fin n}
    {stH : ctx.HState} {stN : ctx.NState} (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH stN)
    (hdn : stH.dealOut i = none) {b : Bool} (hb : (ctx.stepFin i stH stN).1.dealOut i = some b) :
    match b with
    | false => netAborted ctx stN
    | true => ∃ Cv, (ctx.stepFin i stH stN).1.dealCommit i = some Cv ∧
        netCommitted ctx stN Cv ∧ (extractCorruptSecret ctx i stH stN) • ctx.g = Cv 0 := by
  have hauth : Shamir.authorized ctx.params (Finset.univ \ ctx.C) := by
    rw [Shamir.authorized, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  simp only [stepFinishDealPure, hdn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    VSSNetState.onInput_pollCommit_snd] at hb ⊢
  rcases hrc : (ctx.netIn i .pollCommit stN).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> simp only [hrc] at hb ⊢ <;>
    try exact (Option.some_ne_none b (hb.symm.trans hdn)).elim
  · obtain rfl : b = false := Option.some.inj (by simpa using hb.symm)
    exact Or.inl (by grind)
  · cases hpc : pollComplainMap i stN with
    | none => simp [hpc, hdn] at hb
    | some compl =>
      have hCv : stN.commitBcast.outcome = some (some Cv) := by grind
      have hExt (hres : ¬hasComplaint compl ∨
          ∃ rm, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm))) ∧
            validResMap ctx.params ctx.g Cv compl rm = true) :
          (extractCorruptSecret ctx i stH stN) • ctx.g = Cv 0 :=
        Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified ctx.params ctx.g Cv hauth _
          fun k => verifyShare_honestShareAtDeal hCv hpc hres
            (hc k.val (Finset.mem_sdiff.mp k.property).2)
      obtain ⟨hks, rfl⟩ := pollComplainMap_props i hpc
      simp only [hpc] at hb ⊢
      split_ifs at hb ⊢ with hnc
      · obtain rfl : b = true := Option.some.inj (by simpa using hb.symm)
        have hno : ¬hasComplaint (fun k => (stN.complainBcast k).outcome.getD none) := by
          simpa using hnc
        exact ⟨Cv, by simp, ⟨hCv, hks, Or.inl hno⟩, hExt (Or.inl hno)⟩
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (by simpa using hnc : hasComplaint _ = true)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks k)
      have hcomp : ∃ k, (stN.complainBcast k).outcome = some (some true) := ⟨k, by grind⟩
      dsimp only [finishDealOfReplies] at hb ⊢
      rcases hrr : (ctx.netIn i .pollResolve stN).1 with
        _ | ⟨_ | _ | _ | ⟨⟨_ | rm⟩⟩ | _⟩ <;> simp only [hrr] at hb ⊢ <;>
        try exact (Option.some_ne_none b (hb.symm.trans hdn)).elim
      · obtain rfl : b = false := Option.some.inj (by simpa using hb.symm)
        exact Or.inr ⟨Cv, hCv, hcomp, Or.inl (by grind)⟩
      · have hres : stN.resolveBcast.outcome = some (some rm) := by grind
        by_cases hval : validResMap ctx.params ctx.g Cv
            (fun k => (stN.complainBcast k).outcome.getD none) rm = true
        · simp only [hval, ↓reduceIte] at hb ⊢
          obtain rfl : b = true := Option.some.inj (by simpa using hb.symm)
          exact ⟨Cv, by simp, ⟨hCv, hks, Or.inr ⟨rm, hres, hval⟩⟩, hExt (Or.inr ⟨rm, hrr, hval⟩)⟩
        · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hb
          obtain rfl : b = false := Option.some.inj (by simpa using hb.symm)
          exact Or.inr ⟨Cv, hCv, hcomp, Or.inr ⟨rm, hres, hks, by simpa using hval⟩⟩

private theorem invCorrupt_of_deliverDeal {st : ctx.SState} {stF : VSSState n F}
    (inv : InvCorrupt ctx st stF) {stH' : ctx.HState}
    (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH' st.net)
    (hoo : stH'.openOut = st.hybrid.openOut)
    {i : Fin n} (hoth : ∀ j ≠ i, stH'.dealOut j = st.hybrid.dealOut j ∧
      stH'.dealCommit j = st.hybrid.dealCommit j)
    {b : Bool} (hp : stH'.dealOut i = some b) (val : F)
    (hspec : match b with
      | false => netAborted ctx st.net
      | true => ∃ Cv, stH'.dealCommit i = some Cv ∧ netCommitted ctx st.net Cv ∧
          val • ctx.g = Cv 0) :
    InvCorrupt ctx { st with hybrid := stH' } { stF with
      dealOutcome := some (stF.dealOutcome.getD (if b then some val else none)),
      dealtDelivered := insert i stF.dealtDelivered } := by
  cases b
  · have hno : ∀ v, stF.dealOutcome ≠ some (some v) := fun v hv =>
      not_netAborted_of_netCommitted (inv.dealOkNet v hv).choose_spec.1 hspec
    have ho : stF.dealOutcome.getD none = none := by
      rcases hdo : stF.dealOutcome with _ | _ | v <;> first | rfl | exact (hno v hdo).elim
    exact ⟨inv.toSharedOpenInv.deliverDeal hoo hoth hp
        (fun x hx => by cases x with | none => exact ho.symm | some v => exact (hno v hx).elim)
        (fun _ => ho) nofun,
      hc, fun _ => hspec, fun _ hv => by simp [ho] at hv⟩
  · obtain ⟨Cv, hdc, hnc, hval⟩ := hspec
    obtain ⟨v, ho, hvg⟩ : ∃ v, stF.dealOutcome.getD (some val) = some v ∧ v • ctx.g = Cv 0 := by
      rcases hdo : stF.dealOutcome with _ | _ | v₀
      · exact ⟨val, rfl, hval⟩
      · exact (not_netAborted_of_netCommitted hnc (inv.dealAbortNet hdo)).elim
      · obtain ⟨Cv₀, hnc₀, hv₀⟩ := inv.dealOkNet v₀ hdo
        obtain rfl : Cv = Cv₀ := by grind [hnc.1, hnc₀.1]
        exact ⟨v₀, rfl, hv₀⟩
    exact ⟨inv.toSharedOpenInv.deliverDeal hoo hoth hp (fun _ hx => by simp [hx]) nofun
        fun _ => ⟨Cv, v, hdc, ho, hvg⟩,
      hc, fun h => by simp [ho] at h,
      fun _ hu => ⟨Cv, hnc, Option.some.inj ((Option.some.inj hu).symm.trans ho) ▸ hvg⟩⟩

private theorem invCorrupt_step_finishDeal (hd : ctx.dealer ∈ ctx.C)
    (hSum : ctx.params.threshold + ctx.C.card < n) (i : Fin n) (hi : i ∉ ctx.C)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvCorrupt ctx st stF)
    (hdn : st.hybrid.dealOut i = none) :
    ctx.StepRel (InvCorrupt ctx) (vssProj ctx) st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  let p := ctx.stepFin i st.hybrid st.net
  obtain ⟨-, -, -, -, hchk, hor, -, hoo, hoth, hps⟩ :=
    stepFinishDealPure_fields ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
  have hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j p.1 st.net := fun j hj =>
    honestComplainBcastInv_of_unchanged (inv.complainHonest j hj) (congrFun hchk j)
      (fun ho => by
        rcases eq_or_ne j i with rfl | hji
        · exact not_not.mp fun hne => ho (hps hne)
        · exact (hoth j hji).2.2) rfl (fun _ => id)
  cases hp : p.1.dealOut i with
  | none =>
    exact step_fin_pure (vssProj ctx) i hi hdn hp
      (by simp [vssProj, stepFinishDealPure_openReq, hor])
      (invCorrupt_of_netStep inv (NetStepRel.refl st.net) hc hoo
        (funext fun j => by
          rcases eq_or_ne j i with rfl | hji
          · exact hp.trans hdn.symm
          · exact (hoth j hji).1)
        fun j _ hj => (hoth j fun h => by simp [h, hdn] at hj).2.1)
  | some b =>
    let val := extractCorruptSecret ctx i st.hybrid st.net
    exact step_fin_backdoor (vssProj ctx) i hi hdn hp
      (.corruptDeal (if b then some val else none)) (by cases b <;> simp [hd, val])
      (stF' := { stF with
        dealOutcome := some (stF.dealOutcome.getD (if b then some val else none))
        dealtDelivered := insert i stF.dealtDelivered })
      (by simp [vssProj, stepFinishDealPure_openReq, hor])
      (by cases hdo : stF.dealOutcome <;> simp [VSSState.onBackdoor, inv.corruptEq, hd, hdo])
      (invCorrupt_of_deliverDeal inv hc hoo (fun j hji => ⟨(hoth j hji).1, (hoth j hji).2.1⟩) hp _
        (by cases b <;> exact stepFinishDealPure_some hSum inv.complainHonest hdn hp))

/-- Exact `0`-error execution equality in the corrupt-dealer regime (`dealer ∈ C` and
`params.threshold + C.card < n`). -/
theorem eval_exec_vssProtocol_eq_ideal_corrupt (hg : ctx.g ≠ 0) (hd : ctx.dealer ∈ ctx.C)
    (hSum : ctx.params.threshold + ctx.C.card < n) {α : Type}
    (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR) α) :
    (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  refine eval_exec_vssProtocol_eq_of_ops hg (invCorrupt_openOps hd)
    (by simp [vssProj]) invCorrupt_init (fun _ _ _ _ h => (h hd).elim)
    (fun _ _ _ h => (h hd).elim) ?_ (fun _ _ _ h _ _ => (h hd).elim)
    (fun i _ _ inv hi hdn => invCorrupt_step_finishDeal hd hSum i hi inv hdn) ?_ ?_ program
  · intro i st stF inv hi hchk
    obtain ⟨⟨c, ps, hp1⟩, hm, hc⟩ :=
      stepPartyCheckPure_props i st.hybrid st.net hchk inv.complainHonest
    exact step_check (vssProj ctx) i hi (by simp [vssProj, stepPartyCheckPure_openReq, hp1])
      (by simp [simStepPartyCheck, hi, hd, hchk])
      (invCorrupt_of_netStep inv hm hc (hp1 ▸ rfl) (hp1 ▸ rfl) fun _ _ _ => hp1 ▸ rfl)
  · intro i st stF inv hi hos hdo hmem
    cases hps : st.hybrid.partyShare i with
    | none =>
      exact step_open_poll (vssProj ctx) i hi hos hdo
        (by simp [vssProj, stepOpenPure, hi, hmem, hos, hdo, hps])
        (by simp [simOpenCont, VSSState.status, hmem, hd, hps]) inv
    | some σ =>
      exact step_open_poll (vssProj ctx) i hi hos hdo
        (st' := { st with
          hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
          net := (ctx.netIn i (.sendOpen σ) st.net).2 })
        (by simp [vssProj, stepOpenPure, hi, hmem, hos, hdo, hps])
        (by simp [simOpenCont, VSSState.status, hmem, hps, hd])
        { inv with
          complainHonest := fun j hj => honestComplainBcastInv_of_unchanged
            (inv.complainHonest j hj) rfl (fun _ => rfl) rfl (fun _ => id) }
  · intro subQ st stF inv
    exact step_subNet (vssProj ctx) subQ rfl rfl
      (invCorrupt_of_netStep inv (netStepRel_stepRouted subQ st.net)
        (fun j hj => honestComplainBcastInv_stepRouted subQ hj (inv.complainHonest j hj))
        rfl rfl fun _ _ _ => rfl)

end CorruptKernel

end Cslib.Crypto.Protocols.UC.UCVSS.Internal
