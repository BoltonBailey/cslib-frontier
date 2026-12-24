/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B3a): `G₂`-to-`G₁` Step Commutation (Per-Operation Lemmas)

Establishes the per-operation deferred-sampling commutation lemmas between `ghostStep` and
`midStep false` for `ghostEvalRO`, party inputs (`storePwdFile` on a fresh salt, `serverSession`,
`clientSession`), `deliverSalt`, `deliverServerConfirm`, and `deliverClientConfirm`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_evalRO`: exact commutation for `ghostEvalRO`
  vs. `midEvalAdvRO false`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_storePwdFile_fresh`: exact single-salt
  commutation for `storePwdFile` when the sampled salt avoids `g.allROSalts`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_serverSession`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_clientSession`: exact commutation for
  `serverSession` and `clientSession`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverSalt`: exact commutation for
  `deliverSalt`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverServerConfirm`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverClientConfirm`: exact commutation
  for server and client confirmation delivery.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability Function
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared `buildMidState` preservation helpers -/

private theorem ghost_pendingRO_roMove (g : GhostState) (hq : PAKEtoAPAKEHashQuery) :
    (g.honestKeys.filter (· != hq)).filter
        (fun q => (Function.update g.fixedRO hq none q).isNone) =
      g.pendingRO.filter (· != hq) := by
  rw [GhostState.pendingRO, List.filter_filter, List.filter_filter]
  exact List.filter_congr fun q _ => by
    by_cases h : q = hq <;> simp [h, Function.update_of_ne, Bool.and_comm]

private theorem buildMidState_roLookup_none_of_notMem {outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {g : GhostState} (hinv : GhostInv C g)
    {hq : PAKEtoAPAKEHashQuery} (ha : g.e.roCache.lookup hq = none) (hk : hq ∉ g.honestKeys)
    {roFn : PAKEtoAPAKEHashQuery → Option (List Bool)}
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    (buildMidState C g roFn extras).roLookup hq = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ hlk =>
    ((buildMidState_roLookup_isSome_iff outLen κ C g hinv roFn hro extras hq).mp
      (by simp [hlk])).elim (by simp [ha]) hk

private theorem buildMidState_file_eq_of_roLk_ne {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {u : APAKEUserId}
    (hf_eq : g'.e.files u = g.e.files u)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) :
    (buildMidState C g' roFn' extras).files u = (buildMidState C g roFn extras).files u := by
  dsimp only [buildMidState]
  rw [hf_eq]
  rcases hf : g.e.files u with _ | ⟨pw', sf'⟩
  · rfl
  · have hlk := hroLk_ne _ (hinv.fileRO u pw' sf' hf)
    dsimp only [buildMidState, MidState.roLookup] at hlk
    simp only [Option.map_some, hlk]

private theorem buildMidState_client_eq_of_roLk_ne {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {sid : PAKESessionId}
    (hfs1 : g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfs0 : g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hsc : g'.e.simClients sid = g.e.simClients sid)
    (hss : g'.e.simServers sid = g.e.simServers sid)
    (hfm : g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) :
    (buildMidState C g' roFn' extras).clients sid =
      (buildMidState C g roFn extras).clients sid := by
  dsimp only [buildMidState]
  rw [hfs1, hfs0, hsc, hss, hfm]
  cases hf1 : g.e.fSessions (PAKESessionKey.mk 1 sid) with | none => rfl | some _ =>
  cases hsc' : g.e.simClients sid with | none => rfl | some cl =>
  obtain ⟨_, ⟨_, _, hfs', huid', hpw', hmem', _⟩, _⟩ := hinv.simCl sid cl hsc'
  cases Option.some.inj (hf1.symm.trans hfs')
  have hlk := hroLk_ne _ hmem'
  dsimp only [buildMidState, MidState.roLookup] at hlk
  simp only [Option.map_some, huid', hpw', Option.getD_some, hlk]

private theorem buildMidState_server_eq_of_files_eq {C : Finset (Fin 2)} {g g' : GhostState}
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {sid : PAKESessionId}
    (hss : g'.e.simServers sid = g.e.simServers sid)
    (hfs0 : g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hfs1 : g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfm : g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfile : ∀ sv, g.e.simServers sid = some sv →
      (buildMidState C g' roFn' extras).files sv.uid =
        (buildMidState C g roFn extras).files sv.uid) :
    (buildMidState C g' roFn' extras).servers sid =
      (buildMidState C g roFn extras).servers sid := by
  dsimp only [buildMidState]
  rw [hss, hfs0, hfs1, hfm, hcb]
  cases hs : g.e.simServers sid with | none => rfl | some sv =>
  simpa only [buildMidState, Option.map_some] using
    congrArg (fun f => some <| MidServerRec.mk sv.uid sv.salt ((f.map fun x => x.2.rw).getD [])
      sv.pakeStatus _ _) (hfile sv hs)

private theorem buildMidState_roMove_eq (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (hq : PAKEtoAPAKEHashQuery) (v : List Bool)
    (ha : g.e.roCache.lookup hq = none) (hqK : hq ∈ g.honestKeys)
    (roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (hval : (g.fixedRO hq).or (roFn hq) = some v)
    (hro'_hq : roFn' hq = none) (hro'_ne : ∀ q, q ≠ hq → roFn' q = roFn q)
    (rc' bh' : Bool) :
    buildMidState C
      { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := rc', eagerBlindHit := bh' } roFn' extras =
      { buildMidState C g roFn extras with
        advRO := (hq, v) :: (buildMidState C g roFn extras).advRO
        honestRO := Function.update (buildMidState C g roFn extras).honestRO hq none
        honestROKeys := (buildMidState C g roFn extras).honestROKeys.filter (· != hq) } := by
  have hhon_eq : (fun q => (Function.update g.fixedRO hq none q).or (roFn' q)) =
      Function.update (fun q => (g.fixedRO q).or (roFn q)) hq none := funext fun q => by
    by_cases hqk : q = hq <;> simp [hqk, hro'_hq, Function.update_of_ne, hro'_ne]
  have hroLk_eq : ∀ q, (((hq, v) :: g.e.roCache).lookup q).or
      ((Function.update g.fixedRO hq none q).or (roFn' q)) =
      (g.e.roCache.lookup q).or ((g.fixedRO q).or (roFn q)) := fun q => by
    by_cases hqk : q = hq
    · subst hqk
      simp [ha, hval]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk, Function.update_of_ne hqk,
        hro'_ne q hqk]
  have hperm := ghost_roOutputs_move_perm g hinv.nodupHonest
    (fun q => (g.fixedRO q).or (roFn q)) hq v hqK hval
  refine MidState.ext
    (funext fun _ => buildMidState_file_eq_of_roLk_ne hinv rfl fun q _ => hroLk_eq q)
    rfl hhon_eq rfl
    (funext fun _ => buildMidState_server_eq_of_files_eq rfl rfl rfl rfl rfl fun _ _ =>
      buildMidState_file_eq_of_roLk_ne hinv rfl fun q _ => hroLk_eq q)
    (funext fun _ => buildMidState_client_eq_of_roLk_ne hinv rfl rfl rfl rfl rfl
      fun q _ => hroLk_eq q)
    rfl ?_
  dsimp only [buildMidState]
  simp only [List.map_cons, hhon_eq, hroLk_eq, decide_eq_decide.mpr hperm.nodup_iff]
  rfl

private theorem buildMidState_eq_of_maps {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {roFn : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle}
    {svr' : PAKESessionId → Option MidServerRec}
    {cl' : PAKESessionId → Option MidClientRec}
    (hsvr : (buildMidState C g' roFn extras).servers = svr')
    (hcl : (buildMidState C g' roFn extras).clients = cl')
    (hsb : ∀ sid, (svr' sid).bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers sid).bind MidServerRec.pakeBundle)
    (hcb : ∀ sid, (cl' sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle)
    (hfi : g'.e.files = g.e.files := by rfl) (hro : g'.e.roCache = g.e.roCache := by rfl)
    (hfx : g'.fixedRO = g.fixedRO := by rfl) (hhk : g'.honestKeys = g.honestKeys := by rfl)
    (hsb' : g'.saltBad = g.saltBad := by rfl) (hbg : g'.blindGuesses = g.blindGuesses := by rfl)
    (hts : g'.blindTagS = g.blindTagS := by rfl) (htc : g'.blindTagC = g.blindTagC := by rfl) :
    { buildMidState C g roFn extras with
      servers := svr', clients := cl', pakeOrder := g'.e.pakeOrder } =
      buildMidState C g' roFn extras :=
  Eq.symm (MidState.ext (by simp [buildMidState, hfi, hro, hfx]) (by simp [buildMidState, hro])
    (by simp [buildMidState, hfx]) (by simp [buildMidState, hhk]) hsvr hcl rfl (by
      rw [buildMidState_bad_eq C g' hinv' roFn extras, buildMidState_bad_eq C g hinv roFn extras]
      simp only [hsb', hbg, hts, htc, hsvr, hcl, hsb, hcb,
        show (buildMidState C g' roFn extras).allROOutputs =
            (buildMidState C g roFn extras).allROOutputs by
          simp [buildMidState, MidState.allROOutputs, hro, hfx, hhk],
        show ∀ q, (buildMidState C g' roFn extras).roLookup q =
            (buildMidState C g roFn extras).roLookup q from fun q => by
          simp [buildMidState, MidState.roLookup, hro, hfx]]))

private theorem buildMidState_eq_of_addRO_upd {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {v : List Bool}
    {files' : APAKEUserId → Option (List Bool × SimFileRec)}
    {hon' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {hk' : List PAKEtoAPAKEHashQuery}
    {cl' : PAKESessionId → Option MidClientRec}
    (hfiles : (buildMidState C g' roFn' extras).files = files')
    (hhon : (fun q => (g'.fixedRO q).or (roFn' q)) = hon')
    (hhk : g'.honestKeys = hk')
    (hfm : ∀ sid, g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : ∀ sid, (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfile_sv : ∀ sid sv, g.e.simServers sid = some sv →
      files' sv.uid = (buildMidState C g roFn extras).files sv.uid)
    (hcl : (buildMidState C g' roFn' extras).clients = cl')
    (hcl_b : ∀ sid, (cl' sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q)
    (hall_perm : List.Perm (buildMidState C g' roFn' extras).allROOutputs
      (v :: (buildMidState C g roFn extras).allROOutputs))
    (hsb : g'.saltBad = g.saltBad := by rfl) (hbg : g'.blindGuesses = g.blindGuesses := by rfl)
    (hts : g'.blindTagS = g.blindTagS := by rfl) (htc : g'.blindTagC = g.blindTagC := by rfl)
    (hss : ∀ sid, g'.e.simServers sid = g.e.simServers sid := by exact fun _ => rfl)
    (hfs0 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid) :=
      by exact fun _ => rfl)
    (hfs1 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid) :=
      by exact fun _ => rfl) :
    buildMidState C g' roFn' extras =
      { buildMidState C g roFn extras with
        files := files', advRO := g'.e.roCache, honestRO := hon', honestROKeys := hk',
        clients := cl', pakeOrder := g'.e.pakeOrder,
        bad := (buildMidState C g roFn extras).bad ||
          decide (v ∈ (buildMidState C g roFn extras).allROOutputs) } := by
  have hsvr_eq : (buildMidState C g' roFn' extras).servers =
      (buildMidState C g roFn extras).servers := funext fun sid =>
    buildMidState_server_eq_of_files_eq (hss sid) (hfs0 sid) (hfs1 sid) (hfm sid) (hcb sid)
      fun sv h => hfiles ▸ hfile_sv sid sv h
  have hbad_eq : (buildMidState C g' roFn' extras).bad =
      ((buildMidState C g roFn extras).bad ||
        decide (v ∈ (buildMidState C g roFn extras).allROOutputs)) := by
    rw [buildMidState_bad_eq C g' hinv' roFn' extras, buildMidState_bad_eq C g hinv roFn extras]
    simp only [hsb, hbg, hts, htc, hsvr_eq, hcl, hcl_b,
      show (g.blindGuesses.any fun (q', rwG) =>
          (buildMidState C g' roFn' extras).roLookup q' == some rwG) =
          (g.blindGuesses.any fun (q', rwG) =>
            (buildMidState C g roFn extras).roLookup q' == some rwG) by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun ⟨q', rwG⟩ => and_congr_right fun hm => by
          simp [hroLk_ne q' (hinv.blindGuessesInv q' rwG hm).2.1],
      show (!decide (buildMidState C g' roFn' extras).allROOutputs.Nodup) =
          (!decide (buildMidState C g roFn extras).allROOutputs.Nodup ||
            decide (v ∈ (buildMidState C g roFn extras).allROOutputs)) by
        by_cases h1 : v ∈ (buildMidState C g roFn extras).allROOutputs <;>
          by_cases h2 : (buildMidState C g roFn extras).allROOutputs.Nodup <;>
          simp [hall_perm.nodup_iff, List.nodup_cons, h1, h2],
      Bool.or_assoc]
    simp only [Bool.or_left_comm (decide (v ∈ _)), Bool.or_comm (decide (v ∈ _))]
  exact MidState.ext hfiles rfl hhon hhk hsvr_eq hcl rfl hbad_eq

private theorem buildMidState_eq_of_addHonestRO {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {hq : PAKEtoAPAKEHashQuery} {rwVal : List Bool}
    (ha : g.e.roCache.lookup hq = none) (hk : hq ∉ g.honestKeys)
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle}
    {files' : APAKEUserId → Option (List Bool × SimFileRec)}
    {cl' : PAKESessionId → Option MidClientRec}
    (hhon : (fun q => (g'.fixedRO q).or (roFn' q)) =
      Function.update (fun q => (g.fixedRO q).or (roFn q)) hq (some rwVal))
    (hfm : ∀ sid, g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : ∀ sid, (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfiles : (∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) →
      (buildMidState C g' roFn' extras).files = files')
    (hfile_sv : ∀ sid sv, g.e.simServers sid = some sv →
      files' sv.uid = (buildMidState C g roFn extras).files sv.uid)
    (hcl : (∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) →
      (buildMidState C g' roFn' extras).clients = cl')
    (hcl_b : ∀ sid, (cl' sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle)
    (hro : g'.e.roCache = g.e.roCache := by rfl)
    (hhk : g'.honestKeys = hq :: g.honestKeys := by rfl)
    (hsb : g'.saltBad = g.saltBad := by rfl) (hbg : g'.blindGuesses = g.blindGuesses := by rfl)
    (hts : g'.blindTagS = g.blindTagS := by rfl) (htc : g'.blindTagC = g.blindTagC := by rfl)
    (hss : ∀ sid, g'.e.simServers sid = g.e.simServers sid := by exact fun _ => rfl)
    (hfs0 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid) :=
      by exact fun _ => rfl)
    (hfs1 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid) :=
      by exact fun _ => rfl) :
    buildMidState C g' roFn' extras =
      { buildMidState C g roFn extras with
        files := files'
        honestRO := Function.update (buildMidState C g roFn extras).honestRO hq (some rwVal)
        honestROKeys := hq :: (buildMidState C g roFn extras).honestROKeys
        clients := cl', pakeOrder := g'.e.pakeOrder,
        bad := (buildMidState C g roFn extras).bad ||
          decide (rwVal ∈ (buildMidState C g roFn extras).allROOutputs) } := by
  have hroLk_ne (q) (hmem : (g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) :
      (buildMidState C g' roFn' extras).roLookup q =
        (buildMidState C g roFn extras).roLookup q := by
    simp only [buildMidState, MidState.roLookup, hro, congrFun hhon q,
      update_of_ne (show q ≠ hq from fun h => (h ▸ hmem).elim (by simp [ha]) hk)]
  have hall_perm : List.Perm (buildMidState C g' roFn' extras).allROOutputs
      (rwVal :: (buildMidState C g roFn extras).allROOutputs) := by
    simp only [buildMidState, MidState.allROOutputs, hro, hhk, hhon, List.filterMap_cons,
      update_self, List.filterMap_congr rfl fun x hx =>
        update_of_ne (f := fun q => (g.fixedRO q).or (roFn q))
          (show x ≠ hq from fun h => hk (h ▸ hx)) (some rwVal)]
    exact List.perm_middle
  rw [buildMidState_eq_of_addRO_upd hinv hinv' (hfiles hroLk_ne) hhon hhk hfm hcb hfile_sv
    (hcl hroLk_ne) hcl_b hroLk_ne hall_perm hsb hbg hts htc hss hfs0 hfs1, hro]
  rfl

private theorem g2Relate_comm_noop {α : Type} (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (a : α)
    (stepG : PMF (α × GhostState)) (stepM : MidState → PMF (α × MidState))
    (hg : stepG = PMF.pure (a, g))
    (hm : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        stepM (buildMidState C g roFn extras) =
          PMF.pure (a, buildMidState C g roFn extras)) :
    stepG.bind (fun (x, g') => (g2Relate outLen keyLen kcLen κ C g').map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind stepM :=
  hg ▸ g2Relate_comm_det outLen keyLen kcLen κ C g g a stepM rfl rfl hm

private theorem bind_g2Relate_swap_uniform {α β : Type} (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (d : PMF β)
    (stepL : β → (PAKEtoAPAKEHashQuery → Option (List Bool)) →
      (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → α × MidState)
    (f : MidState → PMF (α × MidState))
    (hstep : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) = d.map fun b => stepL b roFn extras) :
    (d.bind fun b => (samplePendingRO outLen κ g.pendingRO).bind fun roFn =>
      (sampleSessionExtras keyLen kcLen κ g.activeSids).map fun extras =>
        stepL b roFn extras) = (g2Relate outLen keyLen kcLen κ C g).bind f := by
  dsimp only [g2Relate]
  simp only [pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun roFn hro => ?_
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun extras hex => ?_
  rw [hstep roFn hro extras hex, ← PMF.bind_pure_comp]
  rfl

private theorem g2Relate_comm_uniform_samePending {α : Type} (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (g : GhostState) (a : List Bool → α)
    (nextG : List Bool → GhostState) (f : MidState → PMF (α × MidState))
    (hpend : ∀ v ∈ (BitString.uniformList (outLen κ)).support, (nextG v).pendingRO = g.pendingRO)
    (hact : ∀ v ∈ (BitString.uniformList (outLen κ)).support, (nextG v).activeSids = g.activeSids)
    (hstep : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) =
          (BitString.uniformList (outLen κ)).map fun v =>
            (a v, buildMidState C (nextG v) roFn extras)) :
    ((BitString.uniformList (outLen κ)).map fun v => (a v, nextG v)).bind
        (fun (x, st) => (g2Relate outLen keyLen kcLen κ C st).map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind f := by
  simp only [pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => by
    simp only [g2Relate, hpend v hv, hact v hv, pmf_norm, Function.comp_def]).trans
    (bind_g2Relate_swap_uniform outLen keyLen kcLen κ C g _ _ f hstep)

private theorem g2Relate_comm_pushPendingRO {α : Type} (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (g : GhostState) (hq : PAKEtoAPAKEHashQuery) (a : α)
    (d : PMF GhostState) (f : MidState → PMF (α × MidState))
    (hpend : ∀ g' ∈ d.support, g'.pendingRO = hq :: g.pendingRO)
    (hact : ∀ g' ∈ d.support, g'.activeSids = g.activeSids)
    (hstep : ∀ g' ∈ d.support,
      ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) =
          (BitString.uniformList (outLen κ)).map fun v =>
            (a, buildMidState C g' (Function.update roFn hq (some v)) extras)) :
    (d.map (a, ·)).bind (fun (x, st) => (g2Relate outLen keyLen kcLen κ C st).map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind f := by
  simp only [pmf_norm]
  trans (d.bind fun _ => (g2Relate outLen keyLen kcLen κ C g).bind f)
  · refine PMF.bind_congr_on_support _ _ _ fun g' hg' => ?_
    rw [g2Relate, hpend g' hg', hact g' hg', samplePendingRO]
    simp only [pmf_norm, Function.comp_def]
    exact bind_g2Relate_swap_uniform outLen keyLen kcLen κ C g _ _ f (hstep g' hg')
  · exact PMF.bind_const _ _

/-! ### 2. Commutation for `ghostEvalRO` vs. `midEvalAdvRO false` -/

/-- Exact commutation between `ghostEvalRO` and `midEvalAdvRO false` under `g2Relate`. -/
theorem g2Relate_comm_evalRO (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (hinv : GhostInv C g) :
    (ghostEvalRO outLen κ C hq g).bind
        (fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind (midEvalAdvRO false outLen κ C hq) := by
  cases ha : g.e.roCache.lookup hq with
  | some v =>
    exact g2Relate_comm_noop outLen keyLen kcLen κ C g v _ _ (by simp [ghostEvalRO, ha])
      fun _ _ _ _ => by simp [midEvalAdvRO, buildMidState, ha]
  | none =>
    by_cases hmf : (0 : Fin 2) ∈ C ∧ ∃ pwReg sf, g.e.files hq.uid = some (pwReg, sf) ∧
        sf.salt = hq.salt ∧ hq.pw = pwReg
    · rcases hmf with ⟨h0, pwReg, sf, hgf, hsalt, hpw⟩
      have hfix : g.fixedRO hq = some sf.rw := by
        simpa [hsalt, ← hpw, ha] using hinv.fileFixed hq.uid pwReg sf h0 hgf
      have hqNP : hq ∉ g.pendingRO := fun hp => by simpa [hfix] using (List.mem_filter.mp hp).2
      simp only [ghostEvalRO, ha, h0, ↓reduceIte, hgf, hsalt, hpw, and_self]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g _ sf.rw _
        ((ghost_pendingRO_roMove g hq).trans
          (List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun h => hqNP (h ▸ hx)))
        rfl fun roFn hro extras _ => ?_
      simp only [midEvalAdvRO, show (buildMidState C g roFn extras).advRO.lookup hq = none from ha,
        buildMidState_files_of_mem C g h0 roFn extras hq.uid, hgf, h0, decide_true, Bool.not_false,
        Bool.true_and, hsalt, hpw, and_self, ↓reduceIte]
      exact congrArg (PMF.pure ∘ (sf.rw, ·)) (buildMidState_roMove_eq C g hinv hq sf.rw ha
        (hinv.fixedSub hq (by simp [hfix])) roFn roFn extras (by simp [hfix])
        (samplePendingRO_apply_of_notMem outLen κ g.pendingRO roFn hro hq hqNP)
        (fun _ _ => rfl) _ _).symm
    · have hfix_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
        let ⟨h0, pwReg, sf, hgf, hs, hp, _⟩ := hinv.fixedFile hq _ hfx
        hmf ⟨h0, pwReg, sf, hgf, hs, hp⟩
      let nextG (v : List Bool) : GhostState :=
        { g with e := { g.e with roCache := (hq, v) :: g.e.roCache }
                 fixedRO := Function.update g.fixedRO hq none
                 honestKeys := g.honestKeys.filter (· != hq)
                 eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
                 eagerBlindHit := g.eagerBlindHit ||
                   g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) }
      have hghost : ghostEvalRO outLen κ C hq g =
          (BitString.uniformList (outLen κ)).map fun v => (v, nextG v) :=
        ghostEvalRO_of_not_exposed outLen κ C hq g ha hmf
      have hmid_nf (roFn ex) : midEvalAdvRO false outLen κ C hq (buildMidState C g roFn ex) =
          let s := buildMidState C g roFn ex
          match s.honestRO hq with
          | some v => PMF.pure (v, { s with
              advRO := (hq, v) :: s.advRO, honestRO := update s.honestRO hq none
              honestROKeys := s.honestROKeys.filter (· != hq) })
          | none => (BitString.uniformList (outLen κ)).map fun v => (v,
              { s with
                advRO := (hq, v) :: s.advRO, bad := s.bad || decide (v ∈ s.allROOutputs) }) :=
        by
          simp only [midEvalAdvRO, show (buildMidState C g roFn ex).advRO.lookup hq = none from ha]
          rw [ite_eq_right fun hc => by
            obtain ⟨h0, hs⟩ := Bool.and_eq_true _ _ |>.mp hc
            rw [buildMidState_files_of_mem C g (by simpa using h0) roFn ex hq.uid] at hs
            cases hgf : g.e.files hq.uid <;> simp_all [decide_eq_true_eq]]
          cases (buildMidState C g roFn ex).honestRO hq <;> rfl
      rw [hghost]
      by_cases hqK : hq ∈ g.honestKeys
      · simp only [g2Relate, samplePendingRO_pull outLen κ g.pendingRO hq
          (List.mem_filter.mpr ⟨hqK, by simp [hfix_none]⟩), pmf_norm, comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
        rw [show (nextG v).pendingRO = g.pendingRO.filter (· != hq) from
          ghost_pendingRO_roMove g hq]
        simp_rw [← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun roRest hroR =>
          PMF.bind_congr_on_support _ _ _ fun extras _ => ?_
        simp only [hmid_nf, show (buildMidState C g (update roRest hq (some v))
            extras).honestRO hq = some v by simp [buildMidState, hfix_none]]
        exact congrArg (PMF.pure ∘ (v, ·)) (buildMidState_roMove_eq C g hinv hq v ha hqK
          (update roRest hq (some v)) roRest extras (by simp [hfix_none])
          (samplePendingRO_apply_of_notMem outLen κ _ roRest hroR hq (by simp [List.mem_filter]))
          (fun _ hne => (update_of_ne hne ..).symm) _ _)
      · have hfilt : g.honestKeys.filter (· != hq) = g.honestKeys :=
          List.filter_eq_self.mpr fun _ hx => bne_iff_ne.mpr fun h => hqK (h ▸ hx)
        have hupd_fix := (update_eq_self_iff (f := g.fixedRO)).mpr hfix_none.symm
        refine g2Relate_comm_uniform_samePending outLen keyLen kcLen κ C g id nextG _
          (fun _ _ => by simp [GhostState.pendingRO, nextG, hfilt, hupd_fix]) (fun _ _ => rfl)
          fun roFn hro extras _ => ?_
        simp only [hmid_nf, show (buildMidState C g roFn extras).honestRO hq = none by
          simp [buildMidState, hfix_none, samplePendingRO_apply_of_notMem outLen κ g.pendingRO
            roFn hro hq (fun hp => hqK (List.mem_filter.mp hp).1)]]
        refine PMF.map_congr_on_support _ _ _ fun v hv => congrArg (v, ·) (Eq.symm ?_)
        have hroLk (q) (hm : (g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) :
            (buildMidState C (nextG v) roFn extras).roLookup q =
              (buildMidState C g roFn extras).roLookup q := by
          simp [buildMidState, MidState.roLookup, nextG, hupd_fix, List.lookup_cons,
            beq_eq_false_iff_ne.mpr (show q ≠ hq from fun h => (h ▸ hm).elim (by simp [ha]) hqK)]
        exact buildMidState_eq_of_addRO_upd hinv
          (ghostEvalRO_preserves_ghostInv outLen κ C hq g hinv v (nextG v)
            (hghost ▸ (PMF.mem_support_map_iff ..).mpr ⟨v, hv, rfl⟩))
          (funext fun _ => buildMidState_file_eq_of_roLk_ne hinv rfl hroLk)
          (by simp [buildMidState, nextG, hupd_fix]) hfilt (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ => rfl) (funext fun _ =>
            buildMidState_client_eq_of_roLk_ne hinv rfl rfl rfl rfl rfl hroLk) (fun _ => rfl)
          hroLk (by simp [buildMidState, MidState.allROOutputs, nextG, hupd_fix, hfilt])

/-! ### 3. Step commutation for party inputs (`storePwdFile`, `serverSession`, `clientSession`) -/

/-- Exact single-salt commutation between `ghostStep` and `midStep false` on `storePwdFile`
when the registered user has no existing file and `salt` avoids `g.allROSalts`. -/
theorem g2Relate_comm_storePwdFile_fresh (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (uid : APAKEUserId) (pw : List Bool)
    (g : GhostState) (hinv : GhostInv C g) (hgf : g.e.files uid = none)
    (salt : List Bool) (hhit : salt ∉ g.allROSalts) :
    let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
    let stepG : PMF (Option (APAKEOutput (List Bool)) × GhostState) :=
      (BitString.uniformList (outLen κ)).map fun rw =>
        let known := (g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)
        (none,
          { g with
            e := { g.e with files := Function.update g.e.files uid (some (pw, { salt, rw })) }
            fixedRO := if !known && decide ((0 : Fin 2) ∈ C) then
              Function.update g.fixedRO hq (some rw) else g.fixedRO
            honestKeys := if !known then hq :: g.honestKeys else g.honestKeys
            saltBad := g.saltBad || decide (salt ∈ g.allROSalts)
            eagerROColl := g.eagerROColl ||
              (!known && decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) })
    let stepM (s : MidState) : PMF (Option (APAKEOutput (List Bool)) × MidState) :=
      let saltHit := decide (salt ∈ s.allROSalts)
      if !false && saltHit && decide ((0 : Fin 2) ∈ C) then
        (BitString.uniformList (outLen κ)).map fun rw =>
          let addH := (s.roLookup hq).isNone
          (none,
            { s with
              files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
              honestRO := if addH then Function.update s.honestRO hq (some rw) else s.honestRO
              honestROKeys := if addH then hq :: s.honestROKeys else s.honestROKeys
              bad := true })
      else match s.roLookup hq with
        | some rw => PMF.pure (none,
            { s with
              files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
              bad := s.bad || saltHit })
        | none => (BitString.uniformList (outLen κ)).map fun rw =>
            (none,
              { s with
                files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                honestRO := Function.update s.honestRO hq (some rw)
                honestROKeys := hq :: s.honestROKeys
                bad := s.bad || saltHit || decide (rw ∈ s.allROOutputs) })
    stepG.bind (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind stepM := by
  intro hq stepG stepM
  obtain ⟨ha_none, hk_nm⟩ := notMem_ro_of_notMem_allROSalts (hq := hq) hhit
  have hfx_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
    hk_nm (hinv.fixedSub hq (by simp [hfx]))
  let mkG (rw_e rw : List Bool) : GhostState :=
    { g with
      e := { g.e with files := update g.e.files uid (some (pw, { salt, rw := rw_e })) }
      fixedRO := if (0 : Fin 2) ∈ C then update g.fixedRO hq (some rw) else g.fixedRO
      honestKeys := hq :: g.honestKeys, saltBad := g.saltBad
      eagerROColl := g.eagerROColl || (decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) }
  let updM (s : MidState) (rw : List Bool) : MidState :=
    { s with files := update s.files uid (some (pw, { salt := salt, rw := rw }))
             honestRO := update s.honestRO hq (some rw), honestROKeys := hq :: s.honestROKeys
             bad := s.bad || decide (rw ∈ s.allROOutputs) }
  have hbuild_eq (rw_e rw roFn extras) (h0eq : (0 : Fin 2) ∈ C → rw_e = rw) :
      buildMidState C (mkG rw_e rw)
        (if (0 : Fin 2) ∈ C then roFn else update roFn hq (some rw)) extras =
        updM (buildMidState C g roFn extras) rw := by
    have hinv' := ghostInv_storePwdFile_fresh C uid pw salt rw_e rw g hinv hgf hhit h0eq g.saltBad
    set roFn' := if (0 : Fin 2) ∈ C then roFn else update roFn hq (some rw)
    have hfm_eq := GhostState.isFreshMatch_update_files_of_none hinv hgf pw { salt, rw := rw_e }
      (mkG rw_e rw).fixedRO (mkG rw_e rw).honestKeys g.saltBad (mkG rw_e rw).eagerROColl
    exact buildMidState_eq_of_addHonestRO hinv hinv' ha_none hk_nm
      (funext fun q => by
        rcases eq_or_ne q hq with rfl | hqk <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
          simp [roFn', update_of_ne, hq, *])
      hfm_eq (fun _ => rfl)
      (fun hroLk_ne => funext fun u => by
        rcases eq_or_ne u uid with rfl | hu
        · by_cases h0 : (0 : Fin 2) ∈ C
          · simp [buildMidState, h0, h0eq h0]
          · simp [buildMidState, roFn', h0, ha_none, hfx_none, hq]
        · rw [update_of_ne hu]
          exact buildMidState_file_eq_of_roLk_ne hinv (update_of_ne hu ..) hroLk_ne)
      (fun sid sv hss => by
        obtain ⟨_, ⟨_, _, hfs, _⟩, _, _⟩ := hinv.simSvr sid sv hss
        rw [update_of_ne fun h => by cases (h ▸ hgf).symm.trans hfs])
      (fun hroLk_ne => funext fun sid =>
        buildMidState_client_eq_of_roLk_ne hinv rfl rfl rfl rfl (hfm_eq sid) hroLk_ne)
      (fun _ => rfl)
  have hstepM (roFn) (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support) (extras) :
      stepM (buildMidState C g roFn extras) =
        (BitString.uniformList (outLen κ)).map fun rw =>
          (none, updM (buildMidState C g roFn extras) rw) := by
    simp [stepM, updM, show (buildMidState C g roFn extras).allROSalts = g.allROSalts from rfl,
      hhit, buildMidState_roLookup_none_of_notMem hinv ha_none hk_nm hro extras]
  rw [show stepG = (BitString.uniformList (outLen κ)).map fun rw => (none, mkG rw rw) by
    simp [stepG, mkG, ha_none, hk_nm, hhit]]
  by_cases h0 : (0 : Fin 2) ∈ C
  · refine g2Relate_comm_uniform_samePending outLen keyLen kcLen κ C g (fun _ => none)
      (fun rw => mkG rw rw) stepM (fun rw _ => by
        simp only [GhostState.pendingRO, mkG, h0, ↓reduceIte, List.filter_cons, update_self,
          Option.isNone_some, Bool.false_eq_true]
        exact List.filter_congr fun q hq' => by
          rw [update_of_ne (show q ≠ hq from fun h => hk_nm (h ▸ hq'))])
      (fun _ _ => rfl) fun roFn hro extras _ => (hstepM roFn hro extras).trans
        (PMF.map_congr_on_support _ _ _ fun rw _ => congrArg (none, ·)
          (by simpa only [h0, ↓reduceIte] using (hbuild_eq rw rw roFn extras (fun _ => rfl)).symm))
  · rw [show ((BitString.uniformList (outLen κ)).map fun rw => (none, mkG rw rw)) =
        ((BitString.uniformList (outLen κ)).map fun rw => mkG rw rw).map (none, ·) by
      simp only [PMF.map_comp, comp_def]]
    refine g2Relate_comm_pushPendingRO outLen keyLen kcLen κ C g hq none _ stepM
      (fun _ hg' => by
        supp_cases hg'
        simp [GhostState.pendingRO, mkG, h0, hfx_none])
      (fun _ hg' => by
        supp_cases hg'
        rfl) fun _ hg' roFn hro extras _ => by
        supp_cases hg' with ⟨rw_e, _, rfl⟩
        exact (hstepM roFn hro extras).trans (PMF.map_congr_on_support _ _ _ fun rw _ =>
          congrArg (none, ·) (by simpa only [mkG, h0, ↓reduceIte, decide_false, Bool.false_and,
            Bool.or_false] using (hbuild_eq rw_e rw roFn extras (fun h => absurd h h0)).symm))

/-- Exact commutation between `ghostStep` and `midStep false` on `serverSession`. -/
theorem g2Relate_comm_serverSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (sid : PAKESessionId)
    (uid : APAKEUserId) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid)) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid))) := by
  have hnoop := g2Relate_comm_noop outLen keyLen kcLen κ C g none
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid)) g)
    (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid)))
  by_cases hi : i ∈ C
  · exact hnoop (by simp [ghostStep, hi]) fun _ _ _ _ => by simp [midStep, midStepParty, hi]
  rcases eq_or_ne i 0 with rfl | hi0
  · rcases hgf : g.e.files uid with _ | ⟨pw, sf⟩
    · exact hnoop (by simp [ghostStep, hi, hgf]) fun _ _ _ _ => by
        simp [midStep, midStepParty, hi, buildMidState, hgf]
    · cases hfs : g.e.fSessions (PAKESessionKey.mk 0 sid) with
      | some rec =>
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hinv.fSvr sid rec hfs)
        exact hnoop (by simp [ghostStep, hi, hgf, hfs]) fun _ _ _ _ => by
          simp [midStep, midStepParty, buildMidState, hi, hgf, hsv]
      | none =>
        have hss_none : g.e.simServers sid = none := Option.eq_none_iff_forall_ne_some.mpr
          fun sv hss => by cases hfs.symm.trans (hinv.simSvr sid sv hss).2.2.1.choose_spec.1
        let g' : GhostState :=
          { g with e := { g.e with
              fSessions := update g.e.fSessions (.mk 0 sid) (some { uid, password := none })
              simServers := update g.e.simServers sid (some { uid, salt := sf.salt })
              pakeOrder := if PAKESessionKey.mk 0 sid ∈ g.e.pakeOrder then g.e.pakeOrder
                else g.e.pakeOrder ++ [PAKESessionKey.mk 0 sid] } }
        have hfm_eq (sid') : g'.isFreshMatch C sid' = g.isFreshMatch C sid' := by
          unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
          simp only [g', update_of_ne (show PAKESessionKey.mk 1 sid' ≠ .mk 0 sid by simp)]
          rcases eq_or_ne sid' sid with rfl | hsid
          · cases g.e.simClients sid' <;>
              cases (g.e.fSessions (.mk 1 sid')).bind APAKESessionRecord.password <;>
              simp [hss_none]
          · simp only [update_of_ne hsid]
        simp only [ghostStep, hi, ↓reduceIte, hgf, hfs]
        refine g2Relate_comm_det outLen keyLen kcLen κ C g g' none _ rfl rfl
          fun roFn _ extras _ => ?_
        have hts : (buildMidState C g roFn extras).servers sid = none := by
          simp [buildMidState, hss_none]
        simp only [midStep, midStepParty, hi, ↓reduceIte, hts,
          show (buildMidState C g roFn extras).files uid = some (pw, SimFileRec.mk sf.salt
            (((buildMidState C g roFn extras).roLookup ⟨uid, sf.salt, pw⟩).getD sf.rw)) by
            simp [buildMidState, MidState.roLookup, hgf, hi]]
        exact congrArg (PMF.pure ∘ (none, ·)) (buildMidState_eq_of_maps hinv
          (ghostStep_serverSession_inv saltLen outLen keyLen kcLen κ C 0 sid uid g hinv none g'
            (by simp [ghostStep, hi, hgf, hfs, g']))
          (funext fun sid' => by
            dsimp only [buildMidState, MidState.roLookup, g']
            rw [hfm_eq]
            by_cases hsid : sid' = sid <;>
              simp [hsid, hgf, hi, update_of_ne, PAKESessionKey.mk.injEq])
          (funext fun sid' => by
            dsimp only [buildMidState, g']
            rw [hfm_eq, update_of_ne (show PAKESessionKey.mk 1 sid' ≠ .mk 0 sid by simp)]
            cases g.e.fSessions (.mk 1 sid') with | none => rfl | some _ =>
            cases g.e.simClients sid' with | none => rfl | some _ =>
            by_cases hsid : sid' = sid <;> simp [hsid, hfs, hss_none, PAKESessionKey.mk.injEq])
          (fun sid' => by by_cases h : sid' = sid <;> simp [h, hts]) (fun _ => rfl))
  · exact hnoop (by simp [ghostStep, hi, hi0]) fun _ _ _ _ => by
      simp [midStep, midStepParty, hi, hi0]

/-- Exact commutation between `ghostStep` and `midStep false` on `clientSession`. -/
theorem g2Relate_comm_clientSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (sid : PAKESessionId)
    (uid : APAKEUserId) (pw : List Bool) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw)) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw))) := by
  have hnoop := g2Relate_comm_noop outLen keyLen kcLen κ C g none
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw)) g)
    (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw)))
  by_cases hi : i ∈ C
  · exact hnoop (by simp [ghostStep, hi]) fun _ _ _ _ => by simp [midStep, midStepParty, hi]
  rcases eq_or_ne i 1 with rfl | hi1
  · cases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with
    | some _ =>
      exact hnoop (by simp [ghostStep, hi, hfs]) fun roFn _ extras _ => by
        obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp
          (show ((buildMidState C g roFn extras).clients sid).isSome = true by
            simp [buildMidState, hfs])
        simp [midStep, midStepParty, hi, h1]
    | none =>
      have hsc_none : g.e.simClients sid = none := Option.eq_none_iff_forall_ne_some.mpr
        fun cl hsc => by cases hfs.symm.trans (hinv.simCl sid cl hsc).2.1.choose_spec.choose_spec.1
      let g' : GhostState :=
        { g with e := { g.e with
            fSessions := update g.e.fSessions (.mk 1 sid) (some { uid, password := some pw }) } }
      have hfm_eq (sid') : g'.isFreshMatch C sid' = g.isFreshMatch C sid' := by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        dsimp only [g']
        rcases eq_or_ne sid' sid with rfl | hsid
        · cases g.e.simServers sid' <;> simp [hsc_none]
        · simp [PAKESessionKey.mk.injEq, hsid]
      simp only [ghostStep, hi, ↓reduceIte, hfs]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g' none _ rfl rfl
        fun roFn _ extras _ => ?_
      have htc : (buildMidState C g roFn extras).clients sid = none := by simp [buildMidState, hfs]
      simp only [midStep, midStepParty, hi, ↓reduceIte, htc]
      exact congrArg (PMF.pure ∘ (none, ·)) (buildMidState_eq_of_maps hinv
        (ghostStep_clientSession_inv saltLen outLen keyLen kcLen κ C 1 sid uid pw g hinv none g'
          (by simp [ghostStep, hi, hfs, g']))
        (funext fun sid' => by
          dsimp only [buildMidState, g']
          rw [hfm_eq, update_of_ne (show PAKESessionKey.mk 0 sid' ≠ .mk 1 sid by simp)]
          cases g.e.simServers sid' with | none => rfl | some _ =>
          by_cases hsid : sid' = sid <;> simp [hsid, hfs, PAKESessionKey.mk.injEq])
        (funext fun sid' => by
          dsimp only [buildMidState, g']
          rw [hfm_eq]
          by_cases hsid : sid' = sid <;>
            simp [hsid, hsc_none, update_of_ne, PAKESessionKey.mk.injEq])
        (fun _ => rfl) (fun sid' => by by_cases h : sid' = sid <;> simp [h, htc]))
  · exact hnoop (by simp [ghostStep, hi, hi1]) fun _ _ _ _ => by
      simp [midStep, midStepParty, hi, hi1]

/-! ### 4. Commutation for `deliverSalt` -/

/-- Exact commutation between `ghostStep` and `midStep false` on `deliverSalt`. -/
theorem g2Relate_comm_deliverSalt (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverSalt sid salt)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverSalt sid salt))))) := by
  have hnoop := g2Relate_comm_noop outLen keyLen kcLen κ C g (.inr (.inl (.ack false)))
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer (.deliverSalt sid salt)))) g)
    (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer (.deliverSalt sid salt)))))
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact hnoop (by simp [ghostStep, h1]) fun _ _ _ _ => by simp [midStep, midStepOuterNet, h1]
  rcases hsc : g.e.simClients sid with _ | cl
  swap
  · obtain ⟨_, ⟨_, _, hfs, _⟩, _⟩ := hinv.simCl sid cl hsc
    exact hnoop (by simp [ghostStep, h1, hsc]) fun _ _ _ _ => by
      simp [midStep, midStepOuterNet, buildMidState, h1, hfs, hsc]
  rcases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with _ | rec
  · exact hnoop (by simp [ghostStep, h1, hsc, hfs]) fun _ _ _ _ => by
      simp [midStep, midStepOuterNet, buildMidState, h1, hfs]
  simp only [ghostStep, h1, ↓reduceIte, hsc, hfs]
  obtain ⟨_, hrec_out⟩ := (hinv.fCl sid rec hfs).2.2 hsc
  set hq : PAKEtoAPAKEHashQuery := { uid := rec.uid, salt, pw := rec.password.getD [] }
  let mkG (hk : List PAKEtoAPAKEHashQuery) : GhostState :=
    { g with honestKeys := hk, e := { g.e with
        simClients := update g.e.simClients sid (some { uid := rec.uid, salt })
        pakeOrder := if PAKESessionKey.mk 1 sid ∈ g.e.pakeOrder then g.e.pakeOrder
          else g.e.pakeOrder ++ [PAKESessionKey.mk 1 sid] } }
  have hfm_eq (hk s') : (mkG hk).isFreshMatch C s' = g.isFreshMatch C s' := by
    unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
    rcases eq_or_ne s' sid with rfl | hsid
    · cases g.e.simServers s' <;>
        cases (g.e.fSessions _).bind APAKESessionRecord.password <;> simp [mkG, hsc]
    · simp [mkG, hsid]
  have hcb_eq (hk s') : ((mkG hk).e.simClients s').bind SimClientRec.pakeBundle =
      (g.e.simClients s').bind SimClientRec.pakeBundle := by
    by_cases h : s' = sid <;> simp [mkG, h, hsc]
  have hcl_mid (roFn ex) : (buildMidState C g roFn ex).clients sid =
      some { uid := rec.uid, pw := rec.password.getD [] } := by simp [buildMidState, hfs, hsc]
  have hcl_upd (hk r r' ex v) (hrw : (buildMidState C (mkG hk) r' ex).roLookup hq = some v)
      (hroLk : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
        (buildMidState C (mkG hk) r' ex).roLookup q = (buildMidState C g r ex).roLookup q) :
      (buildMidState C (mkG hk) r' ex).clients = update (buildMidState C g r ex).clients sid
        (some ⟨rec.uid, rec.password.getD [], some salt, some v, .fresh, none, none⟩) :=
    funext fun s' => by
      rcases eq_or_ne s' sid with rfl | hsid
      · dsimp only [buildMidState, MidState.roLookup, mkG, hq] at hrw
        simp [buildMidState, mkG, hfs, hrw, hrec_out]
      · rw [update_of_ne hsid]
        exact buildMidState_client_eq_of_roLk_ne hinv rfl rfl (update_of_ne hsid ..) rfl
          (hfm_eq hk s') hroLk
  let ack : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer (.deliverSalt sid salt)))) :=
    .inr (.inl (.ack true))
  by_cases hknown : ((g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)) = true
  · simp only [hknown, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine g2Relate_comm_det outLen keyLen kcLen κ C g (mkG g.honestKeys) ack _ rfl rfl
      fun roFn hro extras _ => ?_
    rcases Option.isSome_iff_exists.mp ((buildMidState_roLookup_isSome_iff outLen κ C g hinv
      roFn hro extras hq).mpr (by simpa [Bool.or_eq_true] using hknown)) with ⟨rwVal, hrwVal⟩
    simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hcl_mid,
      show { uid := rec.uid, salt, pw := rec.password.getD [] } = hq from rfl, hrwVal]
    exact congrArg (PMF.pure ∘ (ack, ·)) (buildMidState_eq_of_maps hinv
      (ghostStep_deliverSalt_inv saltLen outLen keyLen kcLen κ C sid salt g hinv ack
        (mkG g.honestKeys) (by simp [ghostStep, h1, hsc, hfs, hknown, hq, mkG, ack]))
      (svr' := (buildMidState C g roFn extras).servers)
      (funext fun _ => buildMidState_server_eq_of_files_eq rfl rfl rfl (hfm_eq _ _)
        (hcb_eq _ _) fun _ _ => rfl)
      (hcl_upd g.honestKeys roFn roFn extras rwVal hrwVal fun _ _ => rfl)
      (fun _ => rfl) (fun s' => by by_cases h : s' = sid <;> simp [h, hcl_mid]))
  · have hknF := Bool.eq_false_iff.mpr hknown
    rcases (by simpa [Bool.or_eq_false_iff] using hknF :
        g.e.roCache.lookup hq = none ∧ hq ∉ g.honestKeys) with ⟨ha_none, hk_nm⟩
    have hfx_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
      hk_nm (hinv.fixedSub hq (by simp [hfx]))
    simp only [hknF, Bool.not_false, ↓reduceIte]
    rw [← PMF.pure_map (ack, ·)]
    refine g2Relate_comm_pushPendingRO outLen keyLen kcLen κ C g hq ack
      (PMF.pure (mkG (hq :: g.honestKeys))) _
      (fun _ hg' => (PMF.mem_support_pure_iff ..).mp hg' ▸ by
        simp [GhostState.pendingRO, mkG, hfx_none])
      (fun _ hg' => (PMF.mem_support_pure_iff ..).mp hg' ▸ rfl)
      fun _ hg' roFn hro extras _ => by
        rw [(PMF.mem_support_pure_iff ..).mp hg']
        simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hcl_mid,
          show { uid := rec.uid, salt, pw := rec.password.getD [] } = hq from rfl,
          buildMidState_roLookup_none_of_notMem hinv ha_none hk_nm hro extras]
        refine PMF.map_congr_on_support _ _ _ fun rwVal _ => congrArg (ack, ·) (Eq.symm ?_)
        exact buildMidState_eq_of_addHonestRO hinv
          (ghostStep_deliverSalt_inv saltLen outLen keyLen kcLen κ C sid salt g hinv ack _
            (by simp [ghostStep, h1, hsc, hfs, hknF, hq, mkG, ack]))
          ha_none hk_nm (funext fun q => by by_cases h : q = hq <;> simp [mkG, h, hfx_none])
          (hfm_eq _) (hcb_eq _)
          (fun hroLk => funext fun _ => buildMidState_file_eq_of_roLk_ne hinv rfl hroLk)
          (fun _ _ _ => rfl) (fun hroLk => hcl_upd _ roFn _ extras rwVal
            (by simp [buildMidState, MidState.roLookup, mkG, ha_none, hfx_none]) hroLk)
          (fun s' => by by_cases h : s' = sid <;> simp [h, hcl_mid])

/-! ### 5. Step commutation for `deliverServerConfirm` and `deliverClientConfirm` -/

private theorem isFreshMatch_of_update_client_confirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec) (hsc : g.e.simClients sid = some cl)
    (rec1 : APAKESessionRecord (List Bool))
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (out : APAKEOutput (List Bool)) (tagS' : List (PAKESessionId × List Bool))
    (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          simClients := Function.update g.e.simClients sid (some { cl with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
            (some { rec1 with outcome := some out }) }
        blindTagS := tagS' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  rcases eq_or_ne sid' sid with rfl | hsid
  · simp only [Function.update_self, Option.bind_some, hsc, hfs1]
    cases g.e.simServers sid' <;> cases rec1.password <;> rfl
  · simp only [Function.update_of_ne hsid,
      Function.update_of_ne (show PAKESessionKey.mk 1 sid' ≠ .mk 1 sid from fun h =>
        hsid (congrArg PAKESessionKey.sid h))]

private theorem isFreshMatch_of_update_server_confirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec) (hss : g.e.simServers sid = some sv)
    (rec0 : APAKESessionRecord (List Bool))
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0)
    (out : APAKEOutput (List Bool)) (tagC' : List (PAKESessionId × List Bool))
    (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          simServers := Function.update g.e.simServers sid (some { sv with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
            (some { rec0 with outcome := some out }) }
        blindTagC := tagC' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  simp only [Function.update_of_ne (show PAKESessionKey.mk 1 sid' ≠ .mk 0 sid by simp)]
  rcases eq_or_ne sid' sid with rfl | hsid
  · simp only [Function.update_self, hss]
    cases g.e.simClients sid' <;>
      cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;> rfl
  · simp only [Function.update_of_ne hsid]

private theorem confirm_bad_bool {α : Type} (a : Bool) (xs : List α) (x : α)
    (f : α → Bool) (status : PAKEStatus) (ia : Bool) (tag kc : List Bool)
    (hfx : f x = (kc == tag))
    (hcomp : status = .compromised → ia = decide (tag = kc))
    (hint : status = .interrupted → ia = false)
    (hfr : status = .fresh → ia = true → kc = tag) :
    (a || (if status != .compromised && !ia then x :: xs else xs).any f) =
      ((a || xs.any f) || decide (decide (tag = kc) ≠ ia)) := by
  have hbeq : (kc == tag) = decide (tag = kc) := by
    by_cases h : tag = kc <;> simp [h, Ne.symm]
  cases status with
  | compromised => cases hdec : decide (tag = kc) <;> simp [hcomp rfl, hdec]
  | interrupted =>
    cases a <;> cases hdec : decide (tag = kc) <;> simp [hint rfl, hfx, hbeq, hdec]
  | fresh =>
    cases ia with
    | false => cases a <;> cases hdec : decide (tag = kc) <;> simp [hfx, hbeq, hdec]
    | true => simp [hfr]

private def confirmWantOut (len : ℕ) (ia : Bool) (status : PAKEStatus) (bKey : List Bool)
    (partnerOut : Option (APAKEOutput (List Bool))) (fallback : List Bool) :
    APAKEOutput (List Bool) :=
  if ia then
    match status with
    | .compromised => if bKey.length = len then .key bKey else .abort
    | _ => .key (match partnerOut with | some (.key k) => k | _ => fallback)
  else .abort

private structure FreshConfirmMatch (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (cl : SimClientRec) (sv : SimServerRec) (b₀ b₁ : PAKEKeyBundle)
    (rec0 rec1 : APAKESessionRecord (List Bool)) (pw1 : List Bool) : Prop where
  h0 : (0 : Fin 2) ∉ C
  h1 : (1 : Fin 2) ∉ C
  hss : g.e.simServers sid = some sv
  hsb : sv.pakeBundle = some b₀
  hsv_fr : sv.pakeStatus = .fresh
  hsc : g.e.simClients sid = some cl
  hcb : cl.pakeBundle = some b₁
  hcl_fr : cl.pakeStatus = .fresh
  huid : sv.uid = cl.uid
  hsalt : sv.salt = cl.salt
  hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0
  huid0 : rec0.uid = sv.uid
  hrec0_fr : rec0.status = .fresh
  hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1
  huid1 : rec1.uid = cl.uid
  hpw1 : rec1.password = some pw1
  hrec1_fr : rec1.status = .fresh
  hpw : g.regPw sv.uid = some pw1
  hfm : g.isFreshMatch C sid = true

private theorem confirm_sharedKey_eq (len : ℕ) (o : Option (APAKEOutput (List Bool)))
    (d bKey : List Bool) (ia : Bool) (out : APAKEOutput (List Bool)) :
    out = confirmWantOut len ia .fresh bKey o d →
    (match o with
      | some (.key k) => k | _ => match some out with | some (.key k) => k | _ => d) =
      (match o with | some (.key k) => k | _ => d) ∧
    (match some out with
      | some (.key k) => k | _ => match o with | some (.key k) => k | _ => d) =
      (match o with | some (.key k) => k | _ => d) := by
  intro hout
  subst hout
  cases ia <;> cases o with
  | none => exact ⟨rfl, rfl⟩
  | some x => cases x <;> exact ⟨rfl, rfl⟩

private theorem idealAcceptServerConfirm_fresh_match {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid : PAKESessionId} {cl : SimClientRec} {b₁ : PAKEKeyBundle}
    {tagS : List Bool} {rec1 : APAKESessionRecord (List Bool)} {pw1 : List Bool}
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = some b₁)
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (hpw1 : rec1.password = some pw1) (hst : cl.pakeStatus = .fresh)
    (hia : g.idealAcceptServerConfirm C sid cl b₁ tagS = true) :
    ∃ sv b₀ rec0, FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1 ∧ tagS = b₀.kcS := by
  obtain ⟨h1, ⟨_, _, hf1, huid1, hp1, _, hfr1, _⟩, _⟩ := hinv.simCl sid cl hsc
  cases Option.some.inj (hf1.symm.trans hfs1)
  cases Option.some.inj (hp1.symm.trans hpw1)
  dsimp only [GhostState.idealAcceptServerConfirm] at hia
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [hst, h0] at hia
  simp only [hst, h0, ↓reduceIte, GhostState.clientPw, hfs1, hpw1, Option.bind_some] at hia
  rcases hss : g.e.simServers sid with _ | sv
  · simp [hss] at hia
  rcases hsb : sv.pakeBundle with _ | b₀
  · simp [hss, hsb] at hia
  simp only [hss, hsb, decide_eq_true_eq] at hia
  obtain ⟨hsv_fr, hsv_u, hsv_s, hsv_pw, htag⟩ := hia
  obtain ⟨_, _, ⟨rec0, hfs0, huid0, _, hrec0_fr, _⟩, _⟩ := hinv.simSvr sid sv hss
  exact ⟨sv, b₀, rec0, ⟨h0, h1, hss, hsb, hsv_fr, hsc, hbn, hst, hsv_u, hsv_s, hfs0, huid0,
    hrec0_fr hsv_fr, hfs1, huid1, hpw1, hfr1 hst, hsv_pw, by
      simp [GhostState.isFreshMatch, GhostState.clientPw, h0, h1, hss, hsc, hfs1, hpw1,
        hsv_fr, hsb, hst, hbn, hsv_u.symm, hsv_s, hsv_pw]⟩, htag⟩

private theorem idealAcceptClientConfirm_fresh_match {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid : PAKESessionId} {sv : SimServerRec} {b₀ : PAKEKeyBundle}
    {tagC : List Bool} {rec0 : APAKESessionRecord (List Bool)}
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = some b₀)
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0) (hst : sv.pakeStatus = .fresh)
    (hia : g.idealAcceptClientConfirm C sid sv b₀ tagC = true) :
    ∃ cl b₁ rec1 pw1, FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1 ∧ tagC = b₁.kcC := by
  obtain ⟨h0, _, ⟨_, hf0, huid0, _, hfr0, _⟩, _⟩ := hinv.simSvr sid sv hss
  cases Option.some.inj (hf0.symm.trans hfs0)
  dsimp only [GhostState.idealAcceptClientConfirm] at hia
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [hst, h1] at hia
  simp only [hst, h1, ↓reduceIte] at hia
  rcases hsc : g.e.simClients sid with _ | cl
  · simp [hsc] at hia
  obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hrec1_fr, _⟩, _⟩ := hinv.simCl sid cl hsc
  simp only [hsc, GhostState.clientPw, hfs1, hpw1, Option.bind_some] at hia
  rcases hcb : cl.pakeBundle with _ | b₁
  · simp [hcb] at hia
  simp only [hcb, decide_eq_true_eq] at hia
  obtain ⟨hcl_fr, hcl_u, hcl_s, hcl_pw, htag⟩ := hia
  exact ⟨cl, b₁, rec1, pw1, ⟨h0, h1, hss, hbn, hst, hsc, hcb, hcl_fr, hcl_u.symm, hcl_s.symm,
    hfs0, huid0, hfr0 hst, hfs1, huid1, hpw1, hrec1_fr hcl_fr, hcl_pw, by
      simp [GhostState.isFreshMatch, GhostState.clientPw, h0, h1, hss, hsc, hfs1, hpw1, hst,
        hbn, hcl_fr, hcb, hcl_u, hcl_s, hcl_pw]⟩, htag⟩

private theorem FreshConfirmMatch.freshPartnerOutcome {C : Finset (Fin 2)} {g : GhostState}
    {sid : PAKESessionId} {cl : SimClientRec} {sv : SimServerRec} {b₀ b₁ : PAKEKeyBundle}
    {rec0 rec1 : APAKESessionRecord (List Bool)} {pw1 : List Bool}
    (m : FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1)
    (sc : PAKESessionId → Option SimClientRec) (ss : PAKESessionId → Option SimServerRec) :
    ({ g.e with simClients := sc }).freshPartnerOutcome C 1 sid rec1 =
      (match rec0.outcome with | some (APAKEOutput.key k) => some (.key k) | _ => none) ∧
    ({ g.e with simServers := ss }).freshPartnerOutcome C 0 sid rec0 =
      (match rec1.outcome with | some (APAKEOutput.key k) => some (.key k) | _ => none) := by
  have hpw : (g.e.files sv.uid).map Prod.fst = some pw1 := m.hpw
  constructor
  · simp only [EagerIdealState.freshPartnerOutcome, EagerIdealState.sessionPassword,
      show partner (1 : Fin 2) = 0 by decide, m.h0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      m.hfs0, m.hpw1, m.huid1, m.huid0, ← m.huid, m.hrec0_fr, hpw, beq_self_eq_true, Bool.and_self]
    rcases rec0.outcome with _ | (_ | _) <;> rfl
  · simp only [EagerIdealState.freshPartnerOutcome, EagerIdealState.sessionPassword,
      show partner (0 : Fin 2) = 1 by decide, m.h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      m.hfs1, m.huid0, hpw, m.hpw1, m.huid1, m.huid.symm, m.hrec1_fr, beq_self_eq_true,
      Bool.and_self]
    rcases rec1.outcome with _ | (_ | _) <;> rfl

private def ghostAfterServerConfirm (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (cl : SimClientRec) (rec1 : APAKESessionRecord (List Bool)) (tagS : List Bool)
    (b₁ : PAKEKeyBundle) (out : APAKEOutput (List Bool)) : GhostState :=
  { g with
    e := { g.e with
      simClients := Function.update g.e.simClients sid (some { cl with confirmed := true })
      fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
        (some { rec1 with outcome := some out }) }
    blindTagS := if (cl.pakeStatus != .compromised &&
        !g.idealAcceptServerConfirm C sid cl b₁ tagS) then (sid, tagS) :: g.blindTagS
      else g.blindTagS }

private def ghostAfterClientConfirm (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (sv : SimServerRec) (rec0 : APAKESessionRecord (List Bool)) (tagC : List Bool)
    (b₀ : PAKEKeyBundle) (out : APAKEOutput (List Bool)) : GhostState :=
  { g with
    e := { g.e with
      simServers := Function.update g.e.simServers sid (some { sv with confirmed := true })
      fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
        (some { rec0 with outcome := some out }) }
    blindTagC := if (sv.pakeStatus != .compromised &&
        !g.idealAcceptClientConfirm C sid sv b₀ tagC) then (sid, tagC) :: g.blindTagC
      else g.blindTagC }

private theorem ghostStep_confirm_fresh_reject_core {α β : Type} {cOther : Prop} [Decidable cOther]
    (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (eMarked : EagerIdealState) (rec : APAKESessionRecord (List Bool))
    (hfs : eMarked.fSessions (PAKESessionKey.mk p sid) = some rec)
    (hout : rec.outcome = none) (hfr : rec.status = .fresh)
    (acc : Bool) (optPartner : Option β) (getStatus : β → PAKEStatus) (getUid : β → APAKEUserId)
    (getSalt : β → List Bool) (getBundle : β → Option PAKEKeyBundle)
    (getKc : PAKEKeyBundle → List Bool) (myUid : APAKEUserId) (mySalt tag : List Bool)
    (hacc_eq : acc = (optPartner.bind fun r => (getBundle r).map fun b =>
      decide (getStatus r = .fresh ∧ getUid r = myUid ∧ getSalt r = mySalt ∧ tag = getKc b)).getD
        false)
    (wrap : EagerIdealState → α)
    (hfpo : ¬cOther → ∀ r b, optPartner = some r → getBundle r = some b →
      getStatus r = .fresh → getUid r = myUid → getSalt r = mySalt → tag = getKc b →
      eMarked.freshPartnerOutcome C p sid rec = some .abort) :
    (if (if cOther then false else acc) then eMarked.applyNewKey keyLen κ C sid p none
      else PMF.pure (eMarked.applyAbort sid p)).map wrap =
      PMF.pure (wrap { eMarked with
        fSessions := Function.update eMarked.fSessions
          (PAKESessionKey.mk p sid) (some { rec with outcome := some .abort }) }) := by
  have hab : eMarked.applyAbort sid p = { eMarked with
      fSessions := update eMarked.fSessions (.mk p sid)
        (some { rec with outcome := some .abort }) } :=
    by simp [EagerIdealState.applyAbort, hfs, hout]
  by_cases hc : cOther
  · simp [hc, PMF.pure_map, hab]
  rw [hacc_eq]
  rcases hp : optPartner with _ | r
  · simp [hc, PMF.pure_map, hab]
  rcases hb : getBundle r with _ | b
  · simp [hc, hb, PMF.pure_map, hab]
  by_cases hpr : getStatus r = .fresh ∧ getUid r = myUid ∧ getSalt r = mySalt ∧ tag = getKc b
  · rcases hpr with ⟨hpr_fr, hpr_u, hpr_s, hpr_t⟩
    simp [hc, hb, hpr_fr, hpr_u, hpr_s, hpr_t, EagerIdealState.applyNewKey,
      hfs, hout, hfr, hfpo hc r b hp hb hpr_fr hpr_u hpr_s hpr_t, PMF.pure_map]
  · simp [hc, hb, hpr, PMF.pure_map, hab]

private theorem exists_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β}
    (h : (o.bind f).isSome = true) : ∃ a b, o = some a ∧ f a = some b := by
  rcases Option.isSome_iff_exists.mp h with ⟨b, hb⟩
  rcases Option.bind_eq_some_iff.mp hb with ⟨a, ha, hfa⟩
  exact ⟨a, b, ha, hfa⟩

private theorem buildMidState_confirm_maps (C : Finset (Fin 2)) (g g' : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (sid : PAKESessionId)
    (hfm : ∀ s', g'.isFreshMatch C s' = g.isFreshMatch C s')
    (hss_ne : ∀ s', s' ≠ sid → g'.e.simServers s' = g.e.simServers s')
    (hsc_ne : ∀ s', s' ≠ sid → g'.e.simClients s' = g.e.simClients s')
    (hfs_ne : ∀ p s', s' ≠ sid → g'.e.fSessions (.mk p s') = g.e.fSessions (.mk p s'))
    (hsh : g.isFreshMatch C sid = true →
      (match (g'.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g'.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras sid).1.key) =
      (match (g.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras sid).1.key))
    (out : APAKEOutput (List Bool))
    (svr' : PAKESessionId → Option MidServerRec) (cl' : PAKESessionId → Option MidClientRec)
    (hside :
      (∃ msv sv, (buildMidState C g roFn extras).servers sid = some msv ∧
        g.e.simServers sid = some sv ∧
        g'.e.simServers sid = some { sv with confirmed := true } ∧
        g'.e.simClients sid = g.e.simClients sid ∧
        g'.e.fSessions (.mk 1 sid) = g.e.fSessions (.mk 1 sid) ∧
        (g'.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome = some out ∧
        svr' = Function.update (buildMidState C g roFn extras).servers sid
          (some { msv with outcome := some out }) ∧
        cl' = (buildMidState C g roFn extras).clients) ∨
      (∃ mcl cl rec1, (buildMidState C g roFn extras).clients sid = some mcl ∧
        g.e.simClients sid = some cl ∧
        g'.e.simClients sid = some { cl with confirmed := true } ∧
        g'.e.simServers sid = g.e.simServers sid ∧
        g'.e.fSessions (.mk 0 sid) = g.e.fSessions (.mk 0 sid) ∧
        g.e.fSessions (.mk 1 sid) = some rec1 ∧
        g'.e.fSessions (.mk 1 sid) = some { rec1 with outcome := some out } ∧
        svr' = (buildMidState C g roFn extras).servers ∧
        cl' = Function.update (buildMidState C g roFn extras).clients sid
          (some { mcl with outcome := some out })))
    (hrc : g'.e.roCache = g.e.roCache := by rfl) (hfi : g'.e.files = g.e.files := by rfl)
    (hfxr : g'.fixedRO = g.fixedRO := by rfl) :
    (buildMidState C g' roFn extras).servers = svr' ∧
    (buildMidState C g' roFn extras).clients = cl' ∧
    (∀ s', (svr' s').bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers s').bind MidServerRec.pakeBundle) ∧
    (∀ s', (cl' s').bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients s').bind MidClientRec.pakeBundle) := by
  have hne_both (s') (hne : s' ≠ sid) :
      (buildMidState C g' roFn extras).servers s' = (buildMidState C g roFn extras).servers s' ∧
      (buildMidState C g' roFn extras).clients s' = (buildMidState C g roFn extras).clients s' := by
    simp only [buildMidState, hrc, hfi, hfxr, hfm s', hss_ne s' hne, hsc_ne s' hne,
      hfs_ne 0 s' hne, hfs_ne 1 s' hne, and_self]
  have hopt {st : PAKEStatus} {bComp bElse : PAKEKeyBundle → PAKEKeyBundle}
      {k₁ k₂ : List Bool} {kcS kcC : PAKEKeyBundle → List Bool}
      (o : Option PAKEKeyBundle) (hk : g.isFreshMatch C sid = true → k₁ = k₂) :
      o.map (fun b => match st with
        | .compromised => bComp b
        | _ => if g.isFreshMatch C sid then PAKEKeyBundle.mk k₁ (kcS b) (kcC b) else bElse b) =
      o.map (fun b => match st with
        | .compromised => bComp b
        | _ => if g.isFreshMatch C sid then PAKEKeyBundle.mk k₂ (kcS b) (kcC b) else bElse b) :=
    congrArg (Option.map · o) (funext fun _ => by
      by_cases h : g.isFreshMatch C sid = true <;> cases st <;> simp [h, hk])
  rcases hside with
    ⟨msv, sv, hmsv, hss, hss', hsc', hfs1', ho0, rfl, rfl⟩ |
    ⟨mcl, cl, rec1, hmcl, hsc, hsc', hss', hfs0', hfs1, hfs1', rfl, rfl⟩
  · have hsh' (hfm' : g.isFreshMatch C sid = true) := by
      have hk := hsh hfm'
      simp only [ho0, hfs1'] at hk
      exact hk
    refine ⟨funext fun s' => by
        rcases eq_or_ne s' sid with rfl | hne
        · have hm := Option.some.inj
            (by simpa only [buildMidState, hss, Option.map_some] using hmsv)
          simp only [update_self, ← hm, buildMidState, hrc, hfi, hfxr, hfm s', hss', hsc', hfs1',
            ho0, Option.map_some]
          exact congrArg (some <| MidServerRec.mk _ _ _ _ · _) (hopt _ hsh')
        · rw [update_of_ne hne, (hne_both s' hne).1],
      funext fun s' => by
        rcases eq_or_ne s' sid with rfl | hne
        · simp only [buildMidState, hrc, hfi, hfxr, hfm s', hss, hss', hsc', hfs1', ho0,
            Option.bind_some]
          cases hr : g.e.fSessions (.mk 1 s') with | none => rfl | some _ =>
          cases g.e.simClients s' with | none => rfl | some _ =>
          simp only [Option.map_some]
          refine congrArg (some <| MidClientRec.mk _ _ _ _ _ · _) (hopt _ fun hfm' => ?_)
          have hk := hsh' hfm'
          simp only [hr, Option.bind_some] at hk
          exact hk
        · exact (hne_both s' hne).2,
      fun s' => by by_cases h : s' = sid <;> simp [h, hmsv], fun _ => rfl⟩
  · have hsh' (hfm' : g.isFreshMatch C sid = true) := by
      have hk := hsh hfm'
      simp only [hfs0', hfs1, hfs1', Option.bind_some] at hk
      exact hk
    refine ⟨funext fun s' => by
        rcases eq_or_ne s' sid with rfl | hne
        · simp only [buildMidState, hrc, hfi, hfxr, hfm s', hss', hsc, hsc', hfs0', hfs1, hfs1',
            Option.bind_some]
          cases g.e.simServers s' with | none => rfl | some _ =>
          simp only [Option.map_some]
          exact congrArg (some <| MidServerRec.mk _ _ _ _ · _) (hopt _ hsh')
        · exact (hne_both s' hne).1,
      funext fun s' => by
        rcases eq_or_ne s' sid with rfl | hne
        · have hm := Option.some.inj
            (by simpa only [buildMidState, hfs1, hsc, Option.map_some] using hmcl)
          simp only [update_self, ← hm, buildMidState, hrc, hfi, hfxr, hfm s', hss', hsc', hfs0',
            hfs1', Option.map_some, Option.bind_some]
          exact congrArg (some <| MidClientRec.mk _ _ _ _ _ · _) (hopt _ hsh')
        · rw [update_of_ne hne, (hne_both s' hne).2],
      fun _ => rfl, fun s' => by by_cases h : s' = sid <;> simp [h, hmcl]⟩

private theorem confirm_bad_and_out_eq (len : ℕ) (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (svr' : PAKESessionId → Option MidServerRec) (cl' : PAKESessionId → Option MidClientRec)
    (hmaps : (buildMidState C g' roFn extras).servers = svr' ∧
      (buildMidState C g' roFn extras).clients = cl' ∧
      (∀ s', (svr' s').bind MidServerRec.pakeBundle =
        ((buildMidState C g roFn extras).servers s').bind MidServerRec.pakeBundle) ∧
      (∀ s', (cl' s').bind MidClientRec.pakeBundle =
        ((buildMidState C g roFn extras).clients s').bind MidClientRec.pakeBundle))
    (status : PAKEStatus) (ia : Bool) (sid : PAKESessionId) (b mb : PAKEKeyBundle)
    (kcOf : PAKEKeyBundle → List Bool) (tag : List Bool) (isServer : Bool)
    (partnerOut : Option (APAKEOutput (List Bool))) (out : APAKEOutput (List Bool))
    (hout : out = confirmWantOut len ia status b.key partnerOut (extras sid).1.key)
    (hplen : ∀ k, partnerOut = some (.key k) → k.length = len)
    (hflen : (extras sid).1.key.length = len)
    (hbtS : g'.blindTagS = if !isServer && status != .compromised && !ia then
        (sid, tag) :: g.blindTagS else g.blindTagS)
    (hbtC : g'.blindTagC = if isServer && status != .compromised && !ia then
        (sid, tag) :: g.blindTagC else g.blindTagC)
    (hfx : if isServer then
        (match ((buildMidState C g roFn extras).servers sid).bind MidServerRec.pakeBundle with
          | some x => x.kcC == tag | none => false) = (kcOf mb == tag)
      else
        (match ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle with
          | some x => x.kcS == tag | none => false) = (kcOf mb == tag))
    (hcomp : status = .compromised → mb = b ∧ ia = decide (tag = kcOf b))
    (hint : status = .interrupted → ia = false)
    (hfr : status = .fresh → ia = true → kcOf mb = tag ∧
      mb.key = match (generalizing := false) partnerOut with
        | some (.key k) => k | _ => (extras sid).1.key)
    (hunch : g'.e.roCache = g.e.roCache ∧ g'.e.files = g.e.files ∧
      g'.e.pakeOrder = g.e.pakeOrder ∧ g'.fixedRO = g.fixedRO ∧ g'.honestKeys = g.honestKeys ∧
      g'.saltBad = g.saltBad ∧ g'.blindGuesses = g.blindGuesses :=
      by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    { buildMidState C g roFn extras with
      servers := svr'
      clients := cl'
      bad := (buildMidState C g roFn extras).bad || decide (decide (tag = kcOf mb) ≠ ia) } =
      buildMidState C g' roFn extras ∧
    out = if ia = true ∧ mb.key.length = len then .key mb.key else .abort := by
  rcases hmaps with ⟨hsvr, hcl, hsb, hcb⟩
  rcases hunch with ⟨hrc, hfi, hpo, hfxr, hhk, hsalt, hbg⟩
  refine ⟨Eq.symm (MidState.ext (by simp [buildMidState, hrc, hfi, hfxr])
    (by simp [buildMidState, hrc]) (by simp [buildMidState, hfxr]) (by simp [buildMidState, hhk])
    hsvr hcl (by simp [buildMidState, hpo]) (by
      rw [buildMidState_bad_eq C g' hinv' roFn extras, buildMidState_bad_eq C g hinv roFn extras]
      simp only [hsvr, hcl, hsb, hcb, hsalt, hbg, hbtS, hbtC,
        show (buildMidState C g' roFn extras).allROOutputs =
            (buildMidState C g roFn extras).allROOutputs by
          simp [buildMidState, MidState.allROOutputs, hrc, hfxr, hhk],
        show ∀ q, (buildMidState C g' roFn extras).roLookup q =
            (buildMidState C g roFn extras).roLookup q from fun q => by
          simp [buildMidState, MidState.roLookup, hrc, hfxr]]
      have hc : status = .compromised → ia = decide (tag = kcOf mb) := fun h =>
        (hcomp h).1 ▸ (hcomp h).2
      cases isServer <;>
        simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hfx ⊢
      · rw [Bool.or_right_comm _ _ (decide _)]
        exact congrArg (· || _)
          (confirm_bad_bool _ _ _ _ status ia tag (kcOf mb) hfx hc hint fun h1 h2 => (hfr h1 h2).1)
      · exact confirm_bad_bool _ _ _ _ status ia tag (kcOf mb) hfx hc hint fun h1 h2 =>
          (hfr h1 h2).1)), ?_⟩
  cases ia with
  | false => simpa [confirmWantOut] using hout
  | true => cases status with
    | compromised => simpa [confirmWantOut, (hcomp rfl).1] using hout
    | interrupted => exact absurd (hint rfl) (by decide)
    | fresh =>
      rw [(hfr rfl rfl).2]
      rcases hpo : partnerOut with _ | (_ | _)
      · simpa [confirmWantOut, hpo, hflen] using hout
      · simpa [confirmWantOut, hpo, hplen _ hpo] using hout
      · simpa [confirmWantOut, hpo, hflen] using hout

private theorem g2Relate_comm_confirm_guard {R : Type} (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : PAKEtoAPAKENetQ) (g : GhostState)
    (party : Fin 2) (optRec : Option R) (confirmed : R → Bool) (bundle : R → Option PAKEKeyBundle)
    (hnoop : (party ∈ C ∨ (party ∉ C ∧ optRec = none) ∨
        ∃ r, party ∉ C ∧ optRec = some r ∧
          (confirmed r = true ∨ (confirmed r = false ∧ bundle r = none))) →
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack false)), g) ∧
      ∀ roFn extras, midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
        PMF.pure (.inr (.inl (.ack false)), buildMidState C g roFn extras))
    (hactive : party ∉ C → ∀ r b, optRec = some r → confirmed r = false → bundle r = some b →
      (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g).bind
          (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
        (g2Relate outLen keyLen kcLen κ C g).bind
          (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))))) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))) := by
  have hdet (h) := g2Relate_comm_noop outLen keyLen kcLen κ C g _ _ _ (hnoop h).1
    fun roFn _ ex _ => (hnoop h).2 roFn ex
  by_cases hp : party ∈ C
  · exact hdet (Or.inl hp)
  rcases hopt : optRec with _ | r
  · exact hdet (Or.inr (Or.inl ⟨hp, hopt⟩))
  cases hcf : confirmed r with
  | true => exact hdet (Or.inr (Or.inr ⟨r, hp, hopt, Or.inl hcf⟩))
  | false =>
    rcases hbn : bundle r with _ | b
    · exact hdet (Or.inr (Or.inr ⟨r, hp, hopt, Or.inr ⟨hcf, hbn⟩⟩))
    · exact hactive hp r b hopt hcf hbn

private theorem g2Relate_comm_confirm_cases (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : PAKEtoAPAKENetQ) (sid : PAKESessionId) (g : GhostState)
    (status : PAKEStatus) (b : PAKEKeyBundle) (tag : List Bool)
    (kcOf : PAKEKeyBundle → List Bool) (ia : Bool)
    (partnerOut : Option (APAKEOutput (List Bool)))
    (mkG : APAKEOutput (List Bool) → GhostState)
    (hact_sid : sid ∈ g.activeSids)
    (hinv_step : ∀ a g', (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer q))) g).support → GhostInv C g')
    (hmid : ∀ out roFn extras,
      (extras sid).1.key.length = keyLen κ →
      out = confirmWantOut (keyLen κ) ia status b.key partnerOut (extras sid).1.key →
      GhostInv C (mkG out) →
      midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
        PMF.pure (.inr (.inl (.ack true)), buildMidState C (mkG out) roFn extras))
    (hnonfresh : status ≠ .fresh →
      ia = (decide (status = .compromised) && decide (tag = kcOf b)) ∧
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack true)),
          mkG (if status = .compromised ∧ tag = kcOf b ∧ b.key.length = keyLen κ then .key b.key
            else .abort)))
    (hfresh_neg : status = .fresh → ia = false →
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack true)), mkG .abort))
    (hfresh_pos : status = .fresh → ia = true →
      (∀ k, (mkG (.key k)).isFreshMatch C sid = true) ∧
      (∀ k, (∃ k', ((mkG (.key k)).e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome =
          some (.key k')) ∨
        (∃ k', ((mkG (.key k)).e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome =
          some (.key k'))) ∧
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        (match (generalizing := false) partnerOut with
          | some (.key k) => PMF.pure (mkG (.key k))
          | _ => (BitString.uniformList (keyLen κ)).map fun k => mkG (.key k)).map
          (.inr (.inl (.ack true)), ·))
    (hpend : ∀ out, (mkG out).pendingRO = g.pendingRO := by exact fun _ => rfl)
    (hact : ∀ out, (mkG out).activeSids = g.activeSids := by exact fun _ => rfl) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))) := by
  have hdet (out) (hgs : ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack true)), mkG out))
      (hout : ∀ ex : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle,
        out = confirmWantOut (keyLen κ) ia status b.key partnerOut (ex sid).1.key) :=
    hgs ▸ g2Relate_comm_det outLen keyLen kcLen κ C g (mkG out) _ _ (hpend out) (hact out)
      fun roFn _ ex hex =>
        hmid out roFn ex
          (sampleSessionExtras_fst_key_length keyLen kcLen κ g.activeSids ex hex sid hact_sid)
          (hout ex) (hinv_step (.inr (.inl (.ack true))) (mkG out) (by simp [hgs]))
  by_cases hst : status = .fresh
  · cases hia : ia with
    | false => exact hdet .abort (hfresh_neg hst hia) fun _ => by simp [confirmWantOut, hia]
    | true =>
      obtain ⟨hfm', hkey', hgs_eq⟩ := hfresh_pos hst hia
      by_cases hpk : ∃ k0, partnerOut = some (.key k0)
      · obtain ⟨k0, hpo⟩ := hpk
        exact hdet (.key k0) (by simpa [hpo] using hgs_eq) fun _ => by
          simp [confirmWantOut, hia, hst, hpo]
      · have hgs : ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
            (BitString.uniformList (keyLen κ)).map fun k =>
              (.inr (.inl (.ack true)), mkG (.key k)) := by
          rcases hpo : partnerOut with _ | (_ | _) <;> simp_all [PMF.map_comp, comp_def]
        rw [hgs]
        dsimp only [g2Relate]
        simp only [hpend, hact, pmf_norm, comp_def]
        rw [PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun roFn _ => ?_
        simp_rw [sampleSessionExtras_pull keyLen kcLen κ g.activeSids sid hact_sid]
        simp only [pmf_norm, comp_def]
        let body (ex0 : PAKEKeyBundle) (k : List Bool) :
            PMF (PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer q))) × MidState) :=
          (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
            (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).bind
              fun fRest => PMF.pure (.inr (.inl (.ack true)), buildMidState C (mkG (.key k))
                roFn (update fRest sid (ex0, ex1)))
        have hswap : ((BitString.uniformList (keyLen κ)).bind fun k =>
            (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 => body ex0 k) =
            (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 => body ex0 ex0.key := by
          rw [PMF.bind_comm, show ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
              (BitString.uniformList (keyLen κ)).bind fun k => body ex0 k) =
              ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
                (BitString.uniformList (keyLen κ)).map (ex0, ·)).bind fun p => body p.1 p.2 by
              simp only [pmf_norm, comp_def], sampleKeyBundle_swap_key]
          simp only [pmf_norm, comp_def]
          exact PMF.bind_congr_on_support _ _ _ fun ex0 _ => by
            simp only [body, buildMidState_extras_fst_key_indep C _ roFn _ sid ex0 _ _
              (hfm' ex0.key) (hkey' ex0.key), PMF.bind_const]
        exact hswap.trans (PMF.bind_congr_on_support _ _ _ fun ex0 hex0 =>
          PMF.bind_congr_on_support _ _ _ fun ex1 _ =>
          PMF.bind_congr_on_support _ _ _ fun fRest _ => (hmid (.key ex0.key) roFn
            (update fRest sid (ex0, ex1))
            (by
              simp only [update_self]
              rw [eval_sampleKeyBundle] at hex0
              supp_cases hex0
              exact BitString.length_of_mem_support_uniformList ‹_›)
            (by rcases hpo : partnerOut with _ | (_ | _) <;> simp_all [confirmWantOut])
            (hinv_step _ _ (by
              rw [hgs, PMF.mem_support_map_iff]
              rw [eval_sampleKeyBundle] at hex0
              supp_cases hex0
              exact ⟨_, by assumption, rfl⟩))).symm)
  · obtain ⟨hia, hgs⟩ := hnonfresh hst
    exact hdet _ hgs fun _ => by
      cases hst' : status <;> simp_all [confirmWantOut, ite_and]

private theorem outcome_none_of_confirmed_false {α : Type} {c : Bool} {o : Option α}
    (hconf : c = true ↔ o.isSome = true) (hcf : c = false) : o = none := by
  cases o <;> simp_all

open EagerIdealState GhostState in
/-- Exact commutation between `ghostStep` and `midStep false` on `deliverServerConfirm`. -/
theorem g2Relate_comm_deliverServerConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagS : List Bool)
    (g : GhostState) (hinv : GhostInv C g) (hkl : GhostKeyLenInv keyLen κ g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverServerConfirm sid tagS))))) := by
  refine g2Relate_comm_confirm_guard saltLen outLen keyLen kcLen κ C _ g 1 (g.e.simClients sid)
    SimClientRec.confirmed SimClientRec.pakeBundle (fun hno => ?_) fun h1 cl b₁ hsc hcf hbn => ?_
  · rcases hno with h1 | ⟨h1, hsc⟩ | ⟨cl, h1, hsc, hcf | ⟨hcf, hbn⟩⟩
    · exact ⟨by simp [ghostStep, h1], fun _ _ => by simp [midStep, midStepOuterNet, h1]⟩
    · exact ⟨by simp [ghostStep, h1, hsc], fun _ _ => by
        cases hfs : g.e.fSessions (.mk 1 sid) <;>
          simp [midStep, midStepOuterNet, buildMidState, h1, hfs, hsc]⟩
    · obtain ⟨_, ⟨_, _, hfs1, _, _, _, _, _, hconf1, _⟩, _⟩ := hinv.simCl sid cl hsc
      exact ⟨by simp [ghostStep, h1, hsc, hcf], fun _ _ => by
        simp [midStep, midStepOuterNet, buildMidState, h1, hfs1, hsc,
          Option.isNone_eq_false_iff.mpr (hconf1.mp hcf)]⟩
    · obtain ⟨_, ⟨_, _, hfs1, _, _, _, _, _, hconf1, _⟩, _⟩ := hinv.simCl sid cl hsc
      exact ⟨by simp [ghostStep, h1, hsc, hcf, hbn], fun _ _ => by
        simp [midStep, midStepOuterNet, buildMidState, h1, hfs1, hsc, hbn,
          outcome_none_of_confirmed_false hconf1 hcf]⟩
  · obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hfr1, hcomp1, hconf1, _⟩, hact1⟩ :=
      hinv.simCl sid cl hsc
    have hrec1_out := outcome_none_of_confirmed_false hconf1 hcf
    refine g2Relate_comm_confirm_cases saltLen outLen keyLen kcLen κ C _ sid g
      cl.pakeStatus b₁ tagS PAKEKeyBundle.kcS (g.idealAcceptServerConfirm C sid cl b₁ tagS)
      ((g.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome)
      (ghostAfterServerConfirm C g sid cl rec1 tagS b₁) (hact1 (by simp [hbn]))
      (ghostStep_deliverServerConfirm_inv saltLen outLen keyLen kcLen κ C sid tagS g hinv)
      (fun out roFn ex hflen hout hinv' => ?_) (fun hst => ?_) (fun hst hia => ?_) fun hst hia => ?_
    · obtain ⟨mcl, mb₁, hmcl, hmb⟩ := exists_bind_eq_some (show
        (((buildMidState C g roFn ex).clients sid).bind MidClientRec.pakeBundle).isSome = true by
          simp [buildMidState, hfs1, hsc, hbn])
      have hmcl_def : _ = mcl := Option.some.inj
        (by simpa only [buildMidState, hfs1, hsc, Option.map_some] using hmcl)
      have hmb_def : _ = some mb₁ := hmcl_def ▸ hmb
      obtain ⟨hst_eq, hout_mb⟩ := confirm_bad_and_out_eq (keyLen κ) C g _ hinv hinv' roFn ex _ _
        (buildMidState_confirm_maps C g (ghostAfterServerConfirm C g sid cl rec1 tagS b₁ out) roFn
          ex sid (isFreshMatch_of_update_client_confirm C g sid cl hsc rec1 hfs1 out _)
          (fun _ _ => rfl) (fun _ hne => update_of_ne hne ..)
          (fun p s' hne => update_of_ne (fun h => hne (congrArg PAKESessionKey.sid h)) ..)
          (fun hfm => by
            obtain ⟨_, cl', hcl', hfr, _⟩ := isFreshMatch_status hfm
            simpa only [ghostAfterServerConfirm, update_self,
              update_of_ne (show PAKESessionKey.mk 0 sid ≠ .mk 1 sid by simp), hfs1, hrec1_out,
              Option.bind_some] using (confirm_sharedKey_eq (keyLen κ) _ (ex sid).1.key b₁.key _ out
                (by simpa only [Option.some.inj (hsc.symm.trans hcl') ▸ hfr] using hout)).1)
          out _ _ (Or.inr ⟨mcl, cl, rec1, hmcl, hsc, update_self .., rfl,
            update_of_ne (show PAKESessionKey.mk 0 sid ≠ .mk 1 sid by simp) ..,
            hfs1, update_self .., rfl, rfl⟩))
        cl.pakeStatus _ sid b₁ mb₁ PAKEKeyBundle.kcS tagS false _ out hout
        (fun k hk => by
          rcases Option.bind_eq_some_iff.mp hk with ⟨rec0, hfs0, ho0⟩
          exact hkl (.mk 0 sid) rec0 k hfs0 ho0)
        hflen rfl rfl
        (by simp [hmcl, hmb])
        (fun hst => ⟨Eq.symm (by simpa [hst, hbn] using hmb_def),
          by simp [idealAcceptServerConfirm, hst]⟩)
        (fun hst => by simp [idealAcceptServerConfirm, hst])
        fun hst ha => by
          obtain ⟨_, _, _, m, ht⟩ :=
            idealAcceptServerConfirm_fresh_match hinv hsc hbn hfs1 hpw1 hst ha
          simp only [hbn, Option.map_some, hst, m.hfm, ↓reduceIte, m.hss, Option.bind_some,
            m.hsb, Option.elim_some, hrec1_out, Option.some.injEq] at hmb_def
          exact ⟨hmb_def ▸ ht.symm, congrArg PAKEKeyBundle.key hmb_def.symm⟩
      simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hmcl,
        show mcl.salt = some cl.salt from hmcl_def ▸ rfl,
        show mcl.outcome = none from hmcl_def ▸ hrec1_out, Option.isNone_none, hmb,
        buildMidState_idealAcceptServerConfirm C g hinv roFn ex sid cl b₁ tagS hsc hbn mcl mb₁
          hmcl hmb, Bool.false_eq_true, ← hout_mb]
      congr 2
      simpa only [hmb, show mcl.salt = some cl.salt from hmcl_def ▸ rfl] using hst_eq
    · cases h : cl.pakeStatus with
      | fresh => exact absurd h hst
      | interrupted => simp [idealAcceptServerConfirm, ghostStep, h1, hsc, hcf, hbn, h, applyAbort,
          hfs1, hrec1_out, ghostAfterServerConfirm]
      | compromised =>
        by_cases htag : tagS = b₁.kcS <;> by_cases hlen : b₁.key.length = keyLen κ <;>
          simp [idealAcceptServerConfirm, ghostStep, h1, hsc, hcf, hbn, h, htag, hlen, applyNewKey,
            applyAbort, hfs1, hrec1_out, hcomp1 h, ghostAfterServerConfirm]
    · simp only [ghostStep, ghostAfterServerConfirm, h1, ↓reduceIte, hsc, hcf, Bool.false_eq_true,
        hbn, hst, hia, Bool.not_false, Bool.and_self,
        show (PAKEStatus.fresh != .compromised) = true by decide]
      refine ghostStep_confirm_fresh_reject_core (cOther := (0 : Fin 2) ∈ C) keyLen κ C sid 1
        { g.e with simClients := update g.e.simClients sid (some
            { cl with pakeStatus := .fresh, pakeBundle := some b₁, confirmed := true }) }
        rec1 hfs1 hrec1_out (hfr1 hst) _ (g.e.simServers sid) SimServerRec.pakeStatus
        SimServerRec.uid SimServerRec.salt SimServerRec.pakeBundle PAKEKeyBundle.kcS cl.uid cl.salt
        tagS (by rcases g.e.simServers sid with _ | ⟨_, _, _, _ | _, _⟩ <;> rfl) _
        fun h0 sv b₀ hss hsb hsv_fr hsv_u hsv_s htag => by
          obtain ⟨_, _, ⟨rec0, hfs0, huid0, _, hrec0_fr, _⟩, _⟩ := hinv.simSvr sid sv hss
          have hpw_ne : (g.e.files cl.uid).map Prod.fst ≠ some pw1 := fun heq => by
            simp [idealAcceptServerConfirm, clientPw, regPw, *] at hia
          simp [freshPartnerOutcome, sessionPassword, partner, hrec0_fr hsv_fr, *]
    · obtain ⟨sv, b₀, rec0, m, htag⟩ :=
        idealAcceptServerConfirm_fresh_match hinv hsc hbn hfs1 hpw1 hst hia
      refine ⟨fun _ => (isFreshMatch_of_update_client_confirm C g sid cl hsc rec1 hfs1 _ _ _).trans
          m.hfm, fun k => Or.inr ⟨k, by simp [ghostAfterServerConfirm]⟩, ?_⟩
      simp only [ghostStep, h1, ↓reduceIte, hsc, hcf, Bool.false_eq_true, hbn, hst, m.h0, m.hss,
        m.hsb, m.hsv_fr, m.huid, m.hsalt, htag, and_self, decide_true, applyNewKey, hfs1,
        hrec1_out, Option.isSome_none, hfr1 hst, (m.freshPartnerOutcome _ g.e.simServers).1,
        m.hfs0, Option.bind_some]
      rcases rec0.outcome with _ | (_ | _) <;>
        simp [ghostAfterServerConfirm, hst, htag ▸ hia, hbn, hfr1 hst, PMF.map_comp, comp_def]

open EagerIdealState GhostState in
/-- Exact commutation between `ghostStep` and `midStep false` on `deliverClientConfirm`. -/
theorem g2Relate_comm_deliverClientConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagC : List Bool)
    (g : GhostState) (hinv : GhostInv C g) (hkl : GhostKeyLenInv keyLen κ g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverClientConfirm sid tagC))))) := by
  refine g2Relate_comm_confirm_guard saltLen outLen keyLen kcLen κ C _ g 0 (g.e.simServers sid)
    SimServerRec.confirmed SimServerRec.pakeBundle (fun hno => ?_) fun h0 sv b₀ hss hcf hbn => ?_
  · rcases hno with h0 | ⟨h0, hss⟩ | ⟨sv, h0, hss, hcf | ⟨hcf, hbn⟩⟩
    · exact ⟨by simp [ghostStep, h0], fun _ _ => by simp [midStep, midStepOuterNet, h0]⟩
    · exact ⟨by simp [ghostStep, h0, hss], fun _ _ => by
        simp [midStep, midStepOuterNet, buildMidState, h0, hss]⟩
    · obtain ⟨_, _, ⟨_, hfs0, _, _, _, _, hconf0, _⟩, _⟩ := hinv.simSvr sid sv hss
      exact ⟨by simp [ghostStep, h0, hss, hcf], fun _ _ => by
        simp [midStep, midStepOuterNet, buildMidState, h0, hss, hfs0,
          Option.isNone_eq_false_iff.mpr (hconf0.mp hcf)]⟩
    · obtain ⟨_, _, ⟨_, hfs0, _, _, _, _, hconf0, _⟩, _⟩ := hinv.simSvr sid sv hss
      exact ⟨by simp [ghostStep, h0, hss, hcf, hbn], fun _ _ => by
        simp [midStep, midStepOuterNet, buildMidState, h0, hss, hfs0, hbn,
          outcome_none_of_confirmed_false hconf0 hcf]⟩
  · obtain ⟨_, ⟨pw0, sf0, hfile0, _⟩, ⟨rec0, hfs0, huid0, _, hfr0, hcomp0, hconf0, _⟩, hact0⟩ :=
      hinv.simSvr sid sv hss
    have hrec0_out := outcome_none_of_confirmed_false hconf0 hcf
    refine g2Relate_comm_confirm_cases saltLen outLen keyLen kcLen κ C _ sid g
      sv.pakeStatus b₀ tagC PAKEKeyBundle.kcC (g.idealAcceptClientConfirm C sid sv b₀ tagC)
      ((g.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome)
      (ghostAfterClientConfirm C g sid sv rec0 tagC b₀) (hact0 (by simp [hbn]))
      (ghostStep_deliverClientConfirm_inv saltLen outLen keyLen kcLen κ C sid tagC g hinv)
      (fun out roFn ex hflen hout hinv' => ?_) (fun hst => ?_) (fun hst hia => ?_) fun hst hia => ?_
    · obtain ⟨msv, mb₀, hmsv, hmb⟩ := exists_bind_eq_some (show
        (((buildMidState C g roFn ex).servers sid).bind MidServerRec.pakeBundle).isSome = true by
          simp [buildMidState, hss, hbn])
      have hmsv_def : _ = msv := Option.some.inj
        (by simpa only [buildMidState, hss, Option.map_some] using hmsv)
      have hmb_def : _ = some mb₀ := hmsv_def ▸ hmb
      obtain ⟨hst_eq, hout_mb⟩ := confirm_bad_and_out_eq (keyLen κ) C g _ hinv hinv' roFn ex _ _
        (buildMidState_confirm_maps C g (ghostAfterClientConfirm C g sid sv rec0 tagC b₀ out) roFn
          ex sid (isFreshMatch_of_update_server_confirm C g sid sv hss rec0 hfs0 out _)
          (fun _ hne => update_of_ne hne ..) (fun _ _ => rfl)
          (fun p s' hne => update_of_ne (fun h => hne (congrArg PAKESessionKey.sid h)) ..)
          (fun hfm => by
            obtain ⟨⟨sv', hsv', hfr, _⟩, _⟩ := isFreshMatch_status hfm
            simpa only [ghostAfterClientConfirm, update_self,
              update_of_ne (show PAKESessionKey.mk 1 sid ≠ .mk 0 sid by simp), hfs0, hrec0_out,
              Option.bind_some] using (confirm_sharedKey_eq (keyLen κ) _ (ex sid).1.key b₀.key _ out
                (by simpa only [Option.some.inj (hss.symm.trans hsv') ▸ hfr] using hout)).2)
          out _ _ (Or.inl ⟨msv, sv, hmsv, hss, update_self .., rfl,
            update_of_ne (show PAKESessionKey.mk 1 sid ≠ .mk 0 sid by simp) ..,
            by simp [ghostAfterClientConfirm], rfl, rfl⟩))
        sv.pakeStatus _ sid b₀ mb₀ PAKEKeyBundle.kcC tagC true _ out hout
        (fun k hk => by
          rcases Option.bind_eq_some_iff.mp hk with ⟨rec1, hfs1, ho1⟩
          exact hkl (.mk 1 sid) rec1 k hfs1 ho1)
        hflen rfl rfl
        (by simp [hmsv, hmb])
        (fun hst => ⟨Eq.symm (by simpa [hst, hbn] using hmb_def),
          by simp [idealAcceptClientConfirm, hst]⟩)
        (fun hst => by simp [idealAcceptClientConfirm, hst])
        fun hst ha => by
          obtain ⟨_, _, _, _, m, htag⟩ :=
            idealAcceptClientConfirm_fresh_match hinv hss hbn hfs0 hst ha
          simp only [hbn, Option.map_some, hst, m.hfm, ↓reduceIte, m.hsc, Option.bind_some,
            m.hcb, Option.elim_some, hfs0, hrec0_out, Option.some.injEq] at hmb_def
          exact ⟨hmb_def ▸ htag.symm, congrArg PAKEKeyBundle.key hmb_def.symm⟩
      simp only [midStep, midStepOuterNet, h0, ↓reduceIte, hmsv,
        show msv.outcome = none from hmsv_def ▸ by simp only [hfs0, Option.bind_some, hrec0_out],
        Option.isNone_none, hmb, buildMidState_idealAcceptClientConfirm C g hinv roFn ex sid sv b₀
          tagC hss hbn msv mb₀ hmsv hmb, Bool.false_eq_true, ← hout_mb]
      congr 2
      simpa only [hmb] using hst_eq
    · cases h : sv.pakeStatus with
      | fresh => exact absurd h hst
      | interrupted => simp [idealAcceptClientConfirm, ghostStep, h0, hss, hcf, hbn, h, applyAbort,
          hfs0, hrec0_out, ghostAfterClientConfirm]
      | compromised =>
        by_cases htag : tagC = b₀.kcC <;> by_cases hlen : b₀.key.length = keyLen κ <;>
          simp [idealAcceptClientConfirm, ghostStep, h0, hss, hcf, hbn, h, htag, hlen, applyNewKey,
            applyAbort, hfs0, hrec0_out, hcomp0 h, ghostAfterClientConfirm]
    · simp only [ghostStep, ghostAfterClientConfirm, h0, ↓reduceIte, hss, hcf, Bool.false_eq_true,
        hbn, hst, hia, Bool.not_false, Bool.and_self,
        show (PAKEStatus.fresh != .compromised) = true by decide]
      refine ghostStep_confirm_fresh_reject_core (cOther := (1 : Fin 2) ∈ C) keyLen κ C sid 0
        { g.e with simServers := update g.e.simServers sid (some
            { sv with pakeStatus := .fresh, pakeBundle := some b₀, confirmed := true }) }
        rec0 hfs0 hrec0_out (hfr0 hst) _ (g.e.simClients sid) SimClientRec.pakeStatus
        SimClientRec.uid SimClientRec.salt SimClientRec.pakeBundle PAKEKeyBundle.kcC sv.uid sv.salt
        tagC (by rcases g.e.simClients sid with _ | ⟨_, _, _, _ | _, _⟩ <;> rfl) _
        fun h1 cl b₁ hsc hcb hcl_fr hcl_u hcl_s htag => by
          obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hrec1_fr, _⟩, _⟩ := hinv.simCl sid cl hsc
          have hne : pw1 ≠ pw0 := fun heq => by
            simp [idealAcceptClientConfirm, clientPw, regPw, *] at hia
          simp [freshPartnerOutcome, sessionPassword, partner, hrec1_fr hcl_fr, *]
    · obtain ⟨cl, b₁, rec1, _, m, htag⟩ :=
        idealAcceptClientConfirm_fresh_match hinv hss hbn hfs0 hst hia
      refine ⟨fun _ => (isFreshMatch_of_update_server_confirm C g sid sv hss rec0 hfs0 _ _ _).trans
          m.hfm, fun k => Or.inl ⟨k, by simp [ghostAfterClientConfirm]⟩, ?_⟩
      simp only [ghostStep, h0, ↓reduceIte, hss, hcf, Bool.false_eq_true, hbn, hst, m.h1, m.hsc,
        m.hcb, m.hcl_fr, m.huid.symm, m.hsalt.symm, htag, and_self, decide_true, applyNewKey,
        hfs0, hrec0_out, Option.isSome_none, hfr0 hst, (m.freshPartnerOutcome g.e.simClients _).2,
        m.hfs1, Option.bind_some]
      rcases rec1.outcome with _ | (_ | _) <;>
        simp [ghostAfterClientConfirm, hst, htag ▸ hia, hbn, hfr0 hst, PMF.map_comp, comp_def]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
