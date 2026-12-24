/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInvBack
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSimConfirm
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSimTestPwd
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B3c-ii): `G₂`-to-`G₁` `newKey` Commutation & Full Simulation Theorem

Proves the deferred-sampling commutation between `ghostStep` (`G₂`) and `midStep false` (`G₁`) on
`fpake.newKey`, and assembles the full `G₂`-to-`G₁` simulation-until-`saltBad` coupling together
with its output-closeness (`closeTo_g1_idealEager`) and bad-event transfer (`g1_bad_le_g2`)
corollaries.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_inr_saltBad_eq`: every `.inr` network or
  sub-functionality query leaves `GhostState.saltBad` unchanged.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.closeTo_g1_idealEager`: output closeness between `G₁` and
  `idealEagerStep` bounded by `Pr_{G₂}[saltBad = true]`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g1_bad_le_g2`: bad-event transfer bounding `Pr_{G₁}[bad]`
  by `Pr_{G₂, g2Relate}[bad] + Pr_{G₂}[saltBad = true]`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability Function
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared `newKey` PMF-commutation and `buildMidState` congruence helpers -/

private abbrev GhostState.setSvrBundle (g : GhostState) (sid : PAKESessionId)
    (sv : SimServerRec) (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool) :
    GhostState :=
  { g with
    e := { g.e with
      simServers := Function.update g.e.simServers sid (some { sv with pakeBundle := some b }) }
    activeSids := sids'
    eagerTagHit := eth' }

private abbrev GhostState.setClBundle (g : GhostState) (sid : PAKESessionId)
    (cl : SimClientRec) (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool) :
    GhostState :=
  { g with
    e := { g.e with
      simClients := Function.update g.e.simClients sid (some { cl with pakeBundle := some b }) }
    activeSids := sids'
    eagerTagHit := eth' }

private abbrev MidState.setSvrBundle (s : MidState) (sid : PAKESessionId) (mb : PAKEKeyBundle) :
    MidState :=
  match s.servers sid with
  | some msv =>
    { s with servers := Function.update s.servers sid (some { msv with pakeBundle := some mb }) }
  | none => s

private abbrev MidState.setClBundle (s : MidState) (sid : PAKESessionId) (mb : PAKEKeyBundle) :
    MidState :=
  match s.clients sid with
  | some mcl =>
    { s with clients := Function.update s.clients sid (some { mcl with pakeBundle := some mb }) }
  | none => s

private theorem outcome_none_or_abort_of_no_key {o : Option (APAKEOutput (List Bool))} {b : Bool}
    (hb : b = false) (hno : ∀ k, o = some (.key k) → b = true) :
    o = none ∨ o = some .abort := by
  rcases o with _ | (k | _)
  · exact .inl rfl
  · exact absurd ((hno k rfl).symm.trans hb) (by decide)
  · exact .inr rfl

private theorem ite_decide_eq_none {P : Prop} [Decidable P] {b : Option PAKEKeyBundle}
    (h : P → b = none) : (if decide P = true then b else none) = none := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]

private theorem bind_sampleKeyBundle_kcS_eq {α : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (F : PAKEKeyBundle → PMF α) :
    ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex =>
        F { ex with kcS := b.kcS }) =
      (sampleKeyBundle keyLen kcLen κ).eval.bind F := by
  simp only [eval_sampleKeyBundle, pmf_norm, PMF.bind_const]
  rw [PMF.bind_comm]

private theorem bind_sampleKeyBundle_kcC_eq {α : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (F : PAKEKeyBundle → PMF α) :
    ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex =>
        F { ex with kcC := b.kcC }) =
      (sampleKeyBundle keyLen kcLen κ).eval.bind F := by
  simp only [eval_sampleKeyBundle, pmf_norm, PMF.bind_const]
  rw [PMF.bind_comm]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _

private theorem sampleSessionExtras_pull_active (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) (sid : PAKESessionId) (keepSnd : Bool) :
    sampleSessionExtras keyLen kcLen κ (if sid ∈ sids then sids else sid :: sids) =
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun exK =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun exDrop =>
          (sampleSessionExtras keyLen kcLen κ
            (if sid ∈ sids then sids.filter (· != sid) else sids)).map fun fRest =>
              Function.update fRest sid
                (if keepSnd then (exDrop, exK) else (exK, exDrop)) := by
  have hbase : sampleSessionExtras keyLen kcLen κ (if sid ∈ sids then sids else sid :: sids) =
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
          (sampleSessionExtras keyLen kcLen κ
            (if sid ∈ sids then sids.filter (· != sid) else sids)).map fun fRest =>
              Function.update fRest sid (ex0, ex1) := by
    by_cases hact : sid ∈ sids <;> simp only [hact, ↓reduceIte]
    · exact sampleSessionExtras_pull keyLen kcLen κ sids sid hact
    · rfl
  rw [hbase]
  cases keepSnd
  · rfl
  · exact PMF.bind_comm _ _ _

private theorem bind_sampleSessionExtras_indep {β : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) (sid : PAKESessionId) (keepSnd : Bool)
    (F : (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → PMF β)
    (G : PAKEKeyBundle → (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → PMF β)
    (h_in : sid ∈ sids → ∀ exK exD fRest,
      F (Function.update fRest sid (if keepSnd then (exD, exK) else (exK, exD))) = G exK fRest)
    (h_notIn : sid ∉ sids → ∀ exK fRest, F fRest = G exK fRest) :
    (sampleSessionExtras keyLen kcLen κ sids).bind F =
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun exK =>
        (sampleSessionExtras keyLen kcLen κ
          (if sid ∈ sids then sids.filter (· != sid) else sids)).bind fun fRest =>
            G exK fRest := by
  by_cases hact : sid ∈ sids
  · have hpull := sampleSessionExtras_pull_active keyLen kcLen κ sids sid keepSnd
    simp only [hact, ↓reduceIte] at hpull ⊢
    rw [hpull]
    simp only [pmf_norm]
    simp_rw [h_in hact, PMF.bind_const]
  · simp only [hact, ↓reduceIte]
    simp_rw [fun exK fRest => (h_notIn hact exK fRest).symm, PMF.bind_const]

private theorem g2Relate_comm_newKey_setup {α : Type} (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (μ : PMF PAKEKeyBundle) (resp : α)
    (mkG : PAKEKeyBundle → GhostState) (sids' : List PAKESessionId)
    (step : MidState → PMF (α × MidState))
    (hpend : ∀ b, (mkG b).pendingRO = g.pendingRO)
    (hact : ∀ b, (mkG b).activeSids = sids')
    (hro : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      (μ.bind fun b => (sampleSessionExtras keyLen kcLen κ sids').map fun extras =>
        (resp, buildMidState C (mkG b) roFn extras)) =
      (sampleSessionExtras keyLen kcLen κ g.activeSids).bind fun extras =>
        step (buildMidState C g roFn extras)) :
    (μ.map fun b => (resp, mkG b)).bind (fun (a, g') =>
        (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind step := by
  dsimp only [g2Relate]
  simp only [pmf_norm, hpend, hact]
  rw [PMF.bind_comm]
  exact PMF.bind_congr_on_support _ _ _ hro

private theorem ghostInv_of_ghostStep_newKey_map {α : Type}
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (p : Fin 2) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) (μ : PMF α)
    (resp : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))))
    (mkG : α → GhostState)
    (hstep : ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g =
      μ.map fun b => (resp, mkG b)) :
    ∀ b ∈ μ.support, GhostInv C (mkG b) := fun b hb => by
  have hm : (resp, mkG b) ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).support := by
    rw [hstep, PMF.mem_support_map_iff]
    exact ⟨b, hb, rfl⟩
  by_cases hp : p = 0
  · subst hp
    exact ghostStep_newKey_server_inv saltLen outLen keyLen kcLen κ C sid chosen? g hinv resp _ hm
  · exact ghostStep_newKey_client_inv saltLen outLen keyLen kcLen κ C sid p hp chosen? g hinv
      resp _ hm

private theorem isFreshMatch_eq_true_iff {C : Finset (Fin 2)} {g : GhostState}
    {sid : PAKESessionId} :
    g.isFreshMatch C sid = true ↔
      (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧
      ∃ sv cl pw, g.e.simServers sid = some sv ∧ g.e.simClients sid = some cl ∧
        g.clientPw sid = some pw ∧ sv.pakeStatus = .fresh ∧ sv.pakeBundle.isSome ∧
        cl.pakeStatus = .fresh ∧ cl.pakeBundle.isSome ∧
        sv.uid = cl.uid ∧ sv.salt = cl.salt ∧ g.regPw sv.uid = some pw := by
  unfold GhostState.isFreshMatch
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp only [hC, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun h0 h1 _ => hC.elim h0 h1
  · cases g.e.simServers sid <;> cases g.e.simClients sid <;> cases g.clientPw sid <;>
      simp [not_or.mp hC]

private theorem buildMidState_eq_at_sid (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (sid : PAKESessionId)
    (p₁ p₂ : PAKEKeyBundle × PAKEKeyBundle)
    (S_sid : Option MidServerRec) (C_sid : Option MidClientRec)
    (hf : g'.e.files = g.e.files) (hroC : g'.e.roCache = g.e.roCache)
    (hfx : g'.fixedRO = g.fixedRO) (hhk : g'.honestKeys = g.honestKeys)
    (hpo : g'.e.pakeOrder = g.e.pakeOrder) (hfs : g'.e.fSessions = g.e.fSessions)
    (hsb : g'.saltBad = g.saltBad) (hbg : g'.blindGuesses = g.blindGuesses)
    (hbS : g'.blindTagS = g.blindTagS) (hbC : g'.blindTagC = g.blindTagC)
    (hss_ne : ∀ sid', sid' ≠ sid → g'.e.simServers sid' = g.e.simServers sid')
    (hsc_ne : ∀ sid', sid' ≠ sid → g'.e.simClients sid' = g.e.simClients sid')
    (hfm_ne : ∀ sid', sid' ≠ sid → g'.isFreshMatch C sid' = g.isFreshMatch C sid')
    (hsvr_sid : (buildMidState C g' roFn (Function.update fRest sid p₁)).servers sid = S_sid)
    (hcl_sid : (buildMidState C g' roFn (Function.update fRest sid p₁)).clients sid = C_sid)
    (htS_sid : ∀ tagS, (sid, tagS) ∈ g.blindTagS →
      C_sid.bind MidClientRec.pakeBundle =
        ((buildMidState C g roFn (Function.update fRest sid p₂)).clients sid).bind
          MidClientRec.pakeBundle)
    (htC_sid : ∀ tagC, (sid, tagC) ∈ g.blindTagC →
      S_sid.bind MidServerRec.pakeBundle =
        ((buildMidState C g roFn (Function.update fRest sid p₂)).servers sid).bind
          MidServerRec.pakeBundle) :
    buildMidState C g' roFn (Function.update fRest sid p₁) =
      { buildMidState C g roFn (Function.update fRest sid p₂) with
        servers := Function.update
          (buildMidState C g roFn (Function.update fRest sid p₂)).servers sid S_sid
        clients := Function.update
          (buildMidState C g roFn (Function.update fRest sid p₂)).clients sid C_sid } := by
  have hsvr (sid') : (buildMidState C g' roFn (Function.update fRest sid p₁)).servers sid' =
      Function.update (buildMidState C g roFn (Function.update fRest sid p₂)).servers sid S_sid
        sid' := by
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp [hsvr_sid]
    · simp only [buildMidState, Function.update_of_ne hsid, hf, hroC, hfx, hfs, hss_ne sid' hsid,
        hsc_ne sid' hsid, hfm_ne sid' hsid]
  have hcl (sid') : (buildMidState C g' roFn (Function.update fRest sid p₁)).clients sid' =
      Function.update (buildMidState C g roFn (Function.update fRest sid p₂)).clients sid C_sid
        sid' := by
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp [hcl_sid]
    · simp only [buildMidState, Function.update_of_ne hsid, hroC, hfx, hfs, hss_ne sid' hsid,
        hsc_ne sid' hsid, hfm_ne sid' hsid]
  have hbad := buildMidState_bad_eq_of_eq C g g' hinv hinv' roFn
    (Function.update fRest sid p₁) (Function.update fRest sid p₂) hsb hroC hfx hhk hbg hbS hbC
    (fun s tagS hm => by
      rw [hcl s]
      rcases eq_or_ne s sid with rfl | hs
      · simpa only [Function.update_self] using htS_sid tagS hm
      · simp only [Function.update_of_ne hs])
    (fun s tagC hm => by
      rw [hsvr s]
      rcases eq_or_ne s sid with rfl | hs
      · simpa only [Function.update_self] using htC_sid tagC hm
      · simp only [Function.update_of_ne hs])
  exact MidState.ext (by simp only [buildMidState, hf, hroC, hfx]) hroC
    (by simp only [buildMidState, hfx]) hhk (funext hsvr) (funext hcl) hpo hbad

private theorem g2Relate_comm_newKey_indep
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (p : Fin 2) (keepSnd : Bool)
    (st : PAKEStatus) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g)
    (mkG : PAKEKeyBundle → GhostState)
    (hpend : ∀ b, (mkG b).pendingRO = g.pendingRO)
    (hact : ∀ b, (mkG b).activeSids =
      if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
    (hgs : ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g =
      (match (generalizing := false) st, chosen? with
        | .compromised, some c => PMF.pure c
        | _, _ => (sampleKeyBundle keyLen kcLen κ).eval).map fun b =>
          (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩),
            mkG b))
    (mix : PAKEKeyBundle → PAKEKeyBundle → PAKEKeyBundle)
    (hmix : ∀ (H : PAKEKeyBundle → PMF (PAKEtoAPAKELocalExecSpec
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) × MidState)),
      ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex => H (mix b ex)) =
        (sampleKeyBundle keyLen kcLen κ).eval.bind H)
    (G : (PAKEtoAPAKEHashQuery → Option (List Bool)) →
      PAKEKeyBundle → PAKEKeyBundle → (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → MidState)
    (h_indep : ∀ roFn exK exD fRest,
      buildMidState C g roFn
        (Function.update fRest sid (if keepSnd then (exD, exK) else (exK, exD))) =
      buildMidState C g roFn
        (Function.update fRest sid
          (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle))))
    (hmid_step : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support, ∀ exK fRest,
      midStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))
        (buildMidState C g roFn
          (Function.update fRest sid
            (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle)))) =
        match (match st with | .compromised => chosen? | _ => none) with
        | some c => PMF.pure
            (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩),
              G roFn c exK fRest)
        | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun mb =>
            (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩),
              G roFn mb exK fRest))
    (hstep : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ b, GhostInv C (mkG b) → ∀ exK exDrop fRest,
        buildMidState C (mkG b) roFn
          (Function.update fRest sid (if keepSnd then (exDrop, exK) else (exK, exDrop))) =
          G roFn (match (generalizing := false) st with | .compromised => b | _ => mix b exDrop)
            exK fRest) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  let a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) :=
    .inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩)
  have hinv_b := ghostInv_of_ghostStep_newKey_map saltLen outLen keyLen kcLen κ C sid p chosen? g
    hinv _ a mkG hgs
  rw [hgs]
  refine g2Relate_comm_newKey_setup outLen keyLen kcLen κ C g _ a mkG
    (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
    (midStep false saltLen outLen keyLen kcLen κ C _) hpend hact fun roFn hro => ?_
  rw [sampleSessionExtras_pull_active keyLen kcLen κ g.activeSids sid keepSnd,
    bind_sampleSessionExtras_indep keyLen kcLen κ g.activeSids sid keepSnd
      (fun extras =>
        midStep false saltLen outLen keyLen kcLen κ C _ (buildMidState C g roFn extras))
      (fun exK fRest => midStep false saltLen outLen keyLen kcLen κ C _
        (buildMidState C g roFn (Function.update fRest sid
          (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle)))))
      (fun _ exK exD fRest => congrArg _ (h_indep roFn exK exD fRest))
      (fun hn exK fRest => congrArg _ (buildMidState_update_unused_sid C g hinv sid hn roFn fRest
        (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle))).symm)]
  simp only [pmf_norm]
  simp_rw [hmid_step roFn hro]
  set μ := (sampleKeyBundle keyLen kcLen κ).eval
  set ν := sampleSessionExtras keyLen kcLen κ
    (if sid ∈ g.activeSids then g.activeSids.filter (· != sid) else g.activeSids)
  have hupd_eq (b) (hb : GhostInv C (mkG b)) (exK exDrop) := PMF.map_congr_on_support ν _ _
    fun fRest _ => congrArg (a, ·) (hstep roFn hro b hb exK exDrop fRest)
  have hsample (hlhs : ∀ exK,
      (μ.bind fun b => μ.bind fun exDrop => ν.map fun fRest => (a, buildMidState C (mkG b) roFn
        (Function.update fRest sid (if keepSnd then (exDrop, exK) else (exK, exDrop))))) =
      μ.bind fun mb => ν.map fun fRest => (a, G roFn mb exK fRest)) :
      (μ.bind fun b => μ.bind fun exK => μ.bind fun exDrop => ν.map fun fRest => (a,
        buildMidState C (mkG b) roFn
          (Function.update fRest sid (if keepSnd then (exDrop, exK) else (exK, exDrop))))) =
      μ.bind fun exK => ν.bind fun fRest => μ.map fun mb => (a, G roFn mb exK fRest) := by
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun exK _ => (hlhs exK).trans ?_
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl
  cases st with
  | compromised =>
    cases chosen? with
    | some c =>
      simp only [PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun exK _ => ?_
      simp_rw [hupd_eq c (hinv_b c (by simp)) exK, PMF.bind_const, ← PMF.bind_pure_comp]
      rfl
    | none =>
      exact hsample fun exK => PMF.bind_congr_on_support _ _ _ fun b hb => by
        simp_rw [hupd_eq b (hinv_b b hb) exK, PMF.bind_const]
  | interrupted | fresh =>
    exact hsample fun exK => by
      conv_rhs => rw [← hmix]
      exact PMF.bind_congr_on_support _ _ _ fun b hb =>
        PMF.bind_congr_on_support _ _ _ fun exDrop _ => hupd_eq b (hinv_b b hb) exK exDrop

private theorem g2Relate_comm_newKey_freshMatch
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (p : Fin 2) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) (hact : sid ∈ g.activeSids) (useSnd : Bool)
    (resp : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))))
    (mkG : PAKEKeyBundle → GhostState)
    (hpend : ∀ b, (mkG b).pendingRO = g.pendingRO)
    (hactG : ∀ b, (mkG b).activeSids = g.activeSids)
    (hgs : ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g =
      (sampleKeyBundle keyLen kcLen κ).eval.map fun b => (resp, mkG b))
    (mix : PAKEKeyBundle → PAKEKeyBundle → PAKEKeyBundle)
    (hmix : ∀ (H : PAKEKeyBundle → PMF (PAKEtoAPAKELocalExecSpec
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) × MidState)),
      ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex => H (mix b ex)) =
        (sampleKeyBundle keyLen kcLen κ).eval.bind H)
    (G : (PAKEtoAPAKEHashQuery → Option (List Bool)) →
      PAKEKeyBundle → (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → MidState)
    (hmidR : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support, ∀ ex0 ex1 fRest,
      midStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))
        (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))) =
        PMF.pure (resp, G roFn (if useSnd then ex1 else ex0) fRest))
    (hstepL : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ b, GhostInv C (mkG b) → ∀ ex0 ex1 fRest,
        buildMidState C (mkG b) roFn (Function.update fRest sid (ex0, ex1)) =
          G roFn (mix b ex0) fRest) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  have hinv_b := ghostInv_of_ghostStep_newKey_map saltLen outLen keyLen kcLen κ C sid p chosen? g
    hinv _ resp mkG hgs
  rw [hgs]
  refine g2Relate_comm_newKey_setup outLen keyLen kcLen κ C g _ resp mkG g.activeSids
    (midStep false saltLen outLen keyLen kcLen κ C _) hpend hactG fun roFn hro => ?_
  have hpullL := sampleSessionExtras_pull_active keyLen kcLen κ g.activeSids sid false
  have hpullR := sampleSessionExtras_pull_active keyLen kcLen κ g.activeSids sid useSnd
  simp only [hact, ↓reduceIte, Bool.false_eq_true] at hpullL hpullR
  conv_lhs => rw [hpullL]
  conv_rhs => rw [hpullR]
  have hmid' (exK exDrop fRest) :
      midStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))
        (buildMidState C g roFn (Function.update fRest sid
          (if useSnd then (exDrop, exK) else (exK, exDrop)))) =
        PMF.pure (resp, G roFn exK fRest) := by
    cases useSnd <;> simpa using hmidR roFn hro _ _ fRest
  simp only [pmf_norm, hmid', PMF.bind_const, ← PMF.bind_pure_comp]
  conv_rhs => rw [← hmix]
  refine PMF.bind_congr_on_support _ _ _ fun b hb =>
    PMF.bind_congr_on_support _ _ _ fun ex0 _ =>
      (PMF.bind_congr_on_support _ _ _ fun exDrop _ =>
        PMF.map_congr_on_support _ _ _ fun fRest _ =>
          congrArg (resp, ·) (hstepL roFn hro b (hinv_b b hb) ex0 exDrop fRest)).trans
        (PMF.bind_const _ _)

/-! ### 2. `newKey` commutation (server `p = 0`) -/

private theorem buildMidState_setServerBundle (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool)
    (hinv' : GhostInv C (g.setSvrBundle sid sv b sids' eth'))
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex0' : PAKEKeyBundle)
    (hfm_cl : (g.setSvrBundle sid sv b sids' eth').isFreshMatch C sid = true →
      ∃ cl b₁ rec1, g.e.simClients sid = some cl ∧ cl.pakeBundle = some b₁ ∧
        cl.pakeStatus = .fresh ∧ g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1 ∧
        (rec1.outcome = none ∨ rec1.outcome = some .abort)) :
    let g' := g.setSvrBundle sid sv b sids' eth'
    let e₂ := if g'.isFreshMatch C sid then { ex0 with kcS := b.kcS } else ex1
    let mb : PAKEKeyBundle :=
      if g'.isFreshMatch C sid then
        { key := ex0.key, kcS := b.kcS,
          kcC := ((g.e.simClients sid).bind SimClientRec.pakeBundle).elim ex0.kcC
            PAKEKeyBundle.kcC }
      else match sv.pakeStatus with
        | .compromised => b | _ => { ex0 with kcS := b.kcS }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      (buildMidState C g roFn (Function.update fRest sid (ex0', e₂))).setSvrBundle sid mb := by
  intro g' e₂ mb
  have hfm_old := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  obtain ⟨_, _, ⟨rec0, hfs0, _, _, _, _, _, hbo0⟩, _⟩ := hinv.simSvr sid sv hss
  set s₀ := buildMidState C g roFn (update fRest sid (ex0', e₂))
  obtain ⟨msv, hmsv⟩ : ∃ msv, s₀.servers sid = some msv := by simp [s₀, buildMidState, hss]
  have hmsv' : _ = msv := Option.some.inj
    (by simpa only [s₀, buildMidState, hss, Option.map_some] using hmsv)
  have hres := buildMidState_eq_at_sid C g g' hinv hinv' roFn fRest sid (ex0, ex1) (ex0', e₂)
    (some { msv with pakeBundle := some mb }) (s₀.clients sid)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => update_of_ne h _ _) (fun _ _ => rfl)
    (fun _ h => by
      unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
      simp only [g', update_of_ne h])
    (by
      rw [← hmsv']
      cases hfm' : g'.isFreshMatch C sid with
      | false =>
        simp only [buildMidState, g', mb, hfm', update_self, Option.map_some, Bool.false_eq_true,
          ↓reduceIte]
        cases sv.pakeStatus <;> simp
      | true =>
        obtain ⟨cl, b₁, rec1, hsc, hcb, _, hfs1, ho1⟩ := hfm_cl hfm'
        obtain ⟨⟨sv', hss', hsv_fr, _⟩, _⟩ := isFreshMatch_status hfm'
        cases Option.some.inj (by simpa [g'] using hss')
        dsimp only at hsv_fr
        rcases ho1 with ho1 | ho1 <;>
          simp only [buildMidState, g', mb, hfm', update_self, Option.map_some, ↓reduceIte,
            hsv_fr, hsc, Option.bind_some, hcb, Option.elim_some, hfs0, hfs1, hbo0 hbn, ho1])
    (by
      cases hfm' : g'.isFreshMatch C sid with
      | false =>
        simp only [s₀, buildMidState, g', e₂, hfm', hfm_old, Bool.false_eq_true, ↓reduceIte,
          update_self]
      | true =>
        obtain ⟨cl, b₁, rec1, hsc, hcb, hcl_fr, hfs1, ho1⟩ := hfm_cl hfm'
        rcases ho1 with ho1 | ho1 <;>
          simp only [s₀, buildMidState, g', e₂, hfm', hfm_old, Bool.false_eq_true, ↓reduceIte,
            update_self, hfs1, hsc, hcb, hcl_fr, Option.map_some, Option.bind_some,
            Option.elim_some, hfs0, hbo0 hbn, ho1])
    (fun _ _ => rfl)
    (fun tagC hm => by
      obtain ⟨_, ⟨sv', hsv', hsome, _⟩, _⟩ := hinv.blindTagCInv sid tagC hm
      cases Option.some.inj (hss.symm.trans hsv')
      simp [hbn] at hsome)
  simpa only [MidState.setSvrBundle, s₀, hmsv, update_eq_self] using hres

private theorem g2Relate_comm_newKeyServer_indep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (hnot_fm : ∀ b,
      (g.setSvrBundle sid sv b
        (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
        (g.eagerTagHit || ((sv.pakeStatus != .compromised) &&
          g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)))).isFreshMatch C sid = false)
    (hno_match : sv.pakeStatus = .fresh → (1 : Fin 2) ∉ C →
      ¬ ∃ cl b₁ pw1, g.e.simClients sid = some cl ∧ cl.pakeBundle = some b₁ ∧
        cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
        g.clientPw sid = some pw1 ∧ g.regPw sv.uid = some pw1) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?)))))) := by
  have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
  refine g2Relate_comm_newKey_indep saltLen outLen keyLen kcLen κ C sid 0 true sv.pakeStatus
    chosen? g hinv (fun b => g.setSvrBundle sid sv b
      (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
      (g.eagerTagHit || ((sv.pakeStatus != .compromised) &&
        g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS))))
    (fun _ => rfl) (fun _ => rfl)
    (by cases hst : sv.pakeStatus <;> cases chosen? <;>
      simp [ghostStep, GhostState.setSvrBundle, h0, hss, hbn, hst])
    (fun b ex0 => { ex0 with kcS := b.kcS }) (bind_sampleKeyBundle_kcS_eq keyLen kcLen κ)
    (fun roFn mb ex1 fRest =>
      (buildMidState C g roFn (Function.update fRest sid (emptyKeyBundle, ex1))).setSvrBundle
        sid mb)
    (fun roFn ex1 ex0 fRest => buildMidState_indep_ex0_of_svrNone C g sid sv hss hbn roFn fRest
      ex0 emptyKeyBundle ex1)
    (fun roFn _ ex1 fRest => by
      simp only [↓reduceIte]
      set s := buildMidState C g roFn (update fRest sid (emptyKeyBundle, ex1))
      have hmsv : s.servers sid = some ⟨sv.uid, sv.salt,
          ((s.files sv.uid).map fun x => x.2.rw).getD [], sv.pakeStatus, none,
          (g.e.fSessions ⟨0, sid⟩).bind APAKESessionRecord.outcome⟩ := by
        simp [s, buildMidState, hss, hbn]
      simp only [midStep, midStepSub, ↓reduceIte, hmsv, Option.isSome_none, Bool.false_eq_true,
        MidState.setSvrBundle]
      cases hst : sv.pakeStatus with
      | compromised => cases chosen? <;> rfl
      | interrupted => rfl
      | fresh =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          cases hmcl : s.clients sid with | none => rfl | some mcl =>
          dsimp only
          rw [ite_decide_eq_none fun ⟨hfr, hu, hs, hreg⟩ => by
            cases hfs1 : g.e.fSessions (.mk 1 sid) <;> cases hsc : g.e.simClients sid <;>
              simp only [s, buildMidState, hfs1, hsc, Option.map_none, Option.map_some,
                Option.some.injEq, reduceCtorEq] at hmcl
            · exact hmcl ▸ rfl
            · rename_i rec1 cl
              obtain ⟨_, ⟨_, pw1, hfs', huid1, hpw1, _⟩, _⟩ := hinv.simCl sid cl hsc
              cases Option.some.inj (hfs1.symm.trans hfs')
              subst hmcl
              cases hcb : cl.pakeBundle with | none => simp | some b₁ =>
              rw [buildMidState_regPw] at hreg
              exact absurd ⟨cl, b₁, pw1, hsc, hcb, hfr, huid1 ▸ hu, Option.some.inj hs,
                by simp [GhostState.clientPw, hfs1, hpw1], by simpa [hpw1] using hreg⟩
                (hno_match hst h1)])
    fun roFn _ b hinvB ex1 ex0 fRest => by
      simpa only [hnot_fm b, Bool.false_eq_true, ↓reduceIte] using
        buildMidState_setServerBundle C g hinv sid sv hss hbn b _ _ hinvB roFn fRest ex0 ex1
          emptyKeyBundle fun h => (Bool.false_ne_true ((hnot_fm b).symm.trans h)).elim

private theorem g2Relate_comm_newKeyServer_freshMatch (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none) (hst : sv.pakeStatus = .fresh)
    (h1 : (1 : Fin 2) ∉ C) (cl : SimClientRec) (b₁ : PAKEKeyBundle)
    (hsc : g.e.simClients sid = some cl) (hcb : cl.pakeBundle = some b₁)
    (hcl_fr : cl.pakeStatus = .fresh) (hcl_u : cl.uid = sv.uid) (hcl_s : cl.salt = sv.salt)
    (pw1 : List Bool) (hpw1 : g.clientPw sid = some pw1) (hreg1 : g.regPw sv.uid = some pw1) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?)))))) := by
  have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
  obtain ⟨_, ⟨rec1, pw1', hfs1, huid1, hpw1', _⟩, hact_fn⟩ := hinv.simCl sid cl hsc
  cases Option.some.inj (by simpa [GhostState.clientPw, hfs1, hpw1'] using hpw1)
  have hfm_old := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  let mkG (b : PAKEKeyBundle) := g.setSvrBundle sid sv b g.activeSids
    (g.eagerTagHit || ((PAKEStatus.fresh != .compromised) &&
      g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)))
  refine g2Relate_comm_newKey_freshMatch saltLen outLen keyLen kcLen κ C sid 0 chosen? g hinv
    (hact_fn (by simp [hcb])) true
    (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := .fresh, completed := true }))⟩))
    mkG (fun _ => rfl) (fun _ => rfl)
    (by simp [ghostStep, mkG, GhostState.setSvrBundle, h0, hss, hbn, hact_fn (by simp [hcb]), hst])
    (fun b ex0 => { ex0 with kcS := b.kcS }) (bind_sampleKeyBundle_kcS_eq keyLen kcLen κ)
    (fun roFn ex1 fRest =>
      (buildMidState C g roFn (Function.update fRest sid (emptyKeyBundle, ex1))).setSvrBundle
        sid { key := ex1.key, kcS := ex1.kcS, kcC := b₁.kcC })
    (fun roFn _ ex0 ex1 fRest => by
      rw [buildMidState_indep_ex0_of_svrNone C g sid sv hss hbn roFn fRest ex0 emptyKeyBundle ex1]
      simp only [midStep, midStepSub, ↓reduceIte, buildMidState_regPw]
      simp only [buildMidState, hss, hbn, Option.map_none, Option.map_some, Option.isSome_none,
        Bool.false_eq_true, hst, h1, ite_false, hfs1, hsc, huid1, hpw1', hcb, hcl_fr, hfm_old,
        hcl_u, hcl_s, Option.bind_some, Option.getD_some, Function.update_self, hreg1,
        and_self, decide_true, ite_true, MidState.setSvrBundle])
    fun roFn _ b hinvB ex0 ex1 fRest => by
      have hfm' : (mkG b).isFreshMatch C sid = true := isFreshMatch_eq_true_iff.mpr
        ⟨h0, h1, _, cl, pw1, Function.update_self .., hsc,
          by simp [mkG, GhostState.clientPw, hfs1, hpw1'], hst, by simp, hcl_fr, by simp [hcb],
          hcl_u.symm, hcl_s.symm, hreg1⟩
      simpa only [mkG, hfm', ↓reduceIte, hsc, Option.bind_some, hcb, Option.elim_some] using
        buildMidState_setServerBundle C g hinv sid sv hss hbn b g.activeSids _ hinvB roFn fRest
          ex0 ex1 emptyKeyBundle fun _ => ⟨cl, b₁, rec1, hsc, hcb, hcl_fr, hfs1,
            outcome_none_or_abort_of_no_key hfm_old
              (fun k => hinv.freshClKey sid cl rec1 k hsc hcl_fr hfs1)⟩

private theorem g2Relate_comm_newKeyServer (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?)))))) := by
  cases hss : g.e.simServers sid with
  | none =>
    dsimp only [ghostStep]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [↓reduceIte, h0, hss] <;>
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => by
        simp [midStep, midStepSub, buildMidState, hss]
  | some sv =>
    have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
    cases hbn : sv.pakeBundle with
    | some _ =>
      simp only [ghostStep, ↓reduceIte, h0, hss, hbn, Option.isSome_some]
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => by
        simp [midStep, midStepSub, buildMidState, hss, hbn]
    | none =>
      by_cases hfm_cond : sv.pakeStatus = .fresh ∧ (1 : Fin 2) ∉ C ∧
          ∃ cl b₁ pw1, g.e.simClients sid = some cl ∧ cl.pakeBundle = some b₁ ∧
            cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
            g.clientPw sid = some pw1 ∧ g.regPw sv.uid = some pw1
      · obtain ⟨hst, h1, cl, b₁, pw1, hsc, hcb, hcl_fr, hu, hs, hpw1, hreg1⟩ := hfm_cond
        exact g2Relate_comm_newKeyServer_freshMatch saltLen outLen keyLen kcLen κ C sid chosen? g
          hinv sv hss hbn hst h1 cl b₁ hsc hcb hcl_fr hu hs pw1 hpw1 hreg1
      · refine g2Relate_comm_newKeyServer_indep saltLen outLen keyLen kcLen κ C sid chosen? g hinv
          sv hss hbn (fun b => Bool.eq_false_iff.mpr fun h => ?_)
          fun hst h1 h => hfm_cond ⟨hst, h1, h⟩
        rcases isFreshMatch_eq_true_iff.mp h with
          ⟨_, h1, sv', cl, pw1, hss', hsc, hcpw, hsv_fr, _, hcl_fr, hcb_s, hu, hs, hreg⟩
        cases Option.some.inj (by simpa using hss')
        rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
        exact hfm_cond ⟨hsv_fr, h1, cl, b₁, pw1, hsc, hcb, hcl_fr, hu.symm, hs.symm, hcpw, hreg⟩

/-! ### 3. `newKey` commutation (client `p ≠ 0`) -/

private theorem buildMidState_setClientBundle (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool)
    (hinv' : GhostInv C (g.setClBundle sid cl b sids' eth'))
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex1' : PAKEKeyBundle)
    (hfm_sv : (g.setClBundle sid cl b sids' eth').isFreshMatch C sid = true →
      ∃ sv b₀ rec0, g.e.simServers sid = some sv ∧ sv.pakeBundle = some b₀ ∧
        sv.pakeStatus = .fresh ∧ g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0 ∧
        (rec0.outcome = none ∨ rec0.outcome = some .abort)) :
    let g' := g.setClBundle sid cl b sids' eth'
    let e₁ := if g'.isFreshMatch C sid then { ex0 with kcC := b.kcC } else ex0
    let mb : PAKEKeyBundle :=
      if g'.isFreshMatch C sid then
        { key := ex0.key,
          kcS := ((g.e.simServers sid).bind SimServerRec.pakeBundle).elim ex0.kcS
            PAKEKeyBundle.kcS,
          kcC := b.kcC }
      else match cl.pakeStatus with
        | .compromised => b | _ => { ex1 with kcC := b.kcC }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      (buildMidState C g roFn (Function.update fRest sid (e₁, ex1'))).setClBundle sid mb := by
  intro g' e₁ mb
  have hfm_old := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  obtain ⟨_, ⟨rec1, _, hfs1, _, _, _, _, _, _, hbo1⟩, _⟩ := hinv.simCl sid cl hsc
  set s₀ := buildMidState C g roFn (update fRest sid (e₁, ex1'))
  obtain ⟨mcl, hmcl⟩ : ∃ mcl, s₀.clients sid = some mcl := by simp [s₀, buildMidState, hfs1, hsc]
  have hmcl' : _ = mcl := Option.some.inj
    (by simpa only [s₀, buildMidState, hfs1, hsc, Option.map_some] using hmcl)
  have hres := buildMidState_eq_at_sid C g g' hinv hinv' roFn fRest sid (ex0, ex1) (e₁, ex1')
    (s₀.servers sid) (some { mcl with pakeBundle := some mb })
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ h => update_of_ne h _ _)
    (fun _ h => by
      unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
      simp only [g', update_of_ne h])
    (by
      cases hfm' : g'.isFreshMatch C sid with
      | false =>
        simp only [s₀, buildMidState, g', e₁, hfm', hfm_old, Bool.false_eq_true, ↓reduceIte,
          update_self]
      | true =>
        obtain ⟨sv, b₀, rec0, hss, hsb, hsv_fr, hfs0, ho0⟩ := hfm_sv hfm'
        rcases ho0 with ho0 | ho0 <;>
          simp only [s₀, buildMidState, g', e₁, hfm', hfm_old, Bool.false_eq_true, ↓reduceIte,
            update_self, hss, hsb, hsv_fr, Option.map_some, Option.bind_some, Option.elim_some,
            hfs0, hfs1, hbo1 hbn, ho0])
    (by
      rw [← hmcl']
      cases hfm' : g'.isFreshMatch C sid with
      | false =>
        simp only [buildMidState, g', mb, hfm', update_self, hfs1, Option.map_some,
          Bool.false_eq_true, ↓reduceIte]
        cases cl.pakeStatus <;> simp
      | true =>
        obtain ⟨sv, b₀, rec0, hss, hsb, _, hfs0, ho0⟩ := hfm_sv hfm'
        obtain ⟨_, cl', hsc', hcl_fr, _⟩ := isFreshMatch_status hfm'
        cases Option.some.inj (by simpa [g'] using hsc')
        dsimp only at hcl_fr
        rcases ho0 with ho0 | ho0 <;>
          simp only [buildMidState, g', mb, hfm', update_self, hfs1, Option.map_some, ↓reduceIte,
            hcl_fr, hss, Option.bind_some, hsb, Option.elim_some, hfs0, hbo1 hbn, ho0])
    (fun tagS hm => by
      obtain ⟨_, ⟨cl', hcl', hsome, _⟩, _⟩ := hinv.blindTagSInv sid tagS hm
      cases Option.some.inj (hsc.symm.trans hcl')
      simp [hbn] at hsome)
    (fun _ _ => rfl)
  simpa only [MidState.setClBundle, s₀, hmcl, update_eq_self] using hres

private theorem g2Relate_comm_newKeyClient_indep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g)
    (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (hnot_fm : ∀ b,
      (g.setClBundle sid cl b
        (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
        (g.eagerTagHit || ((cl.pakeStatus != .compromised) &&
          g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)))).isFreshMatch C sid = false)
    (hno_match : cl.pakeStatus = .fresh → (0 : Fin 2) ∉ C →
      ¬ ∃ sv b₀, g.e.simServers sid = some sv ∧ sv.pakeBundle = some b₀ ∧
        sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
        ∃ pw1, g.clientPw sid = some pw1 ∧ g.regPw sv.uid = some pw1) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
  refine g2Relate_comm_newKey_indep saltLen outLen keyLen kcLen κ C sid p false cl.pakeStatus
    chosen? g hinv (fun b => g.setClBundle sid cl b
      (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
      (g.eagerTagHit || ((cl.pakeStatus != .compromised) &&
        g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC))))
    (fun _ => rfl) (fun _ => rfl)
    (by cases hst : cl.pakeStatus <;> cases chosen? <;>
      simp [ghostStep, GhostState.setClBundle, hp, hsc, hbn, hst])
    (fun b ex1 => { ex1 with kcC := b.kcC }) (bind_sampleKeyBundle_kcC_eq keyLen kcLen κ)
    (fun roFn mb ex0 fRest =>
      (buildMidState C g roFn (Function.update fRest sid (ex0, emptyKeyBundle))).setClBundle
        sid mb)
    (fun roFn ex0 ex1 fRest => buildMidState_indep_ex1_of_clNone C g sid cl hsc hbn roFn fRest
      ex0 ex1 emptyKeyBundle)
    (fun roFn hro ex0 fRest => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
        { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
      set s := buildMidState C g roFn (update fRest sid (ex0, emptyKeyBundle))
      have hmcl : s.clients sid = some ⟨cl.uid, pw1, some cl.salt, some rw₁, cl.pakeStatus, none,
          rec1.outcome⟩ := by simp [s, buildMidState, hfs1, hsc, huid1, hpw1, hrw1, hbn]
      simp only [midStep, midStepSub, hp, ↓reduceIte, hmcl, Option.isSome_none, Bool.false_eq_true,
        MidState.setClBundle]
      cases hst : cl.pakeStatus with
      | compromised => cases chosen? <;> rfl
      | interrupted => rfl
      | fresh =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          cases hmsv : s.servers sid with | none => rfl | some msv =>
          dsimp only
          rw [ite_decide_eq_none fun ⟨hfr, hu, hs, hreg⟩ => by
            cases hss : g.e.simServers sid with
            | none => simp [s, buildMidState, hss] at hmsv
            | some sv =>
              simp only [s, buildMidState, hss, Option.map_some, Option.some.injEq] at hmsv
              subst hmsv
              cases hsb : sv.pakeBundle with | none => simp | some b₀ =>
              rw [buildMidState_regPw] at hreg
              exact absurd ⟨sv, b₀, hss, hsb, hfr, hu, hs, pw1,
                by simp [GhostState.clientPw, hfs1, hpw1], hreg⟩ (hno_match hst h0)])
    fun roFn _ b hinvB ex0 ex1 fRest => by
      simpa only [hnot_fm b, Bool.false_eq_true, ↓reduceIte] using
        buildMidState_setClientBundle C g hinv sid cl hsc hbn b _ _ hinvB roFn fRest ex0 ex1
          emptyKeyBundle fun h => (Bool.false_ne_true ((hnot_fm b).symm.trans h)).elim

private theorem g2Relate_comm_newKeyClient_freshMatch (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g)
    (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none) (hst : cl.pakeStatus = .fresh)
    (h0 : (0 : Fin 2) ∉ C) (sv : SimServerRec) (b₀ : PAKEKeyBundle)
    (hss : g.e.simServers sid = some sv) (hsb : sv.pakeBundle = some b₀)
    (hsv_fr : sv.pakeStatus = .fresh) (hsv_u : sv.uid = cl.uid) (hsv_s : sv.salt = cl.salt)
    (pw1 : List Bool) (hpw1 : g.clientPw sid = some pw1) (hreg1 : g.regPw sv.uid = some pw1) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  obtain ⟨_, _, ⟨rec0, hfs0, _⟩, hact_fn⟩ := hinv.simSvr sid sv hss
  obtain ⟨h1, ⟨rec1, pw1', hfs1, huid1, hpw1', hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
  cases Option.some.inj (by simpa [GhostState.clientPw, hfs1, hpw1'] using hpw1)
  have hfm_old := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  let mkG (b : PAKEKeyBundle) := g.setClBundle sid cl b g.activeSids
    (g.eagerTagHit || ((PAKEStatus.fresh != .compromised) &&
      g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)))
  refine g2Relate_comm_newKey_freshMatch saltLen outLen keyLen kcLen κ C sid p chosen? g hinv
    (hact_fn (by simp [hsb])) false
    (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := .fresh, completed := true }))⟩))
    mkG (fun _ => rfl) (fun _ => rfl)
    (by simp [ghostStep, mkG, GhostState.setClBundle, hp, hsc, hbn, hact_fn (by simp [hsb]), hst])
    (fun b ex0 => { ex0 with kcC := b.kcC }) (bind_sampleKeyBundle_kcC_eq keyLen kcLen κ)
    (fun roFn ex0 fRest =>
      (buildMidState C g roFn (Function.update fRest sid (ex0, emptyKeyBundle))).setClBundle
        sid { key := ex0.key, kcS := b₀.kcS, kcC := ex0.kcC })
    (fun roFn hro ex0 ex1 fRest => by
      obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
        { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
      rw [buildMidState_indep_ex1_of_clNone C g sid cl hsc hbn roFn fRest ex0 ex1 emptyKeyBundle]
      simp only [midStep, midStepSub, hp, ↓reduceIte, buildMidState_regPw]
      simp only [buildMidState, hfs1, hsc, huid1, hpw1', hrw1, hbn, Option.getD_some,
        Option.map_none, Option.map_some, Option.isSome_none, Bool.false_eq_true, hst, h0,
        ite_false, hss, hsb, hsv_fr, hfm_old, hsv_u, hsv_s, Option.bind_some,
        Function.update_self, hsv_u ▸ hreg1, and_self, decide_true, ite_true, MidState.setClBundle])
    fun roFn _ b hinvB ex0 ex1 fRest => by
      have hfm' : (mkG b).isFreshMatch C sid = true := isFreshMatch_eq_true_iff.mpr
        ⟨h0, h1, sv, _, pw1, hss, Function.update_self ..,
          by simp [mkG, GhostState.clientPw, hfs1, hpw1'], hsv_fr, by simp [hsb], hst, by simp,
          hsv_u, hsv_s, hreg1⟩
      simpa only [mkG, hfm', ↓reduceIte, hss, Option.bind_some, hsb, Option.elim_some] using
        buildMidState_setClientBundle C g hinv sid cl hsc hbn b g.activeSids _ hinvB roFn fRest
          ex0 ex1 emptyKeyBundle fun _ => ⟨sv, b₀, rec0, hss, hsb, hsv_fr, hfs0,
            outcome_none_or_abort_of_no_key hfm_old
              (fun k => hinv.freshSvrKey sid sv rec0 k hss hsv_fr hfs0)⟩

private theorem g2Relate_comm_newKeyClient (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  cases hsc : g.e.simClients sid with
  | none =>
    simp only [ghostStep, hp, ↓reduceIte, hsc]
    refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => ?_
    dsimp only [midStep, midStepSub, buildMidState]
    cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp [hp, hsc]
  | some cl =>
    obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
    cases hbn : cl.pakeBundle with
    | some _ =>
      simp only [ghostStep, hp, ↓reduceIte, hsc, hbn, Option.isSome_some]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun roFn hro _ _ => ?_
      obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
        { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
      simp [midStep, midStepSub, buildMidState, hp, hfs1, hsc, huid1, hpw1, hrw1, hbn]
    | none =>
      by_cases hfm_cond : cl.pakeStatus = .fresh ∧ (0 : Fin 2) ∉ C ∧
          ∃ sv b₀, g.e.simServers sid = some sv ∧ sv.pakeBundle = some b₀ ∧
            sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
            g.regPw sv.uid = some pw1
      · obtain ⟨hst, h0, sv, b₀, hss, hsb, hsv_fr, hu, hs, hreg1⟩ := hfm_cond
        exact g2Relate_comm_newKeyClient_freshMatch saltLen outLen keyLen kcLen κ C sid p hp chosen?
          g hinv cl hsc hbn hst h0 sv b₀ hss hsb hsv_fr hu hs pw1
          (by simp [GhostState.clientPw, hfs1, hpw1]) hreg1
      · refine g2Relate_comm_newKeyClient_indep saltLen outLen keyLen kcLen κ C sid p hp chosen? g
          hinv cl hsc hbn (fun b => Bool.eq_false_iff.mpr fun h => ?_)
          fun hst h0 ⟨sv, b₀, hss, hsb, hsv_fr, hu, hs, pw1', hcpw', hreg⟩ => by
            cases Option.some.inj (by simpa [GhostState.clientPw, hfs1, hpw1] using hcpw')
            exact hfm_cond ⟨hst, h0, sv, b₀, hss, hsb, hsv_fr, hu, hs, hreg⟩
        rcases isFreshMatch_eq_true_iff.mp h with
          ⟨h0, _, sv, cl', pw1', hss, hsc', hcpw, hsv_fr, hsb_s, hcl_fr, _, hu, hs, hreg⟩
        cases Option.some.inj (by simpa using hsc')
        cases Option.some.inj (by simpa [GhostState.clientPw, hfs1, hpw1] using hcpw)
        rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
        exact hfm_cond ⟨hcl_fr, h0, sv, b₀, hss, hsb, hsv_fr, hu, hs, hreg⟩

private theorem g2Relate_comm_newKey (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  by_cases hp : p = 0
  · subst hp
    exact g2Relate_comm_newKeyServer saltLen outLen keyLen kcLen κ C sid chosen? g hinv
  · exact g2Relate_comm_newKeyClient saltLen outLen keyLen kcLen κ C sid p hp chosen? g hinv

/-! ### 4. Full `G₂`-to-`G₁` simulation theorem and corollaries -/

private theorem ghostEvalRO_saltBad_eq (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (v : List Bool) (g' : GhostState)
    (hm : (v, g') ∈ (ghostEvalRO outLen κ C hq g).support) :
    g'.saltBad = g.saltBad := by
  dsimp only [ghostEvalRO] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    rfl

/-- Every `.inr` network or sub-functionality query in `ghostStep` leaves `GhostState.saltBad`
unchanged. -/
theorem ghostStep_inr_saltBad_eq (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (g : GhostState) (a : PAKEtoAPAKELocalExecSpec (.inr q)) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C (.inr q) g).support) :
    g'.saltBad = g.saltBad := by
  rcases q with ⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩
  · supp_cases hm [ghostStep]
    rfl
  · cases nq <;> dsimp only [ghostStep] at hm
    all_goals
      repeat' first | supp_cases hm <;> rfl | split at hm
  · fin_cases j
    · rcases sq with ⟨_, _⟩ | bq
      · supp_cases hm [ghostStep]
        rfl
      · cases bq <;> dsimp only [ghostStep] at hm
        all_goals
          repeat' first | supp_cases hm <;> rfl | split at hm
    · rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [ghostStep] at hm
      · split at hm
        · supp_cases hm with ⟨⟨v, st⟩, hmem, _, rfl⟩
          exact ghostEvalRO_saltBad_eq outLen κ C hq g v st hmem
        · supp_cases hm
          rfl
      · supp_cases hm with ⟨⟨v, st⟩, hmem, _, rfl⟩
        exact ghostEvalRO_saltBad_eq outLen κ C hq g v st hmem

private theorem g2Relate_comm_sub (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2) (sq : _)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub j sq))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub j sq)))) := by
  fin_cases j
  · rcases sq with ⟨_, _⟩ | bq
    · dsimp only [ghostStep]
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => rfl
    · cases bq with
      | listSessions => exact g2Relate_comm_listSessions saltLen outLen keyLen kcLen κ C g hinv
      | readSession sid p =>
        exact g2Relate_comm_readSession saltLen outLen keyLen kcLen κ C sid p g hinv
      | testPwd sid p rwGuess =>
        exact g2Relate_comm_testPwd saltLen outLen keyLen kcLen κ C sid p rwGuess g hinv
      | newKey sid p chosen? =>
        exact g2Relate_comm_newKey saltLen outLen keyLen kcLen κ C sid p chosen? g hinv
  · have hro_wrap (hq : PAKEtoAPAKEHashQuery) {R : Type} (wrap : List Bool → R) :
        ((ghostEvalRO outLen κ C hq g).map fun (v, s') => (wrap v, s')).bind
            (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
          (g2Relate outLen keyLen kcLen κ C g).bind fun s =>
            (midEvalAdvRO false outLen κ C hq s).map fun (v, s') => (wrap v, s') := by
      simpa only [pmf_norm] using congrArg (PMF.map fun (v, s) => (wrap v, s))
        (g2Relate_comm_evalRO outLen keyLen kcLen κ C hq g hinv)
    rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [ghostStep]
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
      · exact (hro_wrap hq (R := PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inl (i, hq))))))
          fun v => .inr (.inr ⟨1, .inl (some v)⟩)).trans
            (PMF.bind_congr_on_support _ _ _ fun s _ => by simp [midStep, midStepSub, hi])
      · exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => by
          simp [midStep, midStepSub, hi]
    · exact (hro_wrap hq (R := PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inr hq)))))
        fun v => .inr (.inr ⟨1, .inr v⟩)).trans
          (PMF.bind_congr_on_support _ _ _ fun s _ => by simp [midStep, midStepSub])

private theorem g2_simulates_g1_until_saltBad (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α) :
    CloseTo
      ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog ghostInit).bind
        fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·))
      (ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C) prog midInit)
      ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
        ghostInit).toOuterMeasure {x | x.2.saltBad = true}) := by
  have hsim := ProbOracleComp.closeTo_runWith_simulation_untilBad
    (ghostStep saltLen outLen keyLen kcLen κ C)
    (midStep false saltLen outLen keyLen kcLen κ C)
    (g2Relate outLen keyLen kcLen κ C)
    (fun g => GhostInv C g ∧ GhostKeyLenInv keyLen κ g) GhostState.saltBad
    (fun q g ⟨hinv, hkl⟩ hgood cont ih => by
      rcases q with ⟨i, x⟩ | q
      · exact g2Relate_step_inl saltLen outLen keyLen kcLen κ C i x g hinv hkl hgood cont ih
      · refine ProbOracleComp.simulation_untilBad_step_exact ?_ (fun a g' hm => ?_) ih
        · rcases q with ⟨_, _⟩ | nq
          · dsimp only [ghostStep]
            exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => rfl
          · cases nq with
            | outer nq =>
              exact g2Relate_comm_outer saltLen outLen keyLen kcLen κ C nq g hinv hkl
            | sub j sq => exact g2Relate_comm_sub saltLen outLen keyLen kcLen κ C j sq g hinv
        · have hgood' : g'.saltBad = false :=
            (ghostStep_inr_saltBad_eq saltLen outLen keyLen kcLen κ C q g a g' hm).trans hgood
          exact ⟨⟨ghostStep_preserves_ghostInv saltLen outLen keyLen kcLen κ C (.inr q) g hinv
              a g' hm hgood',
            ghostStep_preserves_ghostKeyLenInv saltLen outLen keyLen kcLen κ C (.inr q) g hkl
              a g' hm⟩, hgood'⟩)
    prog ghostInit ⟨ghostInv_init C, ghostKeyLenInv_init keyLen κ⟩ rfl
  simpa only [g2Relate_init, PMF.pure_bind] using hsim

/-- Output closeness between `G₁` (`midStep false`) and `idealEagerStep`, bounded solely by
`Pr_{G₂}[saltBad = true]`. -/
theorem closeTo_g1_idealEager (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    CloseTo
      ((ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C)
        (Z κ z) midInit).map Prod.fst)
      ((ProbOracleComp.runWith (idealEagerStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) eagerIdealInit).map Prod.fst)
      ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) ghostInit).toOuterMeasure {x | x.2.saltBad = true}) := by
  have hmap := (g2_simulates_g1_until_saltBad saltLen outLen keyLen kcLen κ C (Z κ z)).symm.map
    Prod.fst
  have hfst : (((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) ghostInit).bind fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·)).map
      Prod.fst) =
      (ProbOracleComp.runWith (idealEagerStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) eagerIdealInit).map Prod.fst := by
    rw [← eval_ghost_eq_idealEager saltLen outLen keyLen kcLen C Z κ z, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    exact (PMF.bind_congr_on_support _ _ _ fun x _ => PMF.map_const _ x.1).trans
      (PMF.bind_pure_comp Prod.fst _)
  rwa [hfst] at hmap

/-- Bad-event transfer from `G₁` to `G₂` postprocessed by `g2Relate`, up to
`Pr_{G₂}[saltBad = true]`. -/
theorem g1_bad_le_g2 (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C)
      (Z κ z) midInit).toOuterMeasure {x | x.2.bad = true} ≤
      ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) ghostInit).bind fun (v, g') =>
          (g2Relate outLen keyLen kcLen κ C g').map (v, ·)).toOuterMeasure {x | x.2.bad = true} +
      (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) ghostInit).toOuterMeasure {x | x.2.saltBad = true} :=
  (g2_simulates_g1_until_saltBad saltLen outLen keyLen kcLen κ C (Z κ z)).symm
    {x | x.2.bad = true}

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
