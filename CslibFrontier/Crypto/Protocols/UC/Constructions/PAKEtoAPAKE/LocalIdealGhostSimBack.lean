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

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared `newKey` PMF-commutation and `buildMidState` congruence helpers -/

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
  refine PMF.bind_congr_on_support _ _ _ fun k₂ _ => ?_
  rw [PMF.bind_comm]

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
    by_cases hact : sid ∈ sids
    · simp only [hact, ↓reduceIte]
      exact sampleSessionExtras_pull keyLen kcLen κ sids sid hact
    · simp only [hact, ↓reduceIte, sampleSessionExtras]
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
  · simp only [hact, ↓reduceIte]
    rw [sampleSessionExtras_pull keyLen kcLen κ sids sid hact]
    simp only [pmf_norm]
    cases keepSnd
    · simp only [Bool.false_eq_true, ↓reduceIte] at h_in
      simp_rw [h_in hact, PMF.bind_const]
    · simp only [↓reduceIte] at h_in
      rw [PMF.bind_comm]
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
    exact ghostStep_newKey_server_inv saltLen outLen keyLen kcLen κ C sid chosen? g hinv resp
      (mkG b) hm
  · exact ghostStep_newKey_client_inv saltLen outLen keyLen kcLen κ C sid p hp chosen? g hinv resp
      (mkG b) hm

private theorem buildMidState_eq_of_svr_cl (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (e₁ e₂ : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (S' : PAKESessionId → Option MidServerRec) (C' : PAKESessionId → Option MidClientRec)
    (hf : g'.e.files = g.e.files) (hroC : g'.e.roCache = g.e.roCache)
    (hfx : g'.fixedRO = g.fixedRO) (hhk : g'.honestKeys = g.honestKeys)
    (hpo : g'.e.pakeOrder = g.e.pakeOrder) (hsb : g'.saltBad = g.saltBad)
    (hbg : g'.blindGuesses = g.blindGuesses) (hbS : g'.blindTagS = g.blindTagS)
    (hbC : g'.blindTagC = g.blindTagC)
    (hsvr : ∀ sid', (buildMidState C g' roFn e₁).servers sid' = S' sid')
    (hcl : ∀ sid', (buildMidState C g' roFn e₁).clients sid' = C' sid')
    (htS : ∀ s tagS, (s, tagS) ∈ g.blindTagS →
      (C' s).bind MidClientRec.pakeBundle =
        ((buildMidState C g roFn e₂).clients s).bind MidClientRec.pakeBundle)
    (htC : ∀ s tagC, (s, tagC) ∈ g.blindTagC →
      (S' s).bind MidServerRec.pakeBundle =
        ((buildMidState C g roFn e₂).servers s).bind MidServerRec.pakeBundle) :
    buildMidState C g' roFn e₁ =
      { buildMidState C g roFn e₂ with servers := S', clients := C' } := by
  have hbad := buildMidState_bad_eq_of_eq C g g' hinv hinv' roFn e₁ e₂ hsb hroC hfx hhk hbg hbS
    hbC (fun s tagS hm => by rw [hcl s]; exact htS s tagS hm)
    (fun s tagC hm => by rw [hsvr s]; exact htC s tagC hm)
  exact MidState.ext (by dsimp only [buildMidState]; rw [hf, hroC, hfx]) hroC
    (by dsimp only [buildMidState]; rw [hfx]) hhk (funext hsvr) (funext hcl) hpo hbad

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
  let q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
    .inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))
  let a : PAKEtoAPAKELocalExecSpec q :=
    .inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩)
  have hinv_b := ghostInv_of_ghostStep_newKey_map saltLen outLen keyLen kcLen κ C sid p chosen? g
    hinv _ a mkG hgs
  rw [hgs]
  refine g2Relate_comm_newKey_setup outLen keyLen kcLen κ C g _ a mkG
    (if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
    (midStep false saltLen outLen keyLen kcLen κ C q) hpend hact fun roFn hro => ?_
  rw [sampleSessionExtras_pull_active keyLen kcLen κ g.activeSids sid keepSnd,
    bind_sampleSessionExtras_indep keyLen kcLen κ g.activeSids sid keepSnd
      (fun extras =>
        midStep false saltLen outLen keyLen kcLen κ C q (buildMidState C g roFn extras))
      (fun exK fRest => midStep false saltLen outLen keyLen kcLen κ C q
        (buildMidState C g roFn (Function.update fRest sid
          (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle)))))
      (fun _ exK exD fRest => congrArg _ (h_indep roFn exK exD fRest))
      (fun hn exK fRest => congrArg _ (buildMidState_update_unused_sid C g hinv sid hn roFn fRest
        (if keepSnd then (emptyKeyBundle, exK) else (exK, emptyKeyBundle))).symm)]
  simp only [pmf_norm, q]
  simp_rw [hmid_step roFn hro]
  set μ := (sampleKeyBundle keyLen kcLen κ).eval
  set ν := sampleSessionExtras keyLen kcLen κ
    (if sid ∈ g.activeSids then g.activeSids.filter (· != sid) else g.activeSids)
  let upd (exK exDrop : PAKEKeyBundle) (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :=
    Function.update fRest sid (if keepSnd then (exDrop, exK) else (exK, exDrop))
  have hsample (hlhs : ∀ exK,
      (μ.bind fun b => μ.bind fun exDrop => ν.map fun fRest =>
        (a, buildMidState C (mkG b) roFn (upd exK exDrop fRest))) =
      μ.bind fun mb => ν.map fun fRest => (a, G roFn mb exK fRest)) :
      (μ.bind fun b => μ.bind fun exK => μ.bind fun exDrop => ν.map fun fRest =>
        (a, buildMidState C (mkG b) roFn (upd exK exDrop fRest))) =
      μ.bind fun exK => ν.bind fun fRest => μ.map fun mb => (a, G roFn mb exK fRest) := by
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun exK _ => ?_
    rw [hlhs exK]
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl
  cases st with
  | compromised =>
    cases chosen? with
    | some c =>
      simp only [PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun exK _ => ?_
      have hdrop : ∀ exDrop, ν.map (fun fRest => (a, buildMidState C (mkG c) roFn
            (upd exK exDrop fRest))) = ν.map (fun fRest => (a, G roFn c exK fRest)) :=
        fun exDrop => PMF.map_congr_on_support _ _ _ fun fRest _ =>
          congrArg (a, ·) (hstep roFn hro c (hinv_b c (by simp)) exK exDrop fRest)
      dsimp only [upd] at hdrop
      simp_rw [hdrop, PMF.bind_const, ← PMF.bind_pure_comp]
      rfl
    | none =>
      exact hsample fun exK => PMF.bind_congr_on_support _ _ _ fun b hb => by
        have hdrop : ∀ exDrop, ν.map (fun fRest => (a, buildMidState C (mkG b) roFn
              (upd exK exDrop fRest))) = ν.map (fun fRest => (a, G roFn b exK fRest)) :=
          fun exDrop => PMF.map_congr_on_support _ _ _ fun fRest _ =>
            congrArg (a, ·) (hstep roFn hro b (hinv_b b hb) exK exDrop fRest)
        simp_rw [hdrop, PMF.bind_const]
  | interrupted | fresh =>
    exact hsample fun exK => by
      conv_rhs => rw [← hmix]
      exact PMF.bind_congr_on_support _ _ _ fun b hb =>
        PMF.bind_congr_on_support _ _ _ fun exDrop _ =>
          PMF.map_congr_on_support _ _ _ fun fRest _ =>
            congrArg (a, ·) (hstep roFn hro b (hinv_b b hb) exK exDrop fRest)

private theorem bind_newKey_freshMatch_comm {A : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) (sid : PAKESessionId) (hact : sid ∈ sids) (useSnd : Bool)
    (a : A) (mix : PAKEKeyBundle → PAKEKeyBundle → PAKEKeyBundle)
    (hmix : ∀ (H : PAKEKeyBundle → PMF (A × MidState)),
      ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex => H (mix b ex)) =
        (sampleKeyBundle keyLen kcLen κ).eval.bind H)
    (F : PAKEKeyBundle → (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → MidState)
    (step : (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → PMF (A × MidState))
    (G : PAKEKeyBundle → (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) → MidState)
    (hmidR : ∀ ex0 ex1 fRest,
      step (Function.update fRest sid (ex0, ex1)) =
        PMF.pure (a, G (if useSnd then ex1 else ex0) fRest))
    (hstepL : ∀ b ∈ (sampleKeyBundle keyLen kcLen κ).eval.support, ∀ ex0 ex1 fRest,
      F b (Function.update fRest sid (ex0, ex1)) = G (mix b ex0) fRest) :
    ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
      (sampleSessionExtras keyLen kcLen κ sids).map fun extras => (a, F b extras)) =
    ((sampleSessionExtras keyLen kcLen κ sids).bind step) := by
  simp_rw [sampleSessionExtras_pull keyLen kcLen κ sids sid hact]
  simp only [pmf_norm]
  simp_rw [hmidR]
  have hrhs : ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
        (sampleSessionExtras keyLen kcLen κ (sids.filter (· != sid))).bind fun fRest =>
          PMF.pure (a, G (if useSnd then ex1 else ex0) fRest)) =
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex =>
        (sampleSessionExtras keyLen kcLen κ (sids.filter (· != sid))).map fun fRest =>
          (a, G ex fRest) := by
    cases useSnd <;>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, ← PMF.bind_pure_comp]
    · rfl
    · rfl
  rw [hrhs]
  conv_rhs => rw [← hmix]
  refine PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ex0 _ => ?_
  have hdrop : ∀ ex1,
      (sampleSessionExtras keyLen kcLen κ (sids.filter (· != sid))).map
          (fun fRest => (a, F b (Function.update fRest sid (ex0, ex1)))) =
        (sampleSessionExtras keyLen kcLen κ (sids.filter (· != sid))).map
          (fun fRest => (a, G (mix b ex0) fRest)) := fun ex1 =>
    PMF.map_congr_on_support _ _ _ fun fRest _ => congrArg (a, ·) (hstepL b hb ex0 ex1 fRest)
  simp_rw [hdrop, PMF.bind_const]

private theorem isFreshMatch_update_svr_ne (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv' : Option SimServerRec) (sids' : List PAKESessionId) (eth' : Bool)
    {sid' : PAKESessionId} (hne : sid' ≠ sid) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with simServers := Function.update g.e.simServers sid sv' }
        activeSids := sids'
        eagerTagHit := eth' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  simp only [Function.update_of_ne hne]

private theorem isFreshMatch_update_cl_ne (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl' : Option SimClientRec) (sids' : List PAKESessionId) (eth' : Bool)
    {sid' : PAKESessionId} (hne : sid' ≠ sid) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with simClients := Function.update g.e.simClients sid cl' }
        activeSids := sids'
        eagerTagHit := eth' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  simp only [Function.update_of_ne hne]

private theorem ne_of_mem_blindTagC_svrNone {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid s : PAKESessionId} {sv : SimServerRec} {tagC : List Bool}
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (hmem : (s, tagC) ∈ g.blindTagC) : s ≠ sid := fun heq => by
  subst heq
  obtain ⟨_, ⟨sv', hsv', hsome, _⟩, _⟩ := hinv.blindTagCInv s tagC hmem
  cases Option.some.inj (hss.symm.trans hsv')
  simp [hbn] at hsome

private theorem ne_of_mem_blindTagS_clNone {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid s : PAKESessionId} {cl : SimClientRec} {tagS : List Bool}
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (hmem : (s, tagS) ∈ g.blindTagS) : s ≠ sid := fun heq => by
  subst heq
  obtain ⟨_, ⟨cl', hcl', hsome, _⟩, _⟩ := hinv.blindTagSInv s tagS hmem
  cases Option.some.inj (hsc.symm.trans hcl')
  simp [hbn] at hsome

/-! ### 2. `newKey` commutation (server `p = 0`) -/

private theorem buildMidState_setServerBundle_notFresh (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool)
    (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' = { g with
      e := { g.e with
        simServers := (Function.update g.e.simServers sid (some { sv with pakeBundle := some b })) }
      activeSids := sids'
      eagerTagHit := eth' })
    (hfm' : g'.isFreshMatch C sid = false)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex0' : PAKEKeyBundle) (msv : MidServerRec)
    (hmsv : (buildMidState C g roFn (Function.update fRest sid (ex0', ex1))).servers sid =
      some msv) :
    let mb : PAKEKeyBundle := match sv.pakeStatus with
      | .compromised => b | _ => { ex0 with kcS := b.kcS }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      { buildMidState C g roFn (Function.update fRest sid (ex0', ex1)) with
        servers := (Function.update
          (buildMidState C g roFn (Function.update fRest sid (ex0', ex1))).servers sid
          (some { msv with pakeBundle := some mb })) } := by
  intro mb
  subst hg'
  have hfm_old := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  refine buildMidState_eq_of_svr_cl C g _ hinv hinv' roFn
    (Function.update fRest sid (ex0, ex1)) (Function.update fRest sid (ex0', ex1)) _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun sid' => ?_) (fun sid' => ?_)
    (fun _ _ _ => rfl)
    (fun s _ hmem => by rw [Function.update_of_ne (ne_of_mem_blindTagC_svrNone hinv hss hbn hmem)])
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmsv
      simp only [hss, Option.map_some, Option.some.injEq] at hmsv
      subst hmsv
      rw [hfm']
      simp only [Function.update_self, Option.map_some, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mb]
      cases sv.pakeStatus <;> simp
    · rw [isFreshMatch_update_svr_ne C g sid _ sids' eth' hsid]
      simp only [Function.update_of_ne hsid]
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      rw [hfm', hfm_old]
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
    · rw [isFreshMatch_update_svr_ne C g sid _ sids' eth' hsid]
      simp only [Function.update_of_ne hsid]

private theorem buildMidState_setServerBundle_freshMatch (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none) (hst : sv.pakeStatus = .fresh)
    (cl : SimClientRec) (b₁ : PAKEKeyBundle)
    (hsc : g.e.simClients sid = some cl) (hcb : cl.pakeBundle = some b₁)
    (hcl_fr : cl.pakeStatus = .fresh) (b : PAKEKeyBundle) (eth' : Bool)
    (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' = { g with
      e := { g.e with
        simServers := (Function.update g.e.simServers sid (some { sv with pakeBundle := some b })) }
      eagerTagHit := eth' })
    (hfm' : g'.isFreshMatch C sid = true)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex0' : PAKEKeyBundle) (msv : MidServerRec)
    (hmsv : (buildMidState C g roFn
      (Function.update fRest sid (ex0', { ex0 with kcS := b.kcS }))).servers sid = some msv) :
    let mb : PAKEKeyBundle := { key := ex0.key, kcS := b.kcS, kcC := b₁.kcC }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      { buildMidState C g roFn (Function.update fRest sid (ex0', { ex0 with kcS := b.kcS })) with
        servers := (Function.update
          (buildMidState C g roFn
            (Function.update fRest sid (ex0', { ex0 with kcS := b.kcS }))).servers sid
          (some { msv with pakeBundle := some mb })) } := by
  intro mb
  subst hg'
  have hfm_old := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  obtain ⟨_, _, ⟨rec0, hfs0, _, _, _, _, _, hbo0⟩, _⟩ := hinv.simSvr sid sv hss
  obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
  have ho1 : rec1.outcome = none ∨ rec1.outcome = some .abort := by
    cases ho : rec1.outcome with
    | none => exact Or.inl rfl
    | some o => cases o with
      | abort => exact Or.inr rfl
      | key k =>
        exact absurd (hinv.freshClKey sid cl rec1 k hsc hcl_fr hfs1 ho) (by simp [hfm_old])
  refine buildMidState_eq_of_svr_cl C g _ hinv hinv' roFn
    (Function.update fRest sid (ex0, ex1))
    (Function.update fRest sid (ex0', { ex0 with kcS := b.kcS })) _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun sid' => ?_) (fun sid' => ?_)
    (fun _ _ _ => rfl)
    (fun s _ hmem => by rw [Function.update_of_ne (ne_of_mem_blindTagC_svrNone hinv hss hbn hmem)])
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmsv
      simp only [hss, Option.map_some, Option.some.injEq] at hmsv
      subst hmsv
      rw [hfm']
      rcases ho1 with ho1 | ho1 <;>
        simp only [Function.update_self, Option.map_some, hst, ↓reduceIte, hsc, Option.bind_some,
          hcb, Option.elim_some, hfs0, hfs1, hbo0 hbn, ho1, mb]
    · rw [isFreshMatch_update_svr_ne C g sid _ g.activeSids eth' hsid]
      simp only [Function.update_of_ne hsid]
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      rw [hfm', hfm_old]
      rcases ho1 with ho1 | ho1 <;>
        simp only [Function.update_self, hfs1, hsc, hcb, hcl_fr, Option.map_some, Option.bind_some,
          Option.elim_some, ↓reduceIte, Bool.false_eq_true, hfs0, hbo0 hbn, ho1]
    · rw [isFreshMatch_update_svr_ne C g sid _ g.activeSids eth' hsid]
      simp only [Function.update_of_ne hsid]

private theorem g2Relate_comm_newKeyServer_indep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (hnot_fm : ∀ b,
      GhostState.isFreshMatch C
        { g with
          e := { g.e with
            simServers := (Function.update g.e.simServers sid
              (some { sv with pakeBundle := some b })) }
          activeSids := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
          eagerTagHit := g.eagerTagHit || ((sv.pakeStatus != .compromised) &&
            g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)) } sid = false)
    (hfix_none : sv.pakeStatus = .fresh → (1 : Fin 2) ∉ C →
      ∀ roFn extras cl, (buildMidState C g roFn extras).clients sid = some cl →
        cl.pakeStatus = .fresh → cl.uid = sv.uid → cl.salt = some sv.salt →
        (buildMidState C g roFn extras).regPw sv.uid = some cl.pw → cl.pakeBundle = none) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?)))))) := by
  have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
  refine g2Relate_comm_newKey_indep saltLen outLen keyLen kcLen κ C sid 0 true sv.pakeStatus
    chosen? g hinv
    (fun b =>
      { g with
        e := { g.e with simServers := (Function.update g.e.simServers sid
          (some { sv with pakeBundle := some b })) }
        activeSids := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
        eagerTagHit := g.eagerTagHit || ((sv.pakeStatus != .compromised) &&
          g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)) })
    (fun _ => rfl) (fun _ => rfl)
    (by
      simp only [ghostStep, ↓reduceIte, h0, hss, hbn, Option.isSome_none, Bool.false_eq_true]
      rfl)
    (fun b ex0 => { ex0 with kcS := b.kcS }) (bind_sampleKeyBundle_kcS_eq keyLen kcLen κ)
    (fun roFn mb ex1 fRest =>
      let s := buildMidState C g roFn (Function.update fRest sid (emptyKeyBundle, ex1))
      match s.servers sid with
      | some msv => { s with servers := (Function.update s.servers sid
          (some { msv with pakeBundle := some mb })) }
      | none => s)
    (fun roFn ex1 ex0 fRest => buildMidState_indep_ex0_of_svrNone C g sid sv hss hbn roFn fRest
      ex0 emptyKeyBundle ex1)
    (fun roFn _ ex1 fRest => ?_) (fun roFn _ b hinvB ex1 ex0 fRest => ?_)
  · cases hmsv : (buildMidState C g roFn
        (Function.update fRest sid (emptyKeyBundle, ex1))).servers sid with
    | none => exact absurd hmsv (by simp [buildMidState, hss])
    | some msv =>
      have hmsv_v := hmsv
      dsimp only [buildMidState] at hmsv_v
      simp only [hss, hbn, Option.map_none, Option.map_some, Option.some.injEq] at hmsv_v
      subst hmsv_v
      dsimp only [midStep, midStepSub]
      simp only [↓reduceIte, hmsv, Option.isSome_none, Bool.false_eq_true]
      cases hst : sv.pakeStatus with
      | compromised => cases chosen? <;> rfl
      | interrupted => rfl
      | fresh =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp [h1]
        · cases hmc : (buildMidState C g roFn
              (Function.update fRest sid (emptyKeyBundle, ex1))).clients sid with
          | none => simp [h1]
          | some mcl =>
            by_cases hc : mcl.pakeStatus = .fresh ∧ mcl.uid = sv.uid ∧ mcl.salt = some sv.salt ∧
                (buildMidState C g roFn
                  (Function.update fRest sid (emptyKeyBundle, ex1))).regPw sv.uid = some mcl.pw
            · obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
              simp [h1, hc1, hc2, hc3, hc4, hfix_none hst h1 roFn _ mcl hmc hc1 hc2 hc3 hc4]
            · simp [h1, hc]
  · cases hmsv : (buildMidState C g roFn
        (Function.update fRest sid (emptyKeyBundle, ex1))).servers sid with
    | none => exact absurd hmsv (by simp [buildMidState, hss])
    | some msv =>
      dsimp only
      rw [hmsv]
      exact buildMidState_setServerBundle_notFresh C g hinv sid sv hss hbn b _ _ _
        hinvB rfl (hnot_fm b) roFn fRest ex0 ex1 emptyKeyBundle msv hmsv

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
  have hact : sid ∈ g.activeSids := (hinv.simCl sid cl hsc).2.2 (by simp [hcb])
  obtain ⟨_, ⟨rec1, pw1', hfs1, huid1, hpw1', _⟩, _⟩ := hinv.simCl sid cl hsc
  simp only [GhostState.clientPw, hfs1, hpw1', Option.bind_some, Option.some.injEq] at hpw1
  subst hpw1
  have hfm_old := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  let mkG (b : PAKEKeyBundle) : GhostState :=
    { g with
      e := { g.e with simServers := (Function.update g.e.simServers sid
        (some { sv with pakeBundle := some b })) }
      eagerTagHit := g.eagerTagHit || ((PAKEStatus.fresh != .compromised) &&
        g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)) }
  have hgs : ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g =
      (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
        (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := .fresh, completed := true }))⟩),
          mkG b) := by
    dsimp only [ghostStep, mkG]
    simp only [↓reduceIte, h0, hss, hbn, Option.isSome_none, Bool.false_eq_true, hact, hst]
  have hinv_b := ghostInv_of_ghostStep_newKey_map saltLen outLen keyLen kcLen κ C sid 0 chosen? g
    hinv _ _ mkG hgs
  rw [hgs]
  refine g2Relate_comm_newKey_setup outLen keyLen kcLen κ C g _ _ mkG g.activeSids
    (midStep false saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))))
    (fun _ => rfl) (fun _ => rfl) fun roFn _ => ?_
  let updS (ex1 : PAKEKeyBundle) (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
      MidState :=
    let s := buildMidState C g roFn (Function.update fRest sid (emptyKeyBundle, ex1))
    match s.servers sid with
    | some msv => { s with servers := (Function.update s.servers sid
        (some { msv with pakeBundle := some { key := ex1.key, kcS := ex1.kcS, kcC := b₁.kcC } })) }
    | none => s
  refine bind_newKey_freshMatch_comm keyLen kcLen κ g.activeSids sid hact true _
    (fun b ex0 => { ex0 with kcS := b.kcS }) (bind_sampleKeyBundle_kcS_eq keyLen kcLen κ)
    (fun b extras => buildMidState C (mkG b) roFn extras)
    (fun extras => midStep false saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) (buildMidState C g roFn extras))
    updS (fun ex0' ex1 fRest => ?_) (fun b hb ex0 ex1 fRest => ?_)
  · rw [buildMidState_indep_ex0_of_svrNone C g sid sv hss hbn roFn fRest ex0' emptyKeyBundle
      ex1]
    cases hmsv : (buildMidState C g roFn
        (Function.update fRest sid (emptyKeyBundle, ex1))).servers sid with
    | none => exact absurd hmsv (by simp [buildMidState, hss])
    | some msv =>
      have hmsv_v := hmsv
      dsimp only [buildMidState] at hmsv_v
      simp only [hss, hbn, Option.map_none, Option.map_some, Option.some.injEq] at hmsv_v
      subst hmsv_v
      have hmcl : (buildMidState C g roFn
            (Function.update fRest sid (emptyKeyBundle, ex1))).clients sid =
          some (MidClientRec.mk cl.uid pw1' (some cl.salt)
            ((g.e.roCache.lookup { uid := cl.uid, salt := cl.salt, pw := pw1' }).or
              ((g.fixedRO { uid := cl.uid, salt := cl.salt, pw := pw1' }).or
                (roFn { uid := cl.uid, salt := cl.salt, pw := pw1' })))
            .fresh (some { key := ex1.key, kcS := ex1.kcS, kcC := b₁.kcC }) rec1.outcome) := by
        dsimp only [buildMidState]
        simp only [hfs1, hsc, huid1, hpw1', Option.getD_some, hcb, hcl_fr, hfm_old,
          Bool.false_eq_true, ↓reduceIte, Function.update_self, Option.map_some]
      dsimp only [midStep, midStepSub, updS]
      simp only [↓reduceIte, hmsv, hst, Option.isSome_none, Bool.false_eq_true, h1, hmcl,
        hcl_u, hcl_s, buildMidState_regPw, hreg1, and_self, decide_true]
  · dsimp only [updS]
    cases hmsv : (buildMidState C g roFn
        (Function.update fRest sid (emptyKeyBundle, { ex0 with kcS := b.kcS }))).servers sid with
    | none => exact absurd hmsv (by simp [buildMidState, hss])
    | some msv =>
      have hfm' : (mkG b).isFreshMatch C sid = true := by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        have hreg' : (g.e.files sv.uid).map Prod.fst = some pw1' := hreg1
        simp [mkG, h0, h1, hsc, hfs1, hpw1', hst, hcl_fr, hcb, hcl_u, hcl_s, hreg']
      exact buildMidState_setServerBundle_freshMatch C g hinv sid sv hss hbn hst cl b₁ hsc hcb
        hcl_fr b _ (mkG b) (hinv_b b hb) rfl hfm' roFn fRest ex0 ex1 emptyKeyBundle msv hmsv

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
    | some b₀ =>
      dsimp only [ghostStep]
      simp only [↓reduceIte, h0, hss, hbn, Option.isSome_some]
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
          sv hss hbn (fun b => ?_) (fun hst h1 roFn extras mcl hmc hcl_fr hu hs hreg => ?_)
        · unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [h1]
          · simp only [h0, h1, or_self, ↓reduceIte, Function.update_self]
            cases hsc : g.e.simClients sid with
            | none => simp
            | some cl =>
              cases hcp : (g.e.fSessions (PAKESessionKey.mk 1 sid)).bind
                  APAKESessionRecord.password with
              | none => simp
              | some pw1 =>
                simp only [decide_eq_false_iff_not]
                rintro ⟨hst, _, hcl_fr, hcb_s, hu, hs, hreg⟩
                rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
                exact hfm_cond ⟨hst, h1, cl, b₁, pw1, hsc, hcb, hcl_fr, hu.symm, hs.symm, hcp, hreg⟩
        · dsimp only [buildMidState] at hmc
          cases hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) with
          | none => simp [hfs1] at hmc
          | some rec1 =>
            cases hsc : g.e.simClients sid with
            | none =>
              simp only [hfs1, hsc] at hmc
              cases hmc
              rfl
            | some cl =>
              obtain ⟨_, ⟨rec1', pw1, hfs1', huid1, hpw1, _⟩, _⟩ := hinv.simCl sid cl hsc
              rw [hfs1] at hfs1'
              cases hfs1'
              simp only [hfs1, hsc, huid1, hpw1, Option.getD_some, Option.map_some,
                Option.some.injEq] at hmc
              subst hmc
              cases hcb : cl.pakeBundle with
              | none => rfl
              | some b₁ =>
                exfalso
                rw [buildMidState_regPw] at hreg
                exact hfm_cond ⟨hst, h1, cl, b₁, pw1, hsc, hcb, hcl_fr, hu,
                  Option.some.inj hs, by simp [GhostState.clientPw, hfs1, hpw1], hreg⟩

/-! ### 3. `newKey` commutation (client `p ≠ 0`) -/

private theorem buildMidState_setClientBundle_notFresh (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (b : PAKEKeyBundle) (sids' : List PAKESessionId) (eth' : Bool)
    (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' = { g with
      e := { g.e with
        simClients := (Function.update g.e.simClients sid (some { cl with pakeBundle := some b })) }
      activeSids := sids'
      eagerTagHit := eth' })
    (hfm' : g'.isFreshMatch C sid = false)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex1' : PAKEKeyBundle) (mcl : MidClientRec)
    (hmcl : (buildMidState C g roFn (Function.update fRest sid (ex0, ex1'))).clients sid =
      some mcl) :
    let mb : PAKEKeyBundle := match cl.pakeStatus with
      | .compromised => b | _ => { ex1 with kcC := b.kcC }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      { buildMidState C g roFn (Function.update fRest sid (ex0, ex1')) with
        clients := (Function.update
          (buildMidState C g roFn (Function.update fRest sid (ex0, ex1'))).clients sid
          (some { mcl with pakeBundle := some mb })) } := by
  intro mb
  subst hg'
  have hfm_old := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
  refine buildMidState_eq_of_svr_cl C g _ hinv hinv' roFn
    (Function.update fRest sid (ex0, ex1)) (Function.update fRest sid (ex0, ex1')) _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun sid' => ?_) (fun sid' => ?_)
    (fun s _ hmem => by rw [Function.update_of_ne (ne_of_mem_blindTagS_clNone hinv hsc hbn hmem)])
    (fun _ _ _ => rfl)
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      rw [hfm', hfm_old]
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
    · rw [isFreshMatch_update_cl_ne C g sid _ sids' eth' hsid]
      simp only [Function.update_of_ne hsid]
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmcl
      simp only [hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl
      subst hmcl
      rw [hfm']
      simp only [Function.update_self, hfs1, Option.map_some, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mb]
      cases cl.pakeStatus <;> simp
    · rw [isFreshMatch_update_cl_ne C g sid _ sids' eth' hsid]
      simp only [Function.update_of_ne hsid]

private theorem buildMidState_setClientBundle_freshMatch (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none) (hst : cl.pakeStatus = .fresh)
    (sv : SimServerRec) (b₀ : PAKEKeyBundle)
    (hss : g.e.simServers sid = some sv) (hsb : sv.pakeBundle = some b₀)
    (hsv_fr : sv.pakeStatus = .fresh) (b : PAKEKeyBundle) (eth' : Bool)
    (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' = { g with
      e := { g.e with
        simClients := (Function.update g.e.simClients sid (some { cl with pakeBundle := some b })) }
      eagerTagHit := eth' })
    (hfm' : g'.isFreshMatch C sid = true)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex1' : PAKEKeyBundle) (mcl : MidClientRec)
    (hmcl : (buildMidState C g roFn
      (Function.update fRest sid ({ ex0 with kcC := b.kcC }, ex1'))).clients sid = some mcl) :
    let mb : PAKEKeyBundle := { key := ex0.key, kcS := b₀.kcS, kcC := b.kcC }
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) =
      { buildMidState C g roFn (Function.update fRest sid ({ ex0 with kcC := b.kcC }, ex1')) with
        clients := (Function.update
          (buildMidState C g roFn
            (Function.update fRest sid ({ ex0 with kcC := b.kcC }, ex1'))).clients sid
          (some { mcl with pakeBundle := some mb })) } := by
  intro mb
  subst hg'
  have hfm_old := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  obtain ⟨_, ⟨rec1, _, hfs1, _, _, _, _, _, _, hbo1⟩, _⟩ := hinv.simCl sid cl hsc
  obtain ⟨_, _, ⟨rec0, hfs0, _⟩, _⟩ := hinv.simSvr sid sv hss
  have ho0 : rec0.outcome = none ∨ rec0.outcome = some .abort := by
    cases ho : rec0.outcome with
    | none => exact Or.inl rfl
    | some o => cases o with
      | abort => exact Or.inr rfl
      | key k =>
        exact absurd (hinv.freshSvrKey sid sv rec0 k hss hsv_fr hfs0 ho) (by simp [hfm_old])
  refine buildMidState_eq_of_svr_cl C g _ hinv hinv' roFn
    (Function.update fRest sid (ex0, ex1))
    (Function.update fRest sid ({ ex0 with kcC := b.kcC }, ex1')) _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun sid' => ?_) (fun sid' => ?_)
    (fun s _ hmem => by rw [Function.update_of_ne (ne_of_mem_blindTagS_clNone hinv hsc hbn hmem)])
    (fun _ _ _ => rfl)
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      rw [hfm', hfm_old]
      rcases ho0 with ho0 | ho0 <;>
        simp only [Function.update_self, hss, hsb, hsv_fr, Option.map_some, Option.bind_some,
          Option.elim_some, ↓reduceIte, Bool.false_eq_true, hfs0, hfs1, hbo1 hbn, ho0]
    · rw [isFreshMatch_update_cl_ne C g sid _ g.activeSids eth' hsid]
      simp only [Function.update_of_ne hsid]
  · dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmcl
      simp only [hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl
      subst hmcl
      rw [hfm']
      rcases ho0 with ho0 | ho0 <;>
        simp only [Function.update_self, hfs1, Option.map_some, hst, ↓reduceIte, hss,
          Option.bind_some, hsb, Option.elim_some, hfs0, hbo1 hbn, ho0, mb]
    · rw [isFreshMatch_update_cl_ne C g sid _ g.activeSids eth' hsid]
      simp only [Function.update_of_ne hsid]

private theorem g2Relate_comm_newKeyClient_indep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g)
    (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (hnot_fm : ∀ b,
      GhostState.isFreshMatch C
        { g with
          e := { g.e with
            simClients := (Function.update g.e.simClients sid
              (some { cl with pakeBundle := some b })) }
          activeSids := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
          eagerTagHit := g.eagerTagHit || ((cl.pakeStatus != .compromised) &&
            g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)) } sid = false)
    (hfix_none : cl.pakeStatus = .fresh → (0 : Fin 2) ∉ C →
      ∀ roFn extras mcl sv, (buildMidState C g roFn extras).clients sid = some mcl →
        (buildMidState C g roFn extras).servers sid = some sv →
        sv.pakeStatus = .fresh → sv.uid = cl.uid → sv.salt = cl.salt →
        (buildMidState C g roFn extras).regPw sv.uid = some mcl.pw → sv.pakeBundle = none) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?)))))) := by
  obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
  refine g2Relate_comm_newKey_indep saltLen outLen keyLen kcLen κ C sid p false cl.pakeStatus
    chosen? g hinv
    (fun b =>
      { g with
        e := { g.e with simClients := (Function.update g.e.simClients sid
          (some { cl with pakeBundle := some b })) }
        activeSids := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
        eagerTagHit := g.eagerTagHit || ((cl.pakeStatus != .compromised) &&
          g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)) })
    (fun _ => rfl) (fun _ => rfl)
    (by
      simp only [ghostStep, hp, ↓reduceIte, hsc, hbn, Option.isSome_none, Bool.false_eq_true]
      rfl)
    (fun b ex1 => { ex1 with kcC := b.kcC }) (bind_sampleKeyBundle_kcC_eq keyLen kcLen κ)
    (fun roFn mb ex0 fRest =>
      let s := buildMidState C g roFn (Function.update fRest sid (ex0, emptyKeyBundle))
      match s.clients sid with
      | some mcl => { s with clients := (Function.update s.clients sid
          (some { mcl with pakeBundle := some mb })) }
      | none => s)
    (fun roFn ex0 ex1 fRest => buildMidState_indep_ex1_of_clNone C g sid cl hsc hbn roFn fRest
      ex0 ex1 emptyKeyBundle)
    (fun roFn hro ex0 fRest => ?_) (fun roFn _ b hinvB ex0 ex1 fRest => ?_)
  · obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
      { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
    cases hmcl : (buildMidState C g roFn
        (Function.update fRest sid (ex0, emptyKeyBundle))).clients sid with
    | none => exact absurd hmcl (by simp [buildMidState, hfs1])
    | some mcl =>
      have hmcl_v := hmcl
      dsimp only [buildMidState] at hmcl_v
      simp only [hfs1, hsc, huid1, hpw1, hbn, Option.map_none, Option.getD_some, Option.map_some,
        Option.some.injEq] at hmcl_v
      subst hmcl_v
      dsimp only [midStep, midStepSub]
      simp only [hp, ↓reduceIte, hmcl, hrw1, Option.isSome_none, Bool.false_eq_true]
      cases hst : cl.pakeStatus with
      | compromised => cases chosen? <;> rfl
      | interrupted => rfl
      | fresh =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp [h0]
        · cases hms : (buildMidState C g roFn
              (Function.update fRest sid (ex0, emptyKeyBundle))).servers sid with
          | none => simp [h0]
          | some msv =>
            by_cases hc : msv.pakeStatus = .fresh ∧ msv.uid = cl.uid ∧ msv.salt = cl.salt ∧
                (buildMidState C g roFn
                  (Function.update fRest sid (ex0, emptyKeyBundle))).regPw msv.uid = some pw1
            · obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
              simp [h0, hc1, hc2, hc3, hfix_none hst h0 roFn _ _ msv hmcl hms hc1 hc2 hc3 hc4]
            · simp [h0, hc]
  · cases hmcl : (buildMidState C g roFn
        (Function.update fRest sid (ex0, emptyKeyBundle))).clients sid with
    | none => exact absurd hmcl (by simp [buildMidState, hfs1])
    | some mcl =>
      dsimp only
      rw [hmcl]
      exact buildMidState_setClientBundle_notFresh C g hinv sid cl hsc hbn b _ _ _
        hinvB rfl (hnot_fm b) roFn fRest ex0 ex1 emptyKeyBundle mcl hmcl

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
  have h1 : (1 : Fin 2) ∉ C := (hinv.simCl sid cl hsc).1
  obtain ⟨_, _, _, hact_fn⟩ := hinv.simSvr sid sv hss
  have hact : sid ∈ g.activeSids := hact_fn (by simp [hsb])
  obtain ⟨_, ⟨rec1, pw1', hfs1, huid1, hpw1', hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
  simp only [GhostState.clientPw, hfs1, hpw1', Option.bind_some, Option.some.injEq] at hpw1
  subst hpw1
  have hfm_old := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  let mkG (b : PAKEKeyBundle) : GhostState :=
    { g with
      e := { g.e with simClients := (Function.update g.e.simClients sid
        (some { cl with pakeBundle := some b })) }
      eagerTagHit := g.eagerTagHit || ((PAKEStatus.fresh != .compromised) &&
        g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)) }
  have hgs : ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g =
      (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
        (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := .fresh, completed := true }))⟩),
          mkG b) := by
    dsimp only [ghostStep, mkG]
    simp only [hp, ↓reduceIte, hsc, hbn, Option.isSome_none, Bool.false_eq_true, hact, hst]
  have hinv_b := ghostInv_of_ghostStep_newKey_map saltLen outLen keyLen kcLen κ C sid p chosen? g
    hinv _ _ mkG hgs
  rw [hgs]
  refine g2Relate_comm_newKey_setup outLen keyLen kcLen κ C g _ _ mkG g.activeSids
    (midStep false saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))))
    (fun _ => rfl) (fun _ => rfl) fun roFn hro => ?_
  obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
    { uid := cl.uid, salt := cl.salt, pw := pw1' } hknown1
  let updC (ex0 : PAKEKeyBundle) (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
      MidState :=
    let s := buildMidState C g roFn (Function.update fRest sid (ex0, emptyKeyBundle))
    match s.clients sid with
    | some mcl => { s with clients := (Function.update s.clients sid
        (some { mcl with pakeBundle := some { key := ex0.key, kcS := b₀.kcS, kcC := ex0.kcC } })) }
    | none => s
  refine bind_newKey_freshMatch_comm keyLen kcLen κ g.activeSids sid hact false _
    (fun b ex0 => { ex0 with kcC := b.kcC }) (bind_sampleKeyBundle_kcC_eq keyLen kcLen κ)
    (fun b extras => buildMidState C (mkG b) roFn extras)
    (fun extras => midStep false saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) (buildMidState C g roFn extras))
    updC (fun ex0 ex1' fRest => ?_) (fun b hb ex0 ex1 fRest => ?_)
  · rw [buildMidState_indep_ex1_of_clNone C g sid cl hsc hbn roFn fRest ex0 ex1'
      emptyKeyBundle]
    cases hmcl : (buildMidState C g roFn
        (Function.update fRest sid (ex0, emptyKeyBundle))).clients sid with
    | none => exact absurd hmcl (by simp [buildMidState, hfs1])
    | some mcl =>
      have hmcl_v := hmcl
      dsimp only [buildMidState] at hmcl_v
      simp only [hfs1, hsc, huid1, hpw1', hbn, Option.map_none, Option.getD_some, Option.map_some,
        Option.some.injEq] at hmcl_v
      subst hmcl_v
      have hmsv : (buildMidState C g roFn
            (Function.update fRest sid (ex0, emptyKeyBundle))).servers sid =
          some (MidServerRec.mk sv.uid sv.salt
            ((((buildMidState C g roFn
              (Function.update fRest sid (ex0, emptyKeyBundle))).files sv.uid).map
                fun x => x.2.rw).getD []) .fresh
            (some { key := ex0.key, kcS := b₀.kcS, kcC := ex0.kcC })
            ((g.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome)) := by
        dsimp only [buildMidState]
        simp only [hss, hsb, hsv_fr, hfm_old, Bool.false_eq_true, ↓reduceIte,
          Function.update_self, Option.map_some]
      have hreg_cl : g.regPw cl.uid = some pw1' := hsv_u ▸ hreg1
      dsimp only [midStep, midStepSub, updC]
      simp only [hp, ↓reduceIte, hmcl, hst, hrw1, Option.isSome_none, Bool.false_eq_true, h0,
        hmsv, hsv_u, hsv_s, buildMidState_regPw, hreg_cl, and_self, decide_true]
  · dsimp only [updC]
    cases hmcl : (buildMidState C g roFn
        (Function.update fRest sid ({ ex0 with kcC := b.kcC }, emptyKeyBundle))).clients sid with
    | none => exact absurd hmcl (by simp [buildMidState, hfs1])
    | some mcl =>
      have hfm' : (mkG b).isFreshMatch C sid = true := by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        have hreg' : (g.e.files cl.uid).map Prod.fst = some pw1' := hsv_u ▸ hreg1
        simp [mkG, h0, h1, hss, hfs1, hpw1', hst, hsv_fr, hsb, hsv_u, hsv_s, hreg']
      exact buildMidState_setClientBundle_freshMatch C g hinv sid cl hsc hbn hst sv b₀ hss hsb
        hsv_fr b _ (mkG b) (hinv_b b hb) rfl hfm' roFn fRest ex0 ex1 emptyKeyBundle mcl hmcl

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
    obtain ⟨h1, ⟨rec1, pw1, hfs1, huid1, hpw1, hknown1, _⟩, _⟩ := hinv.simCl sid cl hsc
    cases hbn : cl.pakeBundle with
    | some b₁ =>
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
          hinv cl hsc hbn (fun b => ?_)
          (fun hst h0 roFn extras mcl msv hmcl hms hsv_fr hu hs hreg => ?_)
        · unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp [h0]
          · simp only [h0, h1, or_self, ↓reduceIte, Function.update_self]
            cases hss : g.e.simServers sid with
            | none => simp
            | some sv =>
              simp only [hfs1, hpw1, Option.bind_some, decide_eq_false_iff_not]
              rintro ⟨hsv_fr, hsb_s, hst, _, hu, hs, hreg⟩
              rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
              exact hfm_cond ⟨hst, h0, sv, b₀, hss, hsb, hsv_fr, hu, hs, hreg⟩
        · have hmpw : mcl.pw = pw1 := by
            dsimp only [buildMidState] at hmcl
            simp only [hfs1, hsc, huid1, hpw1, Option.getD_some, Option.map_some,
              Option.some.injEq] at hmcl
            subst hmcl
            rfl
          dsimp only [buildMidState] at hms
          cases hss : g.e.simServers sid with
          | none => simp [hss] at hms
          | some sv =>
            simp only [hss, Option.map_some, Option.some.injEq] at hms
            subst hms
            cases hsb : sv.pakeBundle with
            | none => rfl
            | some b₀ =>
              exfalso
              rw [buildMidState_regPw, hmpw] at hreg
              exact hfm_cond ⟨hst, h0, sv, b₀, hss, hsb, hsv_fr, hu, hs, hreg⟩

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
  · cases nq with
    | readPwdFile _ | readServerSalt _ | readServerConfirm _ | readClientConfirm _
    | deliverSalt _ _ | deliverServerConfirm _ _ | deliverClientConfirm _ _ =>
      dsimp only [ghostStep] at hm
      repeat'
        first
        | supp_cases hm <;> rfl
        | split at hm
  · fin_cases j
    · rcases sq with ⟨_, _⟩ | bq
      · supp_cases hm [ghostStep]
        rfl
      · cases bq with
        | listSessions | readSession _ _ | testPwd _ _ _ | newKey _ _ _ =>
          dsimp only [ghostStep] at hm
          repeat'
            first
            | supp_cases hm <;> rfl
            | split at hm
    · rcases sq with ⟨i, hq⟩ | hq
      · dsimp only [ghostStep] at hm
        split at hm
        · rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨⟨v, st⟩, hmem, heq⟩
          cases heq
          exact ghostEvalRO_saltBad_eq outLen κ C hq g v st hmem
        · supp_cases hm
          rfl
      · dsimp only [ghostStep] at hm
        rw [PMF.mem_support_map_iff] at hm
        rcases hm with ⟨⟨v, st⟩, hmem, heq⟩
        cases heq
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
  · rcases sq with ⟨i, hq⟩ | hq
    · change (ghostStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 1 (.inl (i, hq))))) g).bind _ =
        (g2Relate outLen keyLen kcLen κ C g).bind fun s =>
          midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 (.inl (i, hq))))) s
      dsimp only [ghostStep, midStep, midStepSub]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        have hro := g2Relate_comm_evalRO outLen keyLen kcLen κ C hq g hinv
        have h := congrArg (PMF.map fun (v, s) =>
          ((Sum.inr (Sum.inr ⟨1, Sum.inl (some v)⟩) :
            PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inl (i, hq)))))), s)) hro
        simpa only [pmf_norm] using h
      · simp only [hi, ↓reduceIte]
        exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => rfl
    · change (ghostStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 1 (.inr hq)))) g).bind _ =
        (g2Relate outLen keyLen kcLen κ C g).bind fun s =>
          midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 (.inr hq)))) s
      dsimp only [ghostStep, midStep, midStepSub]
      have hro := g2Relate_comm_evalRO outLen keyLen kcLen κ C hq g hinv
      have h := congrArg (PMF.map fun (v, s) =>
        ((Sum.inr (Sum.inr ⟨1, Sum.inr v⟩) :
          PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inr hq))))), s)) hro
      simpa only [pmf_norm] using h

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
    (GhostInv C) GhostState.saltBad
    (fun q g hinv hgood cont ih => by
      rcases q with ⟨i, x⟩ | q
      · exact g2Relate_step_inl saltLen outLen keyLen kcLen κ C i x g hinv hgood cont ih
      · refine ProbOracleComp.simulation_untilBad_step_exact ?_ (fun a g' hm => ?_) ih
        · rcases q with ⟨_, _⟩ | nq
          · dsimp only [ghostStep]
            exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => rfl
          · cases nq with
            | outer nq => exact g2Relate_comm_outer saltLen outLen keyLen kcLen κ C nq g hinv
            | sub j sq =>
              exact g2Relate_comm_sub saltLen outLen keyLen kcLen κ C j sq g hinv
        · have hgood' : g'.saltBad = false :=
            (ghostStep_inr_saltBad_eq saltLen outLen keyLen kcLen κ C q g a g' hm).trans hgood
          exact ⟨ghostStep_preserves_ghostInv saltLen outLen keyLen kcLen κ C (.inr q) g hinv
            a g' hm hgood', hgood'⟩)
    prog ghostInit (ghostInv_init C) rfl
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
  have hsim := (g2_simulates_g1_until_saltBad saltLen outLen keyLen kcLen κ C (Z κ z)).symm
  have hmap := hsim.map Prod.fst
  have hfst : (((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) ghostInit).bind fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·)).map
      Prod.fst) =
      (ProbOracleComp.runWith (idealEagerStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) eagerIdealInit).map Prod.fst := by
    rw [← eval_ghost_eq_idealEager saltLen outLen keyLen kcLen C Z κ z, PMF.map_bind]
    have hcongr : ∀ x : Bool × GhostState,
        PMF.map Prod.fst ((g2Relate outLen keyLen kcLen κ C x.2).map (x.1, ·)) =
          PMF.pure x.1 := fun ⟨v, g'⟩ => by
      rw [PMF.map_comp]
      exact PMF.map_const (g2Relate outLen keyLen kcLen κ C g') v
    simp_rw [hcongr]
    exact PMF.bind_pure_comp Prod.fst _
  rw [hfst] at hmap
  exact hmap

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
