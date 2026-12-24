/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.UntilBad
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSim
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B3b): `G₂`-to-`G₁` Party-Input and Outer-Network Step Dispatch

Combines the per-operation `g2Relate` commutation lemmas from `LocalIdealGhostSim.lean` into the
full party-input step (`g2Relate_step_inl`) and full outer-network commutation
(`g2Relate_comm_outer`) between `ghostStep` and `midStep false`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_step_inl`: simulation-until-`saltBad` step
  bound for every party-input query `(.inl (i, x))`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_outer`: exact commutation between
  `ghostStep` and `midStep false` for every outer-network query `PAKEtoAPAKENetQ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open ProbOracleComp (simulation_untilBad_step_exact simulation_untilBad_step_split)
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Party-input simulation-until-`saltBad` step -/

private theorem g2Relate_step_inl_noop {α : Type} {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} {x : APAKEInput} {g : GhostState}
    (hinv : GhostInv C g) (hkl : GhostKeyLenInv keyLen κ g) (hgood : g.saltBad = false)
    {cont : PAKEtoAPAKELocalExecSpec (.inl (i, x)) → ProbOracleComp PAKEtoAPAKELocalExecSpec α}
    (ih : ∀ a g', GhostInv C g' ∧ GhostKeyLenInv keyLen κ g' → g'.saltBad = false →
      CloseTo
        ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) (cont a) g').bind
          fun (v, st) => (g2Relate outLen keyLen kcLen κ C st).map (v, ·))
        ((g2Relate outLen keyLen kcLen κ C g').bind fun t =>
          ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C) (cont a) t)
        ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
          (cont a) g').toOuterMeasure {y | y.2.saltBad = true}))
    (r : Option (APAKEOutput (List Bool)))
    (hg : ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g = PMF.pure (r, g))
    (hm : ∀ roFn extras, midStep false saltLen outLen keyLen kcLen κ C (.inl (i, x))
      (buildMidState C g roFn extras) = PMF.pure (r, buildMidState C g roFn extras)) :
    CloseTo
      (((ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).bind fun (a, g') =>
          ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) (cont a) g').bind
        fun (v, st) => (g2Relate outLen keyLen kcLen κ C st).map (v, ·))
      (((g2Relate outLen keyLen kcLen κ C g).bind
          (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, x)))).bind fun (a, t') =>
        ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C) (cont a) t')
      (((ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).bind fun (a, g') =>
          ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
            (cont a) g').toOuterMeasure {y | y.2.saltBad = true}) :=
  simulation_untilBad_step_exact
    (hg ▸ g2Relate_comm_det outLen keyLen kcLen κ C g g r _ rfl rfl fun ro _ ex _ => hm ro ex)
    (fun _ _ hm' =>
      (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp (hg ▸ hm'))).2 ▸ ⟨⟨hinv, hkl⟩, hgood⟩)
    ih

/-- Simulation-until-`saltBad` step bound for every party-input query `(.inl (i, x))`. -/
theorem g2Relate_step_inl {α : Type} (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (g : GhostState) (hinv : GhostInv C g) (hkl : GhostKeyLenInv keyLen κ g)
    (hgood : g.saltBad = false)
    (cont : PAKEtoAPAKELocalExecSpec (.inl (i, x)) →
      ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    (ih : ∀ a g', GhostInv C g' ∧ GhostKeyLenInv keyLen κ g' → g'.saltBad = false →
      CloseTo
        ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) (cont a) g').bind
          fun (v, st) => (g2Relate outLen keyLen kcLen κ C st).map (v, ·))
        ((g2Relate outLen keyLen kcLen κ C g').bind fun t =>
          ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C) (cont a) t)
        ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
          (cont a) g').toOuterMeasure {y | y.2.saltBad = true})) :
    CloseTo
      (((ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).bind fun (a, g') =>
          ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) (cont a) g').bind
        fun (v, st) => (g2Relate outLen keyLen kcLen κ C st).map (v, ·))
      (((g2Relate outLen keyLen kcLen κ C g).bind
          (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, x)))).bind fun (a, t') =>
        ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C) (cont a) t')
      (((ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).bind fun (a, g') =>
          ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
            (cont a) g').toOuterMeasure {y | y.2.saltBad = true}) := by
  by_cases hi : i ∈ C
  · exact g2Relate_step_inl_noop hinv hkl hgood ih none (by simp [ghostStep, hi])
      fun _ _ => by simp [midStep, midStepParty, hi]
  cases x with
  | storePwdFile uid pw =>
    cases hgf : g.e.files uid with
    | some _ =>
      exact g2Relate_step_inl_noop hinv hkl hgood ih none (by simp [ghostStep, hi, hgf])
        fun _ _ => by simp [midStep, midStepParty, buildMidState, hi, hgf]
    | none =>
      refine simulation_untilBad_step_split (ghostStep_saltBad_monotone saltLen outLen keyLen
          kcLen κ C) (BitString.uniformList (saltLen κ)) _ _
        (by
          simp only [ghostStep, hi, ↓reduceIte, hgf]
          rfl)
        (fun t ht => by
          have htf : t.files uid = none := by
            supp_cases ht [g2Relate]
            simp [buildMidState, hgf]
          simp only [midStep, midStepParty, hi, ↓reduceIte, htf]
          rfl)
        (fun salt hsalt => by
          by_cases hhit : salt ∈ g.allROSalts
          · exact Or.inl fun _ hx => by
              supp_cases hx
              simp [hhit]
          · refine Or.inr ⟨g2Relate_comm_storePwdFile_fresh outLen keyLen kcLen κ C uid pw
              g hinv hgf salt hhit, fun a g' hm' => ?_⟩
            have hg'b : g'.saltBad = false := by
              supp_cases hm'
              simp [hgood, hhit]
            have hm_step : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
                (.inl (i, .storePwdFile uid pw)) g).support := by
              simpa only [ghostStep, hi, ↓reduceIte, hgf, PMF.mem_support_bind_iff] using
                ⟨salt, hsalt, hm'⟩
            exact ⟨⟨ghostStep_storePwdFile_inv _ _ _ _ _ _ _ _ _ _ hinv _ _ hm_step hg'b,
              ghostStep_preserves_ghostKeyLenInv _ _ _ _ _ _ _ _ hkl _ _ hm_step⟩, hg'b⟩) ih
  | compromiseFile _ =>
    exact g2Relate_step_inl_noop hinv hkl hgood ih none (by simp [ghostStep, hi])
      fun _ _ => by simp [midStep, midStepParty, hi]
  | serverSession sid uid =>
    refine simulation_untilBad_step_exact
      (g2Relate_comm_serverSession saltLen outLen keyLen kcLen κ C i sid uid g hinv)
      (fun a g' hm => ⟨⟨ghostStep_serverSession_inv _ _ _ _ _ _ _ _ _ _ hinv a g' hm,
        ghostStep_preserves_ghostKeyLenInv _ _ _ _ _ _ _ _ hkl a g' hm⟩, by
        dsimp only [ghostStep] at hm
        repeat' split at hm
        all_goals supp_cases hm
        all_goals exact hgood⟩) ih
  | clientSession sid uid pw =>
    refine simulation_untilBad_step_exact
      (g2Relate_comm_clientSession saltLen outLen keyLen kcLen κ C i sid uid pw g hinv)
      (fun a g' hm => ⟨⟨ghostStep_clientSession_inv _ _ _ _ _ _ _ _ _ _ _ hinv a g' hm,
        ghostStep_preserves_ghostKeyLenInv _ _ _ _ _ _ _ _ hkl a g' hm⟩, by
        dsimp only [ghostStep] at hm
        repeat' split at hm
        all_goals supp_cases hm
        all_goals exact hgood⟩) ih
  | poll sid =>
    refine g2Relate_step_inl_noop hinv hkl hgood ih
      ((g.e.fSessions (.mk i sid)).bind APAKESessionRecord.outcome) (by simp [ghostStep, hi])
      fun _ _ => ?_
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [midStep, midStepParty, buildMidState, hi, ↓reduceIte]
      cases hfs : g.e.fSessions (PAKESessionKey.mk 0 sid) with
      | none => cases g.e.simServers sid <;> simp
      | some rec =>
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hinv.fSvr sid rec hfs)
        simp [hsv]
    · simp only [midStep, midStepParty, buildMidState, hi, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte]
      cases hfs : g.e.fSessions (.mk 1 sid) with
      | none => simp
      | some rec => cases hsc : g.e.simClients sid with
        | none => simp [((hinv.fCl sid rec hfs).2.2 hsc).2]
        | some _ => simp

/-! ### 2. Unified outer-network commutation -/

/-- Exact commutation between `ghostStep` and `midStep false` for every outer-network query. -/
theorem g2Relate_comm_outer (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (g : GhostState) (hinv : GhostInv C g) (hkl : GhostKeyLenInv keyLen κ g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq)))) := by
  have hnoop {nq' r}
      (hm : ∀ roFn extras, midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq')))
        (buildMidState C g roFn extras) = PMF.pure (r, buildMidState C g roFn extras)) :=
    g2Relate_comm_det outLen keyLen kcLen κ C g g r _ rfl rfl fun ro _ ex _ => hm ro ex
  cases nq with
  | readPwdFile uid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [ghostStep, h0, ↓reduceIte] <;> refine hnoop fun ro ex => ?_
    · simp [midStep, midStepOuterNet, h0, buildMidState_files_of_mem C g h0 ro ex uid]
    · simp [midStep, midStepOuterNet, h0]
  | readServerSalt sid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [ghostStep, h0, ↓reduceIte] <;> refine hnoop fun _ _ => ?_
    · simp [midStep, midStepOuterNet, h0]
    · simp only [midStep, midStepOuterNet, buildMidState, h0, ↓reduceIte]
      cases g.e.simServers sid <;> rfl
  | deliverSalt sid salt => exact g2Relate_comm_deliverSalt _ _ _ _ _ _ _ _ _ hinv
  | readServerConfirm sid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [ghostStep, h0, ↓reduceIte] <;> refine hnoop fun _ _ => ?_
    · simp [midStep, midStepOuterNet, h0]
    · simp only [midStep, midStepOuterNet, buildMidState, h0, ↓reduceIte]
      rcases g.e.simServers sid with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;> try rfl
      all_goals by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]
  | readClientConfirm sid =>
    by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [ghostStep, h1, ↓reduceIte] <;> refine hnoop fun _ _ => ?_
    · simp [midStep, midStepOuterNet, h1]
    · simp only [midStep, midStepOuterNet, buildMidState, h1, ↓reduceIte]
      cases hsc : g.e.simClients sid with
      | none => cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> rfl
      | some cl =>
        obtain ⟨_, ⟨_, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
        simp only [hfs1, Option.map_some, Option.bind_some, Option.isSome_some, ↓reduceIte]
        rcases cl with ⟨_, _, _ | _ | _, _ | _, _⟩ <;> try rfl
        all_goals by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]
  | deliverServerConfirm sid tagS =>
    exact g2Relate_comm_deliverServerConfirm _ _ _ _ _ _ _ _ _ hinv hkl
  | deliverClientConfirm sid tagC =>
    exact g2Relate_comm_deliverClientConfirm _ _ _ _ _ _ _ _ _ hinv hkl

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
