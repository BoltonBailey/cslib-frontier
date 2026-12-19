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

private theorem ghostStep_pure_inv {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2} {x : APAKEInput} {g : GhostState}
    (hinv : GhostInv C g) (hgood : g.saltBad = false)
    (r : PAKEtoAPAKELocalExecSpec (.inl (i, x)))
    (h : ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g = PMF.pure (r, g)) :
    ∀ a g', (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).support →
      GhostInv C g' ∧ g'.saltBad = false := fun _ _ hm =>
  (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (h ▸ hm))).2 ▸ ⟨hinv, hgood⟩

/-- Simulation-until-`saltBad` step bound for every party-input query `(.inl (i, x))`. -/
theorem g2Relate_step_inl {α : Type} (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (g : GhostState) (hinv : GhostInv C g) (hgood : g.saltBad = false)
    (cont : PAKEtoAPAKELocalExecSpec (.inl (i, x)) →
      ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    (ih : ∀ a g', GhostInv C g' → g'.saltBad = false →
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
  · refine simulation_untilBad_step_exact ?_
      (ghostStep_pure_inv hinv hgood none (by simp [ghostStep, hi])) ih
    simpa [ghostStep, hi] using g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl
      fun _ _ _ _ => by simp [midStep, midStepParty, hi]
  · cases x with
    | storePwdFile uid pw =>
      cases hgf : g.e.files uid with
      | some _ =>
        refine simulation_untilBad_step_exact ?_
          (ghostStep_pure_inv hinv hgood none (by simp [ghostStep, hi, hgf])) ih
        simpa [ghostStep, hi, hgf] using g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl
          rfl fun _ _ _ _ => by simp [midStep, midStepParty, buildMidState, hi, hgf]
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
              exact ⟨ghostStep_storePwdFile_inv saltLen outLen keyLen kcLen κ C i uid pw g hinv
                a g' (by simpa only [ghostStep, hi, ↓reduceIte, hgf,
                  PMF.mem_support_bind_iff] using ⟨salt, hsalt, hm'⟩) hg'b, hg'b⟩) ih
    | compromiseFile uid =>
      refine simulation_untilBad_step_exact ?_
        (ghostStep_pure_inv hinv hgood none (by simp [ghostStep, hi])) ih
      simpa [ghostStep, hi] using g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepParty, hi]
    | serverSession sid uid =>
      refine simulation_untilBad_step_exact
        (g2Relate_comm_serverSession saltLen outLen keyLen kcLen κ C i sid uid g hinv)
        (fun a g' hm => ⟨ghostStep_serverSession_inv saltLen outLen keyLen kcLen κ C i sid uid g
          hinv a g' hm, by
            rcases eq_or_ne i 0 with rfl | hi0
            · cases hf : g.e.files uid <;> cases hfs : g.e.fSessions (.mk 0 sid) <;>
                · supp_cases hm [ghostStep, hi, hf, hfs]
                  exact hgood
            · supp_cases hm [ghostStep, hi, hi0]
              exact hgood⟩) ih
    | clientSession sid uid pw =>
      refine simulation_untilBad_step_exact
        (g2Relate_comm_clientSession saltLen outLen keyLen kcLen κ C i sid uid pw g hinv)
        (fun a g' hm => ⟨ghostStep_clientSession_inv saltLen outLen keyLen kcLen κ C i sid uid pw g
          hinv a g' hm, by
            rcases eq_or_ne i 1 with rfl | hi1
            · cases hfs : g.e.fSessions (.mk 1 sid) <;>
                · supp_cases hm [ghostStep, hi, hfs]
                  exact hgood
            · supp_cases hm [ghostStep, hi, hi1]
              exact hgood⟩) ih
    | poll sid =>
      refine simulation_untilBad_step_exact ?_
        (ghostStep_pure_inv hinv hgood ((g.e.fSessions (.mk i sid)).bind APAKESessionRecord.outcome)
          (by simp [ghostStep, hi])) ih
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa [ghostStep, hi] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
          fun _ _ _ _ => by
            simp only [midStep, midStepParty, buildMidState, hi, ↓reduceIte]
            cases hfs : g.e.fSessions (PAKESessionKey.mk 0 sid) with
            | none => cases g.e.simServers sid <;> simp
            | some rec =>
              obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hinv.fSvr sid rec hfs)
              simp [hsv]
      · simpa [ghostStep, hi] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
          fun _ _ _ _ => by
            simp only [midStep, midStepParty, buildMidState, hi, show (1 : Fin 2) ≠ 0 by decide,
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
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq)))) := by
  cases nq with
  | readPwdFile uid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun roFn _ extras _ => by
          simp [midStep, midStepOuterNet, h0, buildMidState_files_of_mem C g h0 roFn extras uid]
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, h0]
  | readServerSalt sid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, h0]
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by
          dsimp only [midStep, midStepOuterNet, buildMidState]
          simp only [h0, ↓reduceIte]
          cases g.e.simServers sid <;> rfl
  | deliverSalt sid salt =>
    exact g2Relate_comm_deliverSalt saltLen outLen keyLen kcLen κ C sid salt g hinv
  | readServerConfirm sid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, h0]
    · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by
          dsimp only [midStep, midStepOuterNet, buildMidState]
          simp only [h0, ↓reduceIte]
          cases g.e.simServers sid with
          | none => rfl
          | some sv =>
            simp only [Option.map_some, Option.bind_some]
            cases sv.pakeBundle with
            | none => rfl
            | some _ =>
              cases sv.pakeStatus with
              | compromised => rfl
              | interrupted | fresh => by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]
  | readClientConfirm sid =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa [ghostStep, h1] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, h1]
    · simpa [ghostStep, h1] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by
          dsimp only [midStep, midStepOuterNet, buildMidState]
          simp only [h1, ↓reduceIte]
          cases hsc : g.e.simClients sid with
          | none => cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> rfl
          | some cl =>
            obtain ⟨_, ⟨_, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
            simp only [hfs1, Option.map_some, Option.bind_some, Option.isSome_some, ↓reduceIte]
            cases cl.pakeBundle with
            | none => rfl
            | some _ =>
              cases cl.pakeStatus with
              | compromised => rfl
              | interrupted | fresh => by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]
  | deliverServerConfirm sid tagS =>
    exact g2Relate_comm_deliverServerConfirm saltLen outLen keyLen kcLen κ C sid tagS g hinv
  | deliverClientConfirm sid tagC =>
    exact g2Relate_comm_deliverClientConfirm saltLen outLen keyLen kcLen κ C sid tagC g hinv

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
