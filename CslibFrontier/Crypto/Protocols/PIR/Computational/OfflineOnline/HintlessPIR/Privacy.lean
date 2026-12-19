/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol

import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.WordCodecs
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Zero-Hint HintlessPIR `OfflineOnlineCPIR`: Concrete and Asymptotic Adaptive Privacy

Establishes concrete (`2 * Q`-term `ModuleLWE.advantage + LWE.advantage`) and asymptotic uniform
strict-PPT multi-query adaptive privacy (`IsMultiQueryCompPrivate`) for `hintlessPIROfflineOnline`
on a single shared public matrix `A` with zero circular-security assumptions (tracked under
`#12909`). Word-level codecs and approximate `ProbComp.sampleModNat` samplers are imported
privately from `OfflineOnline.HintlessPIR.WordCodecs`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessStepMLWEDist`,
  `hintlessStepLWEDist`: parameterized rank-1 Module-LWE and LWE single-slot hybrid distinguishers.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline_ideal_advantage_le`,
  `hintlessPIROfflineOnline_multiQueryAdvantage_le`: concrete adaptive `Q`-query bounds on the
  shared CRS `A` with zero circular-security assumption.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_hintlessPIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy `IsMultiQueryCompPrivate` from
  `DecisionLWE` and rank-1 `DecisionModuleLWE`.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Concrete Single-Slot Hybrid Distinguishers -/

/-- Parameterized Module-LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepMLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) : ProbComp Bool := do
  let A ← LWE.sampleMatrix c (n κ) (w κ)
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← LWE.sampleVector (n κ) (w κ)
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let q_t := serializeHintlessQueryFixed
    (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
    ⟨simplePIROnlineQuery B A s e idx_t.2,
      moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-- Parameterized LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) (ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin c → ZMod (2 ^ w κ)) : ProbComp Bool := do
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0) ++
    ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-! ### 2. Shared Single-Slot Hybrid Game Identities -/

private theorem eval_hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    (ProbComp.eval (OracleComp.replicateFin n
      (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe)))).map
        (fun e k t => (e k t : ZMod Q)) =
      hintlessRLWEErrorLaw n d Q η_rlwe := by
  rw [hintlessRLWEErrorLaw]
  conv_rhs =>
    simp only [hintlessRLWEPolyNoise, ← ProbComp.eval_map]
    rw [← ProbComp.eval_replicateFin, ProbComp.eval_replicateFin_map_coords]

private theorem hintlessPIROfflineOnline_stateless (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ : ℕ) :
    ∀ (crs : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).CRS κ)
      (cst0 : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin r × Fin c),
      let cst :=
        (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B crs
          idx)).map (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [hintlessPIROfflineOnline, hintlessQueryWordLaw, hintlessParams, pmf_norm]

private theorem hintlessQueryWordLaw_eq_moduleLWE {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    hintlessQueryWordLaw n w η m Q η_rlwe c B A idx = (do
      let s ← LWE.sampleVector n w
      let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
      let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m) → ZMod Q)
      let A_r ← ProbComp.uniform (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
      let e_r ← OracleComp.replicateFin n
        (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
      return serializeHintlessQueryFixed
        (P := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q })
        ⟨simplePIROnlineQuery B A s e idx.2,
          moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs)
            (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod Q))⟩) := by
  simp only [hintlessQueryWordLaw]
  congr 1 with s
  congr 1 with e
  congr 1 with s_r
  congr 1 with A_r
  congr 1 with e_r
  rw [← hintlessQuery_ctS_eq_moduleLWEPairOf
    { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
    A s (fun k => (s k).valMinAbs) e idx.2 s_r A_r e_r]
  rfl

section StepGames

variable {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
variable (strat :
    AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
variable (Adv :
    ServerView (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
variable (t : Fin numQueries)

private noncomputable def hintlessStepMidGame
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim ctSamp : ProbComp (List Bool)) : Game := ProbComp.eval do
  let A ← LWE.sampleMatrix c (n κ) (w κ)
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← LWE.sampleVector (n κ) (w κ)
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (simplePIROnlineQuery B A s e idx_t.2) ++ ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

private theorem eval_hintless_step_mlweReal {D : Fin r × Fin c → Fin (2 ^ B)}
    (sim : ProbComp (List Bool)) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
        Adv t false =
      ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) sim Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, ModuleLWE.realGame,
    ModuleLWE.eval_realExperiment, ← eval_hintlessRLWEErrorLaw, hintlessStepMLWEDist,
    Bool.false_eq_true, ↓reduceIte, pmf_norm, LWE.eval_sampleMatrix]
  pmf_swap
  rw [hintlessQueryWordLaw_eq_moduleLWE]
  simp only [pmf_norm, ProbComp.eval_uniform]
  pmf_swap

private theorem eval_hintlessStepMidGame_eq_mlweRandom
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) :
    hintlessStepMidGame strat Adv t qLawTail sim
        ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
          ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
            (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) =
      ModuleLWE.randomGame (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        qLawTail sim Adv t) := by
  rw [ModuleLWE.randomGame_eq]
  simp only [hintlessStepMidGame, hintlessStepMLWEDist, serializeHintlessQueryFixed,
    pmf_norm, ProbComp.eval_uniform]
  pmf_swap
  rename_i A hist s e
  have hu := congrArg (fun μ => μ.bind fun ctS =>
    (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat (qLawTail A)
      (t.val + 1) (numQueries - (t.val + 1)) (by omega)
      (Fin.snoc hist (LWE.serializeSecret (simplePIROnlineQuery B A s e
        (strat.choose t A [] [] hist).2) ++ serializeRLWECtVecFixed ctS)))).bind
      fun qs => ProbComp.eval (Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩))
    (moduleLWEPairToRLWECtVecOf_uniform_eq (d := 2 ^ m κ) (Q := Q κ) (w κ)
      (fun k => (s k).valMinAbs))
  rw [uniformRLWECtVecLaw, PMF.bind_map, PMF.bind_map] at hu
  exact hu.symm

private theorem eval_hintlessStepMidGame_eq_lweReal
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim ctSamp : ProbComp (List Bool)) :
    hintlessStepMidGame strat Adv t qLawTail sim ctSamp =
      LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim ctSamp Adv
          t) := by
  simp only [hintlessStepMidGame, LWE.realGame, LWE.eval_realExperiment, hintlessStepLWEDist,
    ← LWE.eval_errorVector_mod c (w κ) (η κ), LWE.eval_sampleMatrix, LWE.eval_sampleVector,
    simplePIROnlineQuery, pmf_norm]
  pmf_swap

private theorem eval_hintless_step_lweRandom {D : Fin r × Fin c → Fin (2 ^ B)}
    {qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool)}
    (ctSamp : ProbComp (List Bool)) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        qLawTail (fun _ => hintlessSimOf c (w κ) ctSamp) Adv t true =
      LWE.randomGame (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        qLawTail (hintlessSimOf c (w κ) ctSamp) ctSamp Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, LWE.randomGame,
    LWE.eval_randomExperiment, hintlessSimOf, hintlessStepLWEDist, ↓reduceIte, pmf_norm,
    LWE.eval_sampleMatrix, LWE.eval_sampleVector]
  symm
  pmf_swap with A hist
  conv_rhs =>
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addRight fun k =>
      if k = (strat.choose t A [] [] hist).2 then lweBlockScale (w κ) B else 0)]
  rfl

end StepGames

/-! ### 3. Concrete Two-Hybrid Adaptive `Q`-Query Privacy Bounds -/

/-- Concrete `2 * Q`-term ideal-view adaptive privacy bound for `hintlessPIROfflineOnline`
(zero circular security): bounds the distinguishing advantage against `idealMultiQueryView` by
`∑ t : Fin numQueries, (ModuleLWE.advantage ... + LWE.advantage ...)`. -/
theorem hintlessPIROfflineOnline_ideal_advantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    Game.advantage
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
          κ D numQueries strat)).bind fun v => ProbComp.eval (Adv v))
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
          κ D numQueries (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c))).bind
          fun v => ProbComp.eval (Adv v)) ≤
      ∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t)) := by
  refine (OfflineOnlineCPIR.multiQueryAdvantage_ideal_le_sum
    (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)).trans
    (Finset.sum_le_sum fun t _ => ?_)
  let ctSamp := (serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
    ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
      (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
  let mid := hintlessStepMidGame strat Adv t
    (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
    (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) ctSamp
  rw [eval_hintless_step_mlweReal, hintlessSimQueryWord, eval_hintless_step_lweRandom]
  game_trans [mid] using
    [by
      dsimp only [mid]
      rw [eval_hintlessStepMidGame_eq_mlweRandom],
     by
      dsimp only [mid]
      rw [eval_hintlessStepMidGame_eq_lweReal]]
  exact le_rfl

/-- Concrete `numQueries`-query adaptive privacy bound for `hintlessPIROfflineOnline` (zero
circular security): bounds `multiQueryAdvantage` by the `2 * numQueries`-term
`ModuleLWE.advantage + LWE.advantage` sum for `strat₀` plus the corresponding sum for `strat₁`. -/
theorem hintlessPIROfflineOnline_multiQueryAdvantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat₀ strat₁ :
      AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryAdvantage κ D numQueries
        strat₀ strat₁ Adv ≤
      (∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat₀
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat₀
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t))) +
      (∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat₁
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat₁
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t))) := by
  unfold OfflineOnlineCPIR.multiQueryAdvantage
  refine (Game.advantage_triangle _
    ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
      κ D numQueries (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c))).bind
      fun v => ProbComp.eval (Adv v)) _).trans
    (add_le_add
      (hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₀ Adv)
      ?_)
  rw [Game.advantage_comm]
  exact hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₁ Adv

/-! ### 4. Asymptotic Uniform Strict-PPT Multi-Query Adaptive Privacy -/

private structure HintlessPPTHyps (n w η m Q η_rlwe : ℕ → ℕ) : Prop where
  hn : ComputableInPolyTime n encUnary encUnary
  hw : ComputableInPolyTime w encUnary encUnary
  hη : ComputableInPolyTime η encUnary encUnary
  hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary
  hQ : ComputableInPolyTime Q encUnary encNat
  hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary

section AsymptoticStep

variable {n w η m Q η_rlwe : ℕ → ℕ} {r c B numQueries : ℕ}

private noncomputable def hintlessStepRunWord
    (n w η m Q η_rlwe : ℕ → ℕ) (r c B numQueries : ℕ)
    (fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (ctSamp : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (κ : ℕ) (matWord auxWord : List Bool) : ProbComp Bool := do
  let crsWord := extractSimplePIRCRSWord c (n κ) (w κ) matWord
  let hist ← OracleComp.replicate t.val
    (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)
  let idx_t := fs t (κ, crsWord, [], [], hist)
  let qVecWord := extractSimplePIRQueryWord c (n κ) (w κ) B (gridColVal idx_t) matWord
  let ctSWord ← ctSamp κ matWord auxWord
  let tailFs := List.ofFn fun u : Fin (numQueries - (t.val + 1)) =>
    fs ⟨t.val + 1 + u.val, by omega⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffixList
    (hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    tailFs κ crsWord [] [] (hist ++ [qVecWord ++ ctSWord])
  Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], [], qs))

private theorem isPPTOn_hintlessStepRunWord (encIdx : Fin r × Fin c ↪ List Bool)
    (hp : HintlessPPTHyps n w η m Q η_rlwe)
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin numQueries) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv)
    {ctSamp : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hct : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => ctSamp p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun p => hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv ctSamp
        p.1 p.2.1 p.2.2) := by
  have hsim := isPPT_hintlessSimQueryWordSamp c hp.hn hp.hw hp.hd hp.hQ
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    (isPPT_hintlessQueryWordSamp encIdx hp.hn hp.hw hp.hη hp.hd hp.hQ hp.hη_rlwe)
    (List.ofFn fun u : Fin (numQueries - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
    fun f hf => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _
  have hft := hfs t
  have _ := hp.hn
  have _ := hp.hw
  unfold OfflineOnlineCPIR.encAdaptiveInput at hft htail
  realize_ppt [hintlessStepRunWord, OfflineOnlineCPIR.encServerViewWords]

private theorem eval_hintlessStepRunWord_eq [∀ κ, NeZero (Q κ)] {κ : ℕ}
    {strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries}
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (b : Fin c → ZMod (2 ^ w κ))
    (auxWord : List Bool) (ctSamp : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (ctLaw : ProbComp (List Bool))
    (hct : ProbComp.eval (ctSamp κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) auxWord) =
      ProbComp.eval ctLaw) :
    ProbComp.eval (hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv ctSamp κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) auxWord) =
      ProbComp.eval (do
        let hist ← OfflineOnlineCPIR.runIdealLoop
          (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) t.val
        let idx_t := strat.choose t A [] [] hist
        let ctW ← ctLaw
        let q_t := LWE.serializeSecret
          (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0) ++ ctW
        let qs ← OfflineOnlineCPIR.runStatelessSuffix
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
          (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ A)
          (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
        Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (Q := numQueries)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ))
          ⟨A, [], [], fun k => qs (Fin.cast (Nat.add_sub_of_le (Nat.succ_le_of_lt t.isLt)).symm
            k)⟩)) := by
  have hQeq : t.val + 1 + (numQueries - (t.val + 1)) = numQueries := by omega
  simp only [hintlessStepRunWord, gridColVal, extractSimplePIRCRSWord_eq, pmf_norm, hct,
    OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop_of_eq
      (eval_hintlessSimQueryWordSamp_eq (n κ) (w κ) (m κ) (Q κ) c κ)]
  refine congrArg (ProbComp.eval _).bind (funext fun hist =>
    congrArg (ProbComp.eval _).bind (funext fun ctSWord => ?_))
  have hsnoc : List.ofFn hist ++
      [extractSimplePIRQueryWord c (n κ) (w κ) B
          (fs t (κ, Cslib.Matrix.toBinary A, [], [], List.ofFn hist)).2.val
          (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) ++ ctSWord] =
      List.ofFn (Fin.snoc hist (LWE.serializeSecret
        (b + fun k => if k = (strat.choose t A [] [] hist).2 then lweBlockScale (w κ) B else 0) ++
        ctSWord)) := by
    rw [hfs t A [] [] hist, extractSimplePIRQueryWord_eq, List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsnoc, OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn_cast
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (crs := A)
    (crsWord := Cslib.Matrix.toBinary A) (hintWire := [])
    (fun i => eval_hintlessQueryWordSamp_eq A i) (fun k h => hfs k A [] [] h)
    (t.val + 1) (numQueries - (t.val + 1)) hQeq _, PMF.bind_map]
  rfl

/-- Direct efficiency witness for `hintlessStepMLWEDist`. -/
private theorem isPPT_hintlessStepMLWEDist [∀ κ, NeZero (Q κ)]
    (encIdx : Fin r × Fin c ↪ List Bool) (hp : HintlessPPTHyps n w η m Q η_rlwe)
    (strat : ∀ κ, AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    ModuleLWE.Distinguisher.IsPPT (m := n) (d := fun _ => 1) (n := fun κ => 2 ^ m κ) (q := Q)
      (fun κ A_r b_r => hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ)
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t A_r b_r) := by
  choose fs hfs_pt hfs_eq using hstrat
  let ctOf (κ : ℕ) (_ aux : List Bool) : ProbComp (List Bool) := pure
    (let pair := (Decoder.pair Decoder.bits Decoder.bits).decode aux
     extractCenteredRLWECtVecFixed (n κ) (2 ^ m κ) (w κ) (Q κ) pair.1 pair.2)
  let wordD : Crypto.Distinguisher := fun κ sw => do
    let keys ← LWE.keyGenSerialized (n κ) c (w κ) (η κ)
    hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv ctOf κ keys.1
      (encProd encBits encBits (keys.2, sw))
  have hkeys : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => LWE.keyGenSerialized (n p.1) c (w p.1) (η p.1)) :=
    LWE.isPPTOn_keyGenSerialized (hp.hn.comp (.fst _ _)) (.const c) (hp.hw.comp (.fst _ _))
      (hp.hη.comp (.fst _ _))
  have hrun := isPPTOn_hintlessStepRunWord (B := B) encIdx hp hfs_pt t hAdv (ctSamp := ctOf) (by
    have _ := hp.hn
    have _ := hp.hw
    have _ := hp.hd
    have _ := hp.hQ
    realize_ppt [ctOf])
  have hwordD : IsPPT encBool wordD := by realize_ppt [wordD]
  have hW : ModuleLWE.Distinguisher.IsPPT (m := n) (d := fun _ => 1) (n := fun κ => 2 ^ m κ)
      (q := Q) (fun κ A_r b_r => wordD κ (ModuleLWE.encodeSample (A_r, b_r))) :=
    hwordD.on.preprocess (prepare := ModuleLWE.Input.words)
      (ComputableInPolyTime.of_eq fun _ => rfl)
  refine hW.congr fun x => ?_
  have hbody (A : _root_.Matrix (Fin c) (Fin (n x.secParam)) (ZMod (2 ^ w x.secParam)))
      (s : Fin (n x.secParam) → ZMod (2 ^ w x.secParam)) (e : Fin c → ℤ) :=
    eval_hintlessStepRunWord_eq (fun k => hfs_eq k x.secParam) t Adv A
      (A *ᵥ s + fun k => (e k : ZMod (2 ^ w x.secParam)))
      (encProd encBits encBits
        (LWE.serializeSecret s, ModuleLWE.encodeSample (x.matrix, x.target)))
      ctOf (pure (serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf (w x.secParam)
        (fun k => (s k).valMinAbs) (x.matrix, x.target))))
      (by simp only [ctOf, Decoder.decode_enc, extractCenteredRLWECtVecFixed_encodeSample])
  simp only [wordD, LWE.eval_keyGenSerialized, LWE.keyGen, LWE.eval_sampleKeyInputs,
    LWE.serializePublicMatrix, LWE.publicMatrixInt, LWE.publicMatrix_eq_augmentedMatrix, pmf_norm,
    hbody]
  unfold hintlessStepMLWEDist
  simp only [LWE.eval_sampleMatrix, LWE.eval_sampleVector, pmf_norm]
  pmf_swap

/-- Direct efficiency witness for `hintlessStepLWEDist`. -/
private theorem isPPT_hintlessStepLWEDist [∀ κ, NeZero (Q κ)]
    (encIdx : Fin r × Fin c ↪ List Bool) (hp : HintlessPPTHyps n w η m Q η_rlwe)
    (strat : ∀ κ, AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ A b => hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ)
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t A b) := by
  choose fs hfs_pt hfs_eq using hstrat
  let ctSamp (κ : ℕ) (_ _ : List Bool) := sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ
  let wordD : Crypto.Distinguisher := fun κ matWord =>
    hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv ctSamp κ matWord []
  have hct : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => ctSamp p.1 p.2.1 p.2.2) :=
    (isPPTOn_sampleApproxRLWECtVecFixed hp.hn hp.hd hp.hQ).preprocess (.fst _ _)
  have hrun := isPPTOn_hintlessStepRunWord (B := B) encIdx hp hfs_pt t hAdv hct
  have hwordD : IsPPT encBool wordD := by realize_ppt [wordD]
  have hW : LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ A b => wordD κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) :=
    hwordD.on.preprocess (prepare := LWE.Input.words) (ComputableInPolyTime.of_eq fun _ => rfl)
  exact hW.congr fun x =>
    eval_hintlessStepRunWord_eq (fun k => hfs_eq k x.secParam) t Adv x.matrix x.target [] _ _ rfl

private theorem hintlessStep_approx_advantage_le [∀ κ, NeZero (Q κ)] {κ : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    let sim := hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ
    let aqL := hintlessApproxQueryWordLaw (r := r) (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ
    let eps1 : ℝ≥0 :=
      (((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ
    let eps2 : ℝ≥0 := (((2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)
    Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
          Adv t false)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
          Adv t true) ≤
      eps1 +
        ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim Adv t) +
        eps2 +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim
            (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ) Adv t) +
        eps1 := by
  intro sim aqL eps1 eps2
  have htail (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (hist : Fin (t.val + 1) → List Bool) :=
    (OfflineOnlineCPIR.closeTo_runStatelessSuffix_approx A [] [] strat
      (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B A) (aqL A)
      (fun i => closeTo_hintlessQueryWordLaw_approx _ _ _ _ _ _ _ _ _ A i)
      (t.val + 1) (numQueries - (t.val + 1)) (by omega) hist).mono
      (show _ ≤ (eps1 : ℝ≥0∞) by
        dsimp only [eps1]
        push_cast [Nat.cast_mul, mul_div_assoc]
        exact le_rfl)
  let mlweD := hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim Adv t
  let lweD := hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim
    (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ) Adv t
  let g (b : Bool) := (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D
    numQueries strat (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
    (fun _ => sim) Adv t b
  let g1 := ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ)) mlweD
  let g2 := ModuleLWE.randomGame mlweD
  let g3 := LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
    (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) lweD
  let g4 := LWE.randomGame lweD
  have hb1 : Game.advantage (g false) g1 ≤ eps1 := by
    rw [show g false = _ from eval_hintless_step_mlweReal strat Adv t sim]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [g1, mlweD, ModuleLWE.realGame, ModuleLWE.eval_realExperiment, hintlessStepMLWEDist,
      pmf_norm]
    peel_binds _ _ _ A _ _ _
    exact (htail A _).bind_left _
  have hb2 : Game.advantage g2 g3 ≤ eps2 := by
    dsimp only [g2, g3, mlweD, lweD]
    rw [← eval_hintlessStepMidGame_eq_mlweRandom, ← eval_hintlessStepMidGame_eq_lweReal]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [hintlessStepMidGame, ProbComp.eval_bind]
    peel_binds _ _ _ _
    simpa only [uniformRLWECtVecLaw, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp] using
      (closeTo_exact_approxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ).bind_left _
  have hb3 : Game.advantage g4 (g true) ≤ eps1 := by
    rw [show g4 = (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries
        strat aqL (fun _ => sim) Adv t true from
      (eval_hintless_step_lweRandom (D := D) strat Adv t
        (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ)).symm]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [g, OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, ↓reduceIte, pmf_norm,
      ProbComp.eval_pure]
    peel_binds A _ _
    exact (htail A _).symm.bind_left _
  game_trans [g1, g2, g3, g4] using [hb1, le_rfl, hb2, le_rfl, hb3]
  exact le_rfl

end AsymptoticStep

/-- **Asymptotic uniform strict-PPT multi-query adaptive privacy of `hintlessPIROfflineOnline`**:
under `DecisionLWE` with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, rank-1
`DecisionModuleLWE` with centered-binomial error `hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)`,
and zero circular-security assumptions, `hintlessPIROfflineOnline` satisfies
`IsMultiQueryCompPrivate` for every fixed `(r, c, B)`, database `D`, query count `numQueries`, and
index encoding `encIdx`. -/
theorem isMultiQueryCompPrivate_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B : ℕ} (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q
      (fun κ => hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    (D : Fin r × Fin c → Fin (2 ^ B)) (numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsMultiQueryCompPrivate
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx D numQueries := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  let encCRS (κ : ℕ) := Cslib.Matrix.encBinary c (n κ) (w κ)
  let P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B
  let AdvV (κ : ℕ) (v : ServerView P κ numQueries) :=
    Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView (P := P) encCRS v)
  let hp : HintlessPPTHyps n w η m Q η_rlwe := ⟨hn, hw, hη, hd, hQ, hη_rlwe⟩
  have hsum (strat : ∀ κ, AdaptiveQueryStrategy P κ numQueries)
      (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime encCRS encIdx strat) :
      Negligible (fun κ => ∑ t : Fin numQueries, Game.advantage
        (P.hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t false)
        (P.hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t true)) := by
    rw [← Finset.sum_fn]
    refine Negligible.sum Finset.univ fun t _ => ?_
    have hHop1 : Negligible (fun κ => ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ)
          (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
          (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t)) :=
      ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hMLWE) _
        (isPPT_hintlessStepMLWEDist encIdx hp strat hstrat t Adv hAdv)
    have hHop2 : Negligible (fun κ => LWE.advantage
        (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ)
          (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
          (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
          (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ) (AdvV κ) t)) :=
      hLWE _ (isPPT_hintlessStepLWEDist encIdx hp strat hstrat t Adv hAdv)
    have hbound (κ : ℕ) := hintlessStep_approx_advantage_le (D := D) (strat κ) (AdvV κ) t
    dsimp only at hbound
    negligible using hbound
  refine negligible_of_le ((hsum strat₀ h0).add (hsum strat₁ h1)) fun κ => ?_
  dsimp only
  have hbind (st : AdaptiveQueryStrategy P κ numQueries) : distinguishingGame
      ((ProbComp.eval (P.multiQueryServerView κ D numQueries st)).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ) =
      (ProbComp.eval (P.multiQueryServerView κ D numQueries st)).bind
        fun v => ProbComp.eval (AdvV κ v) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    rfl
  rw [hbind (strat₀ κ), hbind (strat₁ κ)]
  exact OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
    (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)

end Cslib.Crypto.Protocols.PIR.Computational
