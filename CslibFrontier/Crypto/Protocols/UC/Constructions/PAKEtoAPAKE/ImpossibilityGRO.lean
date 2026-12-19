/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityBase
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# GUC Global-RO (`UC.gRO`) Impossibility for Salted-Hash `PAKE-to-aPAKE`

This module instantiates the parametric global offline-check framework (`ImpossibilityBase`) with
the non-programmable bitstring global random oracle `UC.gRO` to prove that `pakeToApakeGROProtocol`
does not GUC-realize unmodified `fapakeUniform`.

Under static server corruption `C = {0}`, the `4`-call environment `groOfflineCheckEnv` accepts the
real protocol with probability `1`, whereas every `pS`-bounded ideal simulator passes with
probability at most `pS.eval κ / 2 ^ κ + 1 / 2 ^ (outLen κ)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.groOfflineCheckEnv`: `4`-call global environment separating
  `pakeToApakeGROProtocol` from `fapakeUniform` under `UC.gRO`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_pakeToApakeGRO_offlineCheck`: real-world
  acceptance probability is `1`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_fapake_gro_offlineCheck_le`: ideal-world
  acceptance probability is at most `pS.eval κ / 2 ^ κ + 1 / 2 ^ (outLen κ)`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.gAdvantage_pakeToApakeGRO_offlineCheck_ge`: quantitative
  lower bound on `gAdvantage`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_gRealizes_pakeToApakeGRO`: `¬ GRealizes` whenever
  `∀ᶠ κ, 1 ≤ outLen κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-- `4`-call global environment separating `pakeToApakeGROProtocol` from `fapakeUniform` under
`UC.gRO`. -/
abbrev groOfflineCheckEnv :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (netSpec (List Bool) (List Bool)) :=
  globalOfflineCheckEnv PAKEtoAPAKEHashQuery.encode (fun _ => id)

/-- Real-world execution of `groOfflineCheckEnv` against `(pakeToApakeGROProtocol, gDummyAdversary)`
on `C = {0}` outputs `true` with probability `1`. -/
theorem eval_globalExec_pakeToApakeGRO_offlineCheck
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
      (gDummyAdversary 2 _ _ _) {0} groOfflineCheckEnv κ z).eval = PMF.pure true := by
  dsimp only [pakeToApakeGROProtocol, pakeToApakeGROHybrid, groOfflineCheckEnv]
  refine eval_globalExec_pakeToApakeGlobal_offlineCheck (gRO outLen) true saltLen keyLen kcLen
    PAKEtoAPAKEHashQuery.encode PAKEtoAPAKEHashQuery.encode (fun _ => id) (fun _ => id)
    (fun _ q => ProbOracleComp.query
      (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ netSpec (List Bool) (List Bool))
      (.inr q.encode)) (fun q => (id_map _).symm)
    κ z ([] : List (List Bool × List Bool)) rfl fun q => ?_
  rw [closeEval_gRO_handle]
  have h1 : memoize (fun _ => BitString.uniformList (outLen κ)) q.encode [] =
      (BitString.uniformList (outLen κ)).map fun rw => (rw, [(q.encode, rw)]) := by
    simp only [memoize, List.lookup_nil, PMF.map]
    rfl
  erw [h1, PMF.bind_map]
  refine (congrArg ((BitString.uniformList (outLen κ)).bind ·) (funext fun rw => ?_)).trans
    (PMF.bind_const _ _)
  erw [Function.comp_apply, closeEval_gRO_handle]
  simp only [memoize, List.lookup_cons, beq_self_eq_true]
  exact (PMF.pure_map _ _).trans (by simp)

/-- Ideal-world upper bound for `groOfflineCheckEnv`: against `(fapakeUniform, UC.gRO)`, every
`pS`-bounded simulator passes the offline check with probability at most
`pS.eval κ / 2 ^ κ + 1 / 2 ^ (outLen κ)`. -/
theorem eval_globalExec_fapake_gro_offlineCheck_le
    (outLen keyLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (netSpec (List Bool) (List Bool)))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S {0}
      groOfflineCheckEnv κ z).eval true ≤
      (((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + (1 : ℝ≥0∞) / 2 ^ (outLen κ) := by
  classical
  let queryPw : List Bool → Option (List Bool) :=
    Function.extend PAKEtoAPAKEHashQuery.encode (fun q => some q.pw) (fun _ => none)
  refine eval_globalExec_fapake_global_offlineCheck_le (gRO outLen) keyLen
    PAKEtoAPAKEHashQuery.encode (fun _ => id) queryPw S hS κ z ([] : List (List Bool × List Bool))
    rfl (fun cache ws => ∀ q : PAKEtoAPAKEHashQuery, q.pw ∉ ws → cache.lookup q.encode = none)
    (fun _ _ => rfl) (fun gq cache ws r cache' hInv hm => ?_)
    (fun cache ws w hInv q hnot => hInv q (fun hm => hnot (List.mem_cons_of_mem w hm)))
    ((1 : ℝ≥0∞) / 2 ^ (outLen κ)) (fun cache ws pw salt rw hInv hpw => ?_)
  · intro q hnot
    have hne : gq ≠ q.encode := by
      intro heq
      subst heq
      have hq : queryPw q.encode = some q.pw :=
        PAKEtoAPAKEHashQuery.encode_injective.extend_apply _ _ q
      rw [hq] at hnot
      exact hnot List.mem_cons_self
    have hnotw : q.pw ∉ ws := by
      cases hq : queryPw gq with
      | none => simpa [hq] using hnot
      | some x =>
        rw [hq] at hnot
        exact fun hm => hnot (List.mem_cons_of_mem x hm)
    have hceq := closeEval_gRO_handle outLen κ gq cache
    erw [hceq, RandomOracle.mem_support_memoize_iff] at hm
    rcases hm with ⟨_, hcEq⟩ | ⟨_, _, hcEq⟩
    · dsimp only at hcEq
      rw [hcEq]
      exact hInv q hnotw
    · dsimp only at hcEq
      erw [hcEq, List.lookup_cons, beq_false_of_ne (Ne.symm hne)]
      exact hInv q hnotw
  · dsimp only
    have hnone := hInv { uid := ⟨[]⟩, salt := salt, pw := pw } hpw
    have hg : Machine.closeEval (((gRO outLen κ).handle
        ({ uid := ⟨[]⟩, salt := salt, pw := pw } : PAKEtoAPAKEHashQuery).encode).run
        (cache : List (List Bool × List Bool))) =
        memoize (fun _ => BitString.uniformList (outLen κ))
          ({ uid := ⟨[]⟩, salt := salt, pw := pw } : PAKEtoAPAKEHashQuery).encode cache :=
      closeEval_gRO_handle outLen κ _ cache
    change (PMF.map _ (Machine.closeEval (((gRO outLen κ).handle _).run
      (cache : List (List Bool × List Bool))))) true ≤ _
    rw [hg]
    simp only [memoize, hnone]
    erw [PMF.map_bind]
    refine (congrArg (fun p : PMF Bool => p true)
      (congrArg ((BitString.uniformList (outLen κ)).bind ·)
        (funext fun _ => PMF.pure_map _ _))).le.trans ?_
    change ((BitString.uniformList (outLen κ)).map fun v => decide (v = rw)) true ≤ _
    rw [Probability.PMF.map_decide_eq_apply_true]
    exact BitString.uniformList_apply_le (outLen κ) rw

/-- Quantitative lower bound on the `UC.gRO` distinguishing advantage of `groOfflineCheckEnv`:
`1 ≤ gAdvantage + pS.eval κ / 2 ^ κ + 1 / 2 ^ (outLen κ)`. -/
theorem gAdvantage_pakeToApakeGRO_offlineCheck_ge
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (netSpec (List Bool) (List Bool)))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      gAdvantage (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        groOfflineCheckEnv κ z +
      ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (outLen κ) :=
  gAdvantage_of_offlineCheck_le (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
    keyLen PAKEtoAPAKEHashQuery.encode (fun _ => id) S
    (eval_globalExec_pakeToApakeGRO_offlineCheck saltLen outLen keyLen kcLen κ z)
    (by
      have h := eval_globalExec_fapake_gro_offlineCheck_le outLen keyLen S hS κ z
      simpa only [ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ (outLen κ) ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using h)

/-- **GUC non-programmable `UC.gRO` impossibility:** whenever `outLen κ ≥ 1` eventually,
`pakeToApakeGROProtocol` does not GUC-realize `fapakeUniform` in the shared non-programmable
`UC.gRO` model. -/
theorem not_gRealizes_pakeToApakeGRO
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outLen κ) :
    ¬ GRealizes (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (fapakeUniform keyLen) :=
  not_gRealizes_of_offlineCheck_ge (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
    keyLen outLen PAKEtoAPAKEHashQuery.encode (fun _ => id) hout
    (fun S _ hS κ =>
      gAdvantage_pakeToApakeGRO_offlineCheck_ge saltLen outLen keyLen kcLen S hS κ [])

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
