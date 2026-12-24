/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityBase
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Authenticated GUC `G_oRO` Impossibility for Salted-Hash `PAKE-to-aPAKE`

This module instantiates the parametric global offline-check framework (`ImpossibilityBase`) with
the observable non-programmable global random oracle `goroSetup outBits`
(`ObservableRO.obsResource`) to prove that `pakeToApakeGOROProtocol` (typed over the authenticated
component view `GOROInsideSpec outBits := GlobalPort.Inside Set.univ (ObsReply Unit ...)`) does not
realize unmodified `fapakeUniform` for any `outBits ≥ 1` (and both choices of `allowEnvCompromise`):

* **Authenticated-origin impossibility (`not_authEmulatesWithin_pakeToApakeGORO`):** proves
  `¬ GlobalPort.AuthEmulatesWithin (goroSetup outBits) Position.party (pakeToApakeGOROProtocol ...)
  (fapakeUniform keyLen).toGlobalProtocol g ε` for every simulator overhead `g` and negligible error
  family `ε`. Both the distinguishing environment (`bindEnv (Prod.mk .environment)
  (goroOfflineCheckEnvAuth outBits)`, matching `AuthEmulatesWithin.application`) and the dummy
  adversary (`gDummyAdversary`, which makes zero direct `G_oRO` calls) respect authenticated caller
  stamps.
* **Stronger arbitrary-simulator non-negligibility
  (`not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck`):** holds even against arbitrary raw
  unstamped `PolyBounded` simulators `S` on `GOROSpec outBits` (including simulators calling
  `.observe` under `.component ⟨(), none⟩`, which `AuthEmulatesWithin` forbids via
  `obsObserve_access`).
* **Raw-port corollary (`not_gRealizes_pakeToApakeGORO`):** retained for compatibility on
  `bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...)`; note that raw `GRealizes` leaves
  `A`, `S`, and `Z` unstamped on `GOROSpec outBits` (allowing raw environments/adversaries to forge
  honest-party or functionality stamps), so authenticated impossibility is carried by
  `not_authEmulatesWithin_pakeToApakeGORO` and
  `not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.goroOfflineCheckEnvAuth`: unstamped `4`-call environment
  over `ObsReply Unit (GOROVal outBits)`, compatible with `AuthEmulatesWithin.application`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.goroOfflineCheckEnv`: `.environment`-stamped `4`-call
  global environment `bindEnv (Prod.mk .environment) (goroOfflineCheckEnvAuth outBits)` separating
  `bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...)` from `fapakeUniform` under
  `goroSetup`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_pakeToApakeGORO_offlineCheck`: real-world
  acceptance probability is `1`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_fapake_goro_offlineCheck_le`: ideal-world
  acceptance probability is at most `pS.eval κ / 2 ^ κ + 1 / 2 ^ outBits`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.gAdvantage_pakeToApakeGORO_offlineCheck_ge`: quantitative
  lower bound on `gAdvantage`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck`:
  non-negligible advantage against every unstamped `PolyBounded` simulator `S` for the
  `.environment`-stamped witness environment.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_authEmulatesWithin_pakeToApakeGORO`: authenticated
  impossibility `¬ GlobalPort.AuthEmulatesWithin` for every negligible error family `ε` and
  `outBits ≥ 1`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_gRealizes_pakeToApakeGORO`: raw-port `¬ GRealizes`
  corollary on `bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...)` for every
  `outBits ≥ 1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open scoped NNReal ENNReal

/-- Unstamped `4`-call global environment issuing `.hash () q` on `ObsReply Unit (GOROVal outBits)`,
suitable for `GlobalPort.AuthEmulatesWithin.application`. -/
abbrev goroOfflineCheckEnvAuth (outBits : ℕ) :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (ObsReply Unit (GOROVal outBits)) :=
  globalOfflineCheckEnv (GSpec := ObsReply Unit (GOROVal outBits))
    (fun q => .hash () q) (fun _ => List.ofFn)

/-- `4`-call `.environment`-stamped global environment separating
`bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...)` from `fapakeUniform` under
`goroSetup outBits` (`ObservableRO.obsResource`), constructed via `bindEnv (Prod.mk .environment)`
from `goroOfflineCheckEnvAuth`. -/
abbrev goroOfflineCheckEnv (outBits : ℕ) :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec outBits) :=
  bindEnv (B := GOROSpec outBits) (Prod.mk .environment) (goroOfflineCheckEnvAuth outBits)

/-- `goroOfflineCheckEnv outBits` equals the direct `globalOfflineCheckEnv` issuing
`(.environment, .hash () q)`. -/
private theorem goroOfflineCheckEnv_eq (outBits : ℕ) :
    goroOfflineCheckEnv outBits =
      globalOfflineCheckEnv (GSpec := GOROSpec outBits)
        (fun q => (.environment, .hash () q)) (fun _ => List.ofFn) := by
  funext κ z
  simp only [goroOfflineCheckEnv, goroOfflineCheckEnvAuth, bindEnv, rename, globalOfflineCheckEnv,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query,
    onRight_inl]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun pw => ?_)
  refine congrArg (_ >>= ·) (funext fun _ => ?_)
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rcases r with _ | (nr | _)
  · simp [ProbOracleComp.simulate_pure]
  · rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;>
      simp [ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, onRight_inr]
  · simp [ProbOracleComp.simulate_pure]

/-- Real-world execution of `goroOfflineCheckEnv` against
`(bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...), gDummyAdversary)` on `C = {0}`
outputs `true` with probability `1`. -/
theorem eval_globalExec_pakeToApakeGORO_offlineCheck
    (outBits : ℕ) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (goroSetup outBits)
      (bindTarget (inside Set.univ)
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
      (gDummyAdversary 2 _ _ _) {0} (goroOfflineCheckEnv outBits) κ z).eval = PMF.pure true := by
  rw [bindTarget_inside_pakeToApakeGOROProtocol, goroOfflineCheckEnv_eq]
  refine eval_globalExec_pakeToApakeGlobal_offlineCheck (goroSetup outBits) allowEnvCompromise
    saltLen keyLen kcLen
    (fun q => (.component ⟨(), some 1⟩, .hash () q))
    (fun q => (.environment, .hash () q))
    (fun _ => List.ofFn) (fun _ => List.ofFn)
    (fun p q => List.ofFn <$> ProbOracleComp.query
      (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROSpec outBits)
      (.inr (.component ⟨(), some p⟩, .hash () q)))
    (fun _ => rfl) κ z (ObsState.empty : ObsState Unit (GOROVal outBits)) rfl fun q => ?_
  have h1 : Machine.closeEval (((goroSetup outBits κ).handle
      (.component ⟨(), some 1⟩, .hash () q)).run ObsState.empty) =
      (obsQuery (n := 2) (V := GOROVal outBits) crossSessionLog
        (.component ⟨(), some 1⟩) () q ObsState.empty).eval := by
    change Machine.closeEval (ProbOracleComp.sample
      (obsQuery (n := 2) (V := GOROVal outBits) crossSessionLog
        (.component ⟨(), some 1⟩) () q ObsState.empty)) = _
    exact Machine.closeEval_sample _
  rw [h1, obsQuery_miss (h := (rfl : (ObsState.empty : ObsState Unit (GOROVal outBits)).ro.cells
    () q = none)), ProbComp.eval_map]
  uc_norm
  drop_uniform with v
  let st1 : ObsState Unit (GOROVal outBits) :=
    { ro := ProgrammableRO.commit () [⟨q, v⟩]
        (ObsState.empty : ObsState Unit (GOROVal outBits)).ro,
      obsLog := if crossSessionLog
          (Caller.component { sid := (), party := some (1 : Fin 2) }) () = true
        then Function.update (ObsState.empty : ObsState Unit (GOROVal outBits)).obsLog ()
          (⟨q, v⟩ :: (ObsState.empty : ObsState Unit (GOROVal outBits)).obsLog ())
        else (ObsState.empty : ObsState Unit (GOROVal outBits)).obsLog }
  have h2 : Machine.closeEval (((goroSetup outBits κ).handle (.environment, .hash () q)).run st1) =
      (obsQuery (n := 2) (V := GOROVal outBits) crossSessionLog .environment () q st1).eval := by
    change Machine.closeEval (ProbOracleComp.sample
      (obsQuery (n := 2) (V := GOROVal outBits) crossSessionLog .environment () q st1)) = _
    exact Machine.closeEval_sample _
  have hhit : st1.ro.cells () q = some v := by
    simp [st1, ProgrammableRO.commit_cells, ProgrammableRO.patch_apply, List.dlookup]
  change PMF.map (fun y => decide (List.ofFn y.1 = List.ofFn v))
      (Machine.closeEval (((goroSetup outBits κ).handle (.environment, .hash () q)).run st1)) = _
  rw [h2, obsQuery_hit (h := hhit)]
  uc_norm
  simp

/-- Ideal-world upper bound for `goroOfflineCheckEnv`: against `(fapakeUniform, goroSetup)`, every
`pS`-bounded simulator passes the offline check with probability at most
`pS.eval κ / 2 ^ κ + 1 / 2 ^ outBits`. -/
theorem eval_globalExec_fapake_goro_offlineCheck_le
    (outBits : ℕ) (keyLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec outBits))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (GlobalExec (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol S {0}
      (goroOfflineCheckEnv outBits) κ z).eval true ≤
      (((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + (1 : ℝ≥0∞) / 2 ^ outBits := by
  rw [goroOfflineCheckEnv_eq]
  let queryPw : Caller (Position Unit 2) × ObsRequest Unit PAKEtoAPAKEHashQuery →
      Option (List Bool) :=
    fun gq => match gq.2 with | .hash () hq => some hq.pw | .observe => none
  refine eval_globalExec_fapake_global_offlineCheck_le (goroSetup outBits) keyLen
    (fun q => (.environment, .hash () q)) (fun _ => List.ofFn) queryPw S hS κ z
    (ObsState.empty : ObsState Unit (GOROVal outBits)) rfl
    (fun st ws => ∀ q : PAKEtoAPAKEHashQuery, q.pw ∉ ws → st.ro.cells () q = none)
    (fun _ _ => rfl) (fun gq st ws r st' hInv hm => ?_)
    (fun st ws w hInv q hnot => hInv q (fun hm => hnot (List.mem_cons_of_mem w hm)))
    ((1 : ℝ≥0∞) / 2 ^ outBits) (fun st ws pw salt rw hInv hpw => ?_)
  · rcases gq with ⟨c, req⟩
    cases req with
    | observe =>
      have hm' : (r, (st' : ObsState Unit (GOROVal outBits))) ∈
          (Machine.closeEval (pure (obsObserve c (st : ObsState Unit (GOROVal outBits)),
            (st : ObsState Unit (GOROVal outBits))))).support := hm
      rw [Machine.closeEval_pure] at hm'
      supp_cases hm'
      exact hInv
    | hash u hq =>
      cases u
      intro q hnot
      simp only [queryPw, List.mem_cons, not_or] at hnot
      have hne : q ≠ hq := fun he => hnot.1 (congrArg PAKEtoAPAKEHashQuery.pw he)
      change (r, st') ∈ (Machine.closeEval (ProbOracleComp.sample
        (obsQuery (n := 2) crossSessionLog c () hq st))).support at hm
      rw [Machine.closeEval_sample] at hm
      cases hcell : st.ro.cells () hq with
      | some w =>
        rw [obsQuery_hit (h := hcell), ProbComp.eval_pure] at hm
        supp_cases hm
        exact hInv q hnot.2
      | none =>
        rw [obsQuery_miss (h := hcell), ProbComp.eval_map] at hm
        supp_cases hm with ⟨w, _, rfl, rfl⟩
        simp only [ProgrammableRO.commit_cells, Function.update_self, ProgrammableRO.patch_apply,
          List.dlookup, hne.symm, ↓reduceDIte, Option.none_or]
        exact hInv q hnot.2
  · dsimp only
    have hnone := hInv { uid := ⟨[]⟩, salt := salt, pw := pw } hpw
    have h2 : Machine.closeEval (((goroSetup outBits κ).handle (.environment, .hash ()
        { uid := ⟨[]⟩, salt := salt, pw := pw })).run st) =
        (obsQuery (n := 2) crossSessionLog .environment ()
          { uid := ⟨[]⟩, salt := salt, pw := pw } st).eval :=
      Machine.closeEval_sample _
    uc_norm! [h2, obsQuery_miss (h := hnone), ProbComp.eval_map, ProbComp.eval_uniform]
    refine (Probability.PMF.uniformOfFintype_bind_pure_apply_true_le
      (E := fun v : Fin outBits → Bool => decide (List.ofFn v = rw)) fun v₁ hv₁ v₂ hv₂ =>
        List.ofFn_injective ((of_decide_eq_true hv₁).trans (of_decide_eq_true hv₂).symm)).trans_eq
      (by simp [one_div])

/-- Quantitative lower bound on the `goroSetup` (`ObservableRO.obsResource`) distinguishing
advantage of `goroOfflineCheckEnv`: `1 ≤ gAdvantage + pS.eval κ / 2 ^ κ + 1 / 2 ^ outBits`. -/
theorem gAdvantage_pakeToApakeGORO_offlineCheck_ge
    (outBits : ℕ) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec outBits))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      gAdvantage (goroSetup outBits)
        (bindTarget (inside Set.univ)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        (goroOfflineCheckEnv outBits) κ z +
      ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ outBits := by
  rw [goroOfflineCheckEnv_eq]
  exact gAdvantage_of_offlineCheck_le (goroSetup outBits)
    (bindTarget (inside Set.univ)
      (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen)) keyLen
    (fun q => (.environment, .hash () q)) (fun _ => List.ofFn) S
    (by
      rw [← goroOfflineCheckEnv_eq]
      exact eval_globalExec_pakeToApakeGORO_offlineCheck outBits allowEnvCompromise saltLen
        keyLen kcLen κ z)
    (by
      have h := eval_globalExec_fapake_goro_offlineCheck_le outBits keyLen S hS κ z
      rw [goroOfflineCheckEnv_eq] at h
      simpa only [ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ outBits ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using h)

/-- **Stronger arbitrary-simulator `G_oRO` impossibility:** against the `.environment`-stamped
`4`-call witness environment `bindEnv (Prod.mk .environment) (goroOfflineCheckEnvAuth outBits)` and
the `0`-global-call dummy adversary `gDummyAdversary`, **no** `PolyBounded` simulator `S` on raw
`GOROSpec outBits` (even one invoking `.observe` as `.component ⟨(), none⟩`) achieves negligible
distinguishing advantage for any `outBits ≥ 1`. -/
theorem not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck
    (outBits : ℕ) (hout : 1 ≤ outBits) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec outBits))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) :
    ¬ Negligible fun κ =>
      gAdvantage (goroSetup outBits)
        (bindTarget (inside Set.univ)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        (bindEnv (Prod.mk .environment) (goroOfflineCheckEnvAuth outBits)) κ [] :=
  not_negligible_of_offlineCheck_ge (bits := fun _ => outBits) (pS := pS)
    (Filter.Eventually.of_forall fun _ => hout)
    (fun κ => gAdvantage_pakeToApakeGORO_offlineCheck_ge outBits allowEnvCompromise saltLen keyLen
      kcLen S hS κ [])

/-- **Authenticated GUC observable non-programmable `G_oRO` impossibility:** for every
`outBits ≥ 1` (and both choices of `allowEnvCompromise`), simulator overhead `g`, and negligible
error family `ε`, `pakeToApakeGOROProtocol` does not satisfy `GlobalPort.AuthEmulatesWithin`
against `fapakeUniform` over `goroSetup outBits` with party ownership `Position.party`. -/
theorem not_authEmulatesWithin_pakeToApakeGORO
    (outBits : ℕ) (hout : 1 ≤ outBits) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) :
    ¬ AuthEmulatesWithin (goroSetup outBits) Position.party
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen)
        (fapakeUniform keyLen).toGlobalProtocol g ε := by
  intro hauth
  obtain ⟨S, pS, hS, _, hadv⟩ := hauth.application
    (fun κ C => gDummyAdversary 2 _ _
      (Inside (access Set.univ Position.party C) (ObsReply Unit (GOROVal outBits))) κ C)
    (fun κ C => gDummyAdversary_polyBounded 2 _ _ _ κ C)
  exact not_negligible_of_offlineCheck_ge (bits := fun _ => outBits) (pS := pS)
    (Filter.Eventually.of_forall fun _ => hout)
    (fun κ => (gAdvantage_pakeToApakeGORO_offlineCheck_ge outBits allowEnvCompromise saltLen keyLen
      kcLen (routeAccess S) (routeAccess_polyBounded hS) κ []).trans (by
        gcongr
        have ha := hadv {0} (goroOfflineCheckEnvAuth outBits) 4
          (globalOfflineCheckEnv_polyBounded _ _) κ []
        exact le_of_eq_of_le (by
          congr 1
          exact (bindTarget_toGlobalProtocol (B := GOROSpec outBits) (inside Set.univ)
            (fapakeUniform keyLen)).symm) ha))
    (hε 1 4)

/-- Raw-port `GRealizes` impossibility corollary on
`bindTarget (inside Set.univ) (pakeToApakeGOROProtocol ...)`.

Caveat: raw `GRealizes` leaves `A`, `S`, and `Z` unstamped on `GOROSpec outBits` (so raw
environments/adversaries are not prevented from forging caller stamps). The authenticated-origin
impossibility theorems are `not_authEmulatesWithin_pakeToApakeGORO` and
`not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck`. -/
theorem not_gRealizes_pakeToApakeGORO
    (outBits : ℕ) (hout : 1 ≤ outBits) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ) :
    ¬ GRealizes (goroSetup outBits)
        (bindTarget (inside Set.univ)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (fapakeUniform keyLen) :=
  not_gRealizes_of_offlineCheck_ge (goroSetup outBits)
    (bindTarget (inside Set.univ)
      (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
    keyLen (fun _ => outBits) (fun q => (.environment, .hash () q)) (fun _ => List.ofFn)
    (Filter.Eventually.of_forall fun _ => hout)
    (fun S _ hS κ => by
      simpa only [goroOfflineCheckEnv_eq] using gAdvantage_pakeToApakeGORO_offlineCheck_ge outBits
        allowEnvCompromise saltLen keyLen kcLen S hS κ [])

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
