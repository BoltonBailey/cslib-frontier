/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionCheck
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionPrefixGate
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionPrep

/-!
# Collusion-Catching `UC.exec` Regression Witness for `authGMWProtocol 3 cap`

End-to-end `UC.exec` regression witness against `authGMWProtocol 3 cap` with `dummyAdversary` for
the static corruption set `C = {1, 2}`, every capacity schedule `cap` with `3 ≤ cap κ`, security
parameter `κ`, input bits `a, b`, and arbitrary corrupt sacrifice-product commitments
`cCorrupt : ℕ → Bool`. Colluding parties `1` and `2` flip `cross_{1, 2}` and `share_1` on wire
`2 = .gate (.and 0 1)`, which passes every pairwise and `fMultiHCom` consistency check toward honest
party `0` (the attack on the pairwise-only protocol). The `(κ + 1)`-round sacrificing
multiplication check catches it: honest party `0` marks wire `2` ready with probability exactly
`(2⁻¹) ^ (κ + 1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW3CollusionEnv`: exact `(2⁻¹ : ℝ≥0∞) ^ (κ + 1)`
  pass probability of `authGMW3CollusionEnv` under `UC.exec`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-- One full sacrifice round `t` halves the pass probability from `CollusionInv t t`. -/
private theorem runs_envCollusionSacRound {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ)
    (ht : t < κ + 1)
    {a b : Bool} (cCor : Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t t st sub)
    {k : Unit → ProbOracleComp AuthGMWExecSpec3 Bool} {p : ℝ≥0∞}
    (hpass : ∀ st' sub', CollusionInv cap κ a b (t + 1) (t + 1) st' sub' →
      AuthGMWRunsProb cap κ C12 st' sub' (k ()) p)
    (hfail : ∀ st' sub', FailInv t st' → AuthGMWRunsProb cap κ C12 st' sub' (k ()) 0) :
    AuthGMWRunsProb cap κ C12 st sub (envCollusionSacRound κ t cCor >>= k) (2⁻¹ * p) := by
  unfold envCollusionSacRound
  simp only [bind_assoc]
  refine runs_envCollusionSacPrep1 hcap ht a b hinv _ _ fun st1 sub1 ⟨a0, h1⟩ => ?_
  refine runs_envCollusionSacPrep2 hcap ht cCor h1 _ _ fun st2 sub2 h2 => ?_
  simpa only [bind_assoc] using runs_envCollusionSacCheck hcap ht h2 hpass hfail

/-- The last `m` sacrifice rounds plus finalization pass with probability `(2⁻¹) ^ m`. -/
private theorem runs_envCollusionRounds {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) {a b : Bool}
    (cCorrupt : ℕ → Bool) :
    ∀ m, m ≤ κ + 1 → ∀ (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12),
      CollusionInv cap κ a b (κ + 1 - m) (κ + 1 - m) st sub →
      AuthGMWRunsProb cap κ C12 st sub (do
        let _ ← (List.range' (κ + 1 - m) m).foldlM
          (fun _ t => envCollusionSacRound κ t (cCorrupt t)) ()
        let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
        let rw2 ← authGMWEnvP 0 (.queryWire 2)
        pure (decide (rw2 = some AuthGMWOutput.wireReady))) ((2⁻¹ : ℝ≥0∞) ^ m) := by
  intro m
  induction m with
  | zero =>
    intro _ st sub hinv
    simpa using runs_envCollusionTail hcap a b (by simpa using hinv)
  | succ m ih =>
    intro hm st sub hinv
    have ht : κ + 1 - (m + 1) < κ + 1 := by omega
    have hnext : κ + 1 - (m + 1) + 1 = κ + 1 - m := by omega
    rw [List.range'_succ, List.foldlM_cons, bind_assoc, pow_succ']
    refine runs_envCollusionSacRound hcap ht (cCorrupt _) hinv (fun st' sub' h' => ?_)
      (fun st' sub' hf => ?_)
    · rw [hnext]
      exact ih (by omega) st' sub' (hnext ▸ h')
    · exact collusion_fail_zero ht (by omega) cCorrupt hf

/-- Exact pass probability of the `C = {1, 2}` collusion attack: wire `2` becomes ready at honest
party `0` with probability `(2⁻¹) ^ (κ + 1)`, so the injected AND-gate error is caught except with
probability `2^{-(κ + 1)}`. -/
theorem eval_exec_authGMW3CollusionEnv (cap : ℕ → ℕ) (κ : ℕ) (hcap : 3 ≤ cap κ) (a b : Bool)
    (cCorrupt : ℕ → Bool) (z : List Bool) :
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) κ z).eval true = (2⁻¹ : ℝ≥0∞) ^ (κ + 1) := by
  have hC : ({1, 2} : Finset (Fin 3)) = C12 := rfl
  refine (congrArg (fun C : Finset (Fin 3) =>
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) C
      (authGMW3CollusionEnv a b cCorrupt) κ z).eval true) hC).trans ?_
  refine eval_exec_of_authGMWRunsProb cap κ C12 (authGMW3CollusionEnv a b cCorrupt) z
    ((2⁻¹ : ℝ≥0∞) ^ (κ + 1)) ?_
  have h := runs_envCollusionPrefix hcap a b (fun _ => do
      let _ ← (List.range (κ + 1)).foldlM (fun _ t => envCollusionSacRound κ t (cCorrupt t)) ()
      let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
      let rw2 ← authGMWEnvP 0 (.queryWire 2)
      pure (decide (rw2 = some AuthGMWOutput.wireReady))) ((2⁻¹ : ℝ≥0∞) ^ (κ + 1))
    fun st sub hinv => by
      simpa [List.range_eq_range'] using
        runs_envCollusionRounds hcap cCorrupt (κ + 1) le_rfl st sub (by simpa using hinv)
  simpa only [authGMW3CollusionEnv, bind_assoc] using h

/-- At `κ = 0` the colluding AND-gate flip slips through with probability exactly `1 / 2`. -/
private example (cap : ℕ → ℕ) (hcap : 3 ≤ cap 0) (a b : Bool) (cCorrupt : ℕ → Bool)
    (z : List Bool) :
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) 0 z).eval true = 2⁻¹ := by
  simpa using eval_exec_authGMW3CollusionEnv cap 0 hcap a b cCorrupt z

end Cslib.Crypto.Protocols.UC

end
