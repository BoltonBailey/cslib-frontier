/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Game.MultiUser.EncryptThenMAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Non-Vacuity, Attack Witnesses, and Regime Checks for the Multi-User Security Engine

This test module provides checked witnesses for `CslibFrontier.Crypto.Game.MultiUser`:

1. **Non-trivial PPT / Oracle-PPT adversary witnesses** that actually query multiple user slots and
   inspect decoded challenge tuples, together with concrete instantiations of the generic hybrid
   and Encrypt-then-MAC multi-user efficiency certificates.
2. **Checked negative attack witnesses** proving that every multi-user security game is
   non-vacuous and genuinely distinguishable / forgeable:
   * `brokenConstCipher` (`SymmetricCipher`): an oracle-PPT attacker achieves exact `IND-CPA-MU`
     advantage `= 1` (refuting `INDCPAMU`) and exact `INT-CTXT-MU` success probability `= 1`
     (refuting `CiphertextIntegrityMU` and `AuthenticatedEncryptionMU`), together with a positive
     instantiation of the tight multi-user AE bound `aeMU_encryptThenMAC_le`.
   * `brokenAcceptSignature` (`WordSignatureScheme`): an oracle-PPT attacker achieves exact
     `EUF-CMA-MU` success probability `= 1` (refuting `EUFCMAMU`).
   * `brokenAcceptMAC` (`MACScheme`): an oracle-PPT attacker achieves exact `SUF-CMA-MU` success
     probability `= 1` (refuting `SUFCMAMU`).
   * `brokenKEMKeyGen` / `brokenKEMEncaps`: a PPT attacker achieves exact `KEM-MU` advantage `= 1`
     (refuting `KEMINDCPAMU`).
3. **Concrete statistical regime checks and `IsPPT`/`IsOraclePPT` collapse witnesses**:
   * Positive statistical witnesses instantiating
     `indistinguishableWithError_muSampleGame_unbounded` and
     `indistinguishableWithError_muOracleGame_unbounded` on two genuinely distinct samplers
     (`rareOneBitSampler` vs. `alwaysFalseBitSampler`, single-user TV distance `1 / 128`, 10-user
     unbounded-adversary bound `10 * (1 / 128) = 5 / 64 < 1`).
   * Negative collapse witnesses showing that `Game.IndistinguishableWithError` instantiated with
     `IsPPT encBool` or `IsOraclePPT encBool` fails for every `G : List Bool → List Bool` against
     uniform `2 * n`-bit strings (including `G s = s ++ s` at `n₀ = 1`, `ε 1 < 1 / 2`) because a
     fixed-`n₀` finite lookup table is PPT.
4. **Concrete query-bounded multi-user oracle witness and rare-hit `IsOraclePPT` collapse
   witness** exercising `indistinguishableWithin_muOracleGame_queries` on a rare-hit oracle
   (`users = 5`, `n = 6`, `q = 2`, error `5 * (2 / 2^6) < 1`) and refuting
   `Game.IndistinguishableWithError` instantiated with `IsOraclePPT encBool` at every `ε n₀ < 1`.
-/

public section

namespace CslibFrontierTests.Crypto.MultiUser

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Non-Trivial PPT and Oracle-PPT Adversary Witnesses -/

/-- A concrete two-user interactive distinguisher that queries user slot `0` on `0^n`, queries
user slot `1` on `1^n`, and compares the two replies. -/
@[expose] def muTwoUserQueryAdversary : OracleDistinguisher := fun n _ => do
  let r0 ← List.take (n + 1) <$>
    ProbOracleComp.query ((), encMultiKeyRequest (0, List.replicate n false))
  let r1 ← List.take (n + 1) <$>
    ProbOracleComp.query ((), encMultiKeyRequest (1, List.replicate n true))
  return r0 == r1

/-- `muTwoUserQueryAdversary` makes at most 2 external oracle queries. -/
theorem isQueryBounded_muTwoUserQueryAdversary (n : ℕ) (aux : List Bool) :
    (muTwoUserQueryAdversary n aux).IsQueryBounded 2 := by
  have h0 : (List.take (n + 1) <$>
      ProbOracleComp.query ((), encMultiKeyRequest (0, List.replicate n false)) :
        FunctionOracleComp Unit (List Bool)).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have h1 : ∀ r0 : List Bool, (do
      let r1 ← List.take (n + 1) <$>
        ProbOracleComp.query ((), encMultiKeyRequest (1, List.replicate n true))
      return r0 == r1 : FunctionOracleComp Unit Bool).IsQueryBounded 1 := fun r0 =>
    OracleComp.IsCostBounded.bind_pure
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  exact OracleComp.IsCostBounded.bind h0 h1

/-- `muTwoUserQueryAdversary` is a uniform strict oracle-PPT distinguisher. -/
theorem isOraclePPT_muTwoUserQueryAdversary : IsOraclePPT encBool muTwoUserQueryAdversary := by
  have hq0 : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (p.1 + 1) <$>
          ProbOracleComp.query ((), encMultiKeyRequest (0, List.replicate p.1 false))) :=
    IsOraclePPTOn.query_take () (by realize_ppt [encMultiKeyRequest]) (by realize_ppt)
  have hq1 : IsOraclePPTOn (Operation := Unit) (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take (p.1.1 + 1) <$>
          ProbOracleComp.query ((), encMultiKeyRequest (1, List.replicate p.1.1 true))) :=
    IsOraclePPTOn.query_take () (by realize_ppt [encMultiKeyRequest]) (by realize_ppt)
  have hcont : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool => do
        let r1 ← List.take (p.1.1 + 1) <$>
          ProbOracleComp.query ((), encMultiKeyRequest (1, List.replicate p.1.1 true))
        return p.2 == r1) :=
    hq1.bind_with (by
      have hcmp : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.2 == q.2)
          (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool := by
        realize_ppt
      exact hcmp.isOraclePPTOn)
  exact IsOraclePPTOn.isOraclePPT (hq0.bind_with hcont)

/-- A concrete two-user non-interactive distinguisher that parses the first two encoded challenges
and tests equality. -/
@[expose] def muTwoUserSampleDistinguisher : Distinguisher := fun _ w =>
  pure (undelimit w == undelimit (dropDelimited w))

/-- `muTwoUserSampleDistinguisher` is a uniform strict PPT distinguisher. -/
theorem isPPT_muTwoUserSampleDistinguisher : IsPPT encBool muTwoUserSampleDistinguisher := by
  have hdet : ComputableInPolyTime
      (fun p : ℕ × List Bool => undelimit p.2 == undelimit (dropDelimited p.2))
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn.isPPT

/-! ### 2. Negative Attack Witnesses: Broken Symmetric Cipher (`IND-CPA-MU` and `INT-CTXT-MU`) -/

/-- A trivially broken deterministic constant-key symmetric cipher that outputs the plaintext
unchanged and accepts every ciphertext on decryption. -/
@[expose] def brokenConstCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by realize_ppt
  decrypt_encrypt := by
    intro n k _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    simp [hct]

/-- Checked `IND-CPA-MU` attacker against `brokenConstCipher`: queries user slot `0` on the pair
`(0^n, 1^n)` and tests whether the returned ciphertext equals `1^n`. -/
@[expose] def brokenCPAMUAttack : OracleDistinguisher := fun n _ => do
  let ct ← List.take n <$> ProbOracleComp.query
    ((), encMultiKeyRequest (0, encProd encBits encBits
      (List.replicate n false, List.replicate n true)))
  return ct == List.replicate n true

/-- `brokenCPAMUAttack` is a uniform strict oracle-PPT distinguisher. -/
theorem isOraclePPT_brokenCPAMUAttack : IsOraclePPT encBool brokenCPAMUAttack := by
  have hq : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query
          ((), encMultiKeyRequest (0, encProd encBits encBits
            (List.replicate p.1 false, List.replicate p.1 true)))) :=
    IsOraclePPTOn.query_take () (by realize_ppt [encMultiKeyRequest]) (by realize_ppt)
  have hcmp : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => q.2 == List.replicate q.1.1 true)
      (encProd (encProd encUnary encBits) encBits) encBool := by
    realize_ppt
  exact IsOraclePPTOn.isOraclePPT (hq.bind_with hcmp.isOraclePPTOn)

private theorem eval_replicate_pure {α : Type} (a : α) (m : ℕ) :
    ProbComp.eval (OracleComp.replicate m (pure a : ProbComp α)) =
      PMF.pure (List.replicate m a) := by
  induction m with
  | zero => simp [OracleComp.replicate_zero]
  | succ m ih =>
    simp [OracleComp.replicate_succ, ProbComp.eval_map, ih, List.replicate_succ]

/-- `brokenCPAMUAttack` achieves **exact `IND-CPA-MU` advantage `= 1`** against `brokenConstCipher`
for every `n ≥ 1` and `users n ≥ 1`. -/
theorem advantage_brokenConstCipher_cpaMU_eq_one (users : ℕ → ℕ) {n : ℕ}
    (hn : 0 < n) (hu : 0 < users n) :
    Game.advantage
        (ProbComp.eval (brokenConstCipher.cpaMUGame users brokenCPAMUAttack false n))
        (ProbComp.eval (brokenConstCipher.cpaMUGame users brokenCPAMUAttack true n)) = 1 := by
  have hne : List.replicate n false ≠ List.replicate n true := by
    cases n with
    | zero => omega
    | succ k => simp
  have hfalse : ProbComp.eval (brokenConstCipher.cpaMUGame users brokenCPAMUAttack false n) =
      PMF.pure false := by
    simp only [SymmetricCipher.cpaMUGame, muOracleGame, brokenConstCipher, brokenCPAMUAttack,
      SymmetricCipher.cpaOracle, symmetricCPAReplyOn, SymmetricCipher.cpaPairValid,
      eval_replicate_pure, ProbComp.eval_bind, ProbOracleComp.eval_run,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, decodeMultiKeyRequest_encode, hu, ↓reduceIte,
      undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_replicate,
      beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.pure_map, List.take_replicate, min_self,
      beq_eq_false_iff_ne.mpr hne]
  have htrue : ProbComp.eval (brokenConstCipher.cpaMUGame users brokenCPAMUAttack true n) =
      PMF.pure true := by
    simp only [SymmetricCipher.cpaMUGame, muOracleGame, brokenConstCipher, brokenCPAMUAttack,
      SymmetricCipher.cpaOracle, symmetricCPAReplyOn, SymmetricCipher.cpaPairValid,
      eval_replicate_pure, ProbComp.eval_bind, ProbOracleComp.eval_run,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, decodeMultiKeyRequest_encode, hu, ↓reduceIte,
      undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_replicate,
      beq_self_eq_true, Bool.and_self, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.pure_map, List.take_replicate, min_self]
  rw [hfalse, htrue, ← NNReal.coe_inj, Game.coe_advantage]
  simp [Game.succProbability]

/-- Negative witness: `brokenConstCipher` is NOT `IND-CPA-MU` secure for 2 users. -/
theorem not_indcpaMU_brokenConstCipher : ¬ brokenConstCipher.INDCPAMU (fun _ => 2) := by
  intro hsec
  have hneg := hsec brokenCPAMUAttack isOraclePPT_brokenCPAMUAttack
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) :=
    negligible_of_eventually_le hneg (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      dsimp only
      rw [advantage_brokenConstCipher_cpaMU_eq_one (fun _ => 2) hn (by omega)]⟩)
  exact not_negligible_const one_ne_zero hconst

/-- Checked `INT-CTXT-MU` attacker against `brokenConstCipher`: makes zero queries and outputs
the fresh valid ciphertext `[]` for user slot `0`. -/
@[expose] def brokenCIMUAttack :
    ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool) :=
  fun _ _ => pure (0, [])

/-- `brokenCIMUAttack` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_brokenCIMUAttack :
    IsOraclePPT (encProd encUnary encBits) brokenCIMUAttack :=
  (ComputableInPolyTime.const (0, ([] : List Bool))).isOraclePPTOn.isOraclePPT

/-- `brokenCIMUAttack` achieves **exact `INT-CTXT-MU` success probability `= 1`** against
`brokenConstCipher` whenever `0 < users n`. -/
theorem succProbability_brokenConstCipher_ciMU_eq_one (users : ℕ → ℕ) {n : ℕ}
    (hu : 0 < users n) :
    Game.succProbability (ProbComp.eval (brokenConstCipher.ciMUGame users brokenCIMUAttack n)) =
      1 := by
  simp [SymmetricCipher.ciMUGame, MUForgeSpec.muForgeGame, brokenCIMUAttack,
    eval_replicate_pure, SymmetricCipher.ciForgeSpec, brokenConstCipher,
    hu, projectUserLog, Game.succProbability]

/-- Negative witness: `brokenConstCipher` is NOT `INT-CTXT-MU` secure for 2 users. -/
theorem not_ciphertextIntegrityMU_brokenConstCipher :
    ¬ brokenConstCipher.CiphertextIntegrityMU (fun _ => 2) := by
  intro hsec
  have hneg := hsec brokenCIMUAttack isOraclePPT_brokenCIMUAttack
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    refine negligible_of_le hneg fun n => ?_
    rw [Game.advantage_pure_false, succProbability_brokenConstCipher_ciMU_eq_one (fun _ => 2)
      (by omega)]
  exact not_negligible_const one_ne_zero hconst

/-- Negative witness: `brokenConstCipher` is NOT `AE-MU` secure for 2 users. -/
theorem not_authenticatedEncryptionMU_brokenConstCipher :
    ¬ brokenConstCipher.AuthenticatedEncryptionMU (fun _ => 2) :=
  fun h => not_indcpaMU_brokenConstCipher h.1

/-! ### 3. Negative Attack Witnesses: Broken Signature (`EUF-CMA-MU`) and MAC (`SUF-CMA-MU`) -/

/-- Trivially broken digital signature scheme whose verifier accepts every signature. -/
@[expose] def brokenAcceptSignature : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign := by intro _ _ _ _ _ _ _; rfl

/-- Zero-query `EUF-CMA-MU` attacker outputting forgery `([], [])` for user slot `0`. -/
@[expose] def brokenSigMUAttack :
    ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool)) :=
  fun _ _ => pure (0, ([], []))

/-- `brokenSigMUAttack` is a uniform strict oracle-PPT forger. -/
theorem isOraclePPT_brokenSigMUAttack :
    IsOraclePPT (encProd encUnary (encProd encBits encBits)) brokenSigMUAttack :=
  (ComputableInPolyTime.const (0, (([] : List Bool), ([] : List Bool)))).isOraclePPTOn.isOraclePPT

/-- `brokenSigMUAttack` achieves **exact `EUF-CMA-MU` success probability `= 1`** against
`brokenAcceptSignature` whenever `0 < users n`. -/
theorem succProbability_brokenAcceptSignature_eufMU_eq_one (users : ℕ → ℕ) {n : ℕ}
    (hu : 0 < users n) :
    Game.succProbability
        (ProbComp.eval (brokenAcceptSignature.eufCmaMUGame users brokenSigMUAttack n)) = 1 := by
  simp [WordSignatureScheme.eufCmaMUGame, MUForgeSpec.muForgeGame,
    WordSignatureScheme.eufForgeSpec, brokenAcceptSignature, brokenSigMUAttack,
    eval_replicate_pure, hu, projectUserLog, Game.succProbability]

/-- Negative witness: `brokenAcceptSignature` is NOT `EUF-CMA-MU` secure for 2 users. -/
theorem not_eufCmaMU_brokenAcceptSignature :
    ¬ brokenAcceptSignature.EUFCMAMU (fun _ => 2) := by
  intro hsec
  have hneg := hsec brokenSigMUAttack isOraclePPT_brokenSigMUAttack
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    refine negligible_of_le hneg fun n => ?_
    rw [Game.advantage_pure_false,
      succProbability_brokenAcceptSignature_eufMU_eq_one (fun _ => 2) (by omega)]
  exact not_negligible_const one_ne_zero hconst

/-- Trivially broken MAC scheme whose verifier accepts every tag. -/
@[expose] def brokenAcceptMAC : MACScheme where
  keyGen _ := pure []
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign := by intro _ _ _ _ _ _ _; rfl

/-- Zero-query `SUF-CMA-MU` attacker outputting forgery `(0^n, [])` for user slot `0`. -/
@[expose] def brokenMACMUAttack :
    ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool)) :=
  fun n _ => pure (0, (List.replicate n false, []))

/-- `brokenMACMUAttack` is a uniform strict oracle-PPT forger. -/
theorem isOraclePPT_brokenMACMUAttack :
    IsOraclePPT (encProd encUnary (encProd encBits encBits)) brokenMACMUAttack := by
  have hdet : ComputableInPolyTime
      (fun p : ℕ × List Bool => (0, (List.replicate p.1 false, ([] : List Bool))))
      (encProd encUnary encBits) (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt
  exact hdet.isOraclePPTOn.isOraclePPT

/-- `brokenMACMUAttack` achieves **exact `SUF-CMA-MU` success probability `= 1`** against
`brokenAcceptMAC` whenever `0 < users n`. -/
theorem succProbability_brokenAcceptMAC_sufMU_eq_one (users : ℕ → ℕ) {n : ℕ}
    (hu : 0 < users n) :
    Game.succProbability
        (ProbComp.eval (brokenAcceptMAC.sufCmaMUGame users brokenMACMUAttack n)) = 1 := by
  simp [MACScheme.sufCmaMUGame, MUForgeSpec.muForgeGame, brokenMACMUAttack,
    eval_replicate_pure, MACScheme.sufForgeSpec, brokenAcceptMAC,
    hu, projectUserLog, Game.succProbability]

/-- Negative witness: `brokenAcceptMAC` is NOT `SUF-CMA-MU` secure for 2 users. -/
theorem not_sufCmaMU_brokenAcceptMAC :
    ¬ brokenAcceptMAC.SUFCMAMU (fun _ => 2) := by
  intro hsec
  have hneg := hsec brokenMACMUAttack isOraclePPT_brokenMACMUAttack
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    refine negligible_of_le hneg fun n => ?_
    rw [Game.advantage_pure_false,
      succProbability_brokenAcceptMAC_sufMU_eq_one (fun _ => 2) (by omega)]
  exact not_negligible_const one_ne_zero hconst

/-! ### 4. Negative Attack Witness: Broken KEM (`KEM-MU`) -/

/-- Trivially broken KEM key generator returning `([], [])`. -/
@[expose] def brokenKEMKeyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])

/-- Trivially broken KEM encapsulator always outputting the empty key `[]` (never a 1-bit ideal
key). -/
@[expose] def brokenKEMEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool) :=
  fun _ _ => pure ([], [])

/-- Checked `KEM-MU` attacker inspecting the first user's encapsulated key and testing whether it is
empty. -/
@[expose] def brokenKEMMUAttack : Distinguisher := fun _ w =>
  pure (undelimit (dropDelimited (undelimit w))).isEmpty

/-- `brokenKEMMUAttack` is a uniform strict PPT distinguisher. -/
theorem isPPT_brokenKEMMUAttack : IsPPT encBool brokenKEMMUAttack := by
  have hdet : ComputableInPolyTime
      (fun p : ℕ × List Bool => (undelimit (dropDelimited (undelimit p.2))).isEmpty)
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn.isPPT

/-- `brokenKEMMUAttack` achieves **exact `KEM-MU` advantage `= 1`** against the broken KEM with
`keyLen = 1` for every `n` and `users n ≥ 1`. -/
theorem advantage_brokenKEM_mu_eq_one (users : ℕ → ℕ) {n : ℕ} (hu : 0 < users n) :
    Game.advantage
        (ProbComp.eval (Encryption.kemMURealGame brokenKEMKeyGen brokenKEMEncaps users
          brokenKEMMUAttack n))
        (ProbComp.eval (Encryption.kemMUIdealGame (fun _ => 1) brokenKEMKeyGen brokenKEMEncaps
          users brokenKEMMUAttack n)) = 1 := by
  have husers : users n = (users n - 1) + 1 := (Nat.sub_add_cancel hu).symm
  have hreal : ProbComp.eval (Encryption.kemMURealGame brokenKEMKeyGen brokenKEMEncaps users
      brokenKEMMUAttack n) = PMF.pure true := by
    have hch : Encryption.kemRealChallenge brokenKEMKeyGen brokenKEMEncaps n =
        pure (Encryption.encKEMChallenge ([], ([], []))) := by
      simp [Encryption.kemRealChallenge, brokenKEMKeyGen, brokenKEMEncaps]
    simp only [Encryption.kemMURealGame, muSampleGame, hch, eval_replicate_pure,
      ProbComp.eval_bind, PMF.pure_bind, brokenKEMMUAttack, ProbComp.eval_pure]
    rw [husers, List.replicate_succ, encList_cons, encBits_apply, undelimit_delimit_append,
      Encryption.encKEMChallenge, dropDelimited_encProd, undelimit_encProd_encBits]
    rfl
  have hideal : ProbComp.eval (Encryption.kemMUIdealGame (fun _ => 1) brokenKEMKeyGen
      brokenKEMEncaps users brokenKEMMUAttack n) = PMF.pure false := by
    have hch : Encryption.kemIdealChallenge (fun _ => 1) brokenKEMKeyGen brokenKEMEncaps n =
        (fun k => Encryption.encKEMChallenge ([], (k, []))) <$> BitString.sampleList 1 := by
      simp [Encryption.kemIdealChallenge, brokenKEMKeyGen, brokenKEMEncaps,
        map_eq_bind_pure_comp]
    simp only [Encryption.kemMUIdealGame, muSampleGame, hch]
    rw [husers, OracleComp.replicate_succ]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map,
      PMF.bind_bind, Function.comp_def]
    have hconst : ∀ (k : List Bool), k ∈ (BitString.uniformList 1).support →
        ∀ rest : List (List Bool),
        ProbComp.eval (brokenKEMMUAttack n (encList encBits
          (Encryption.encKEMChallenge ([], (k, [])) :: rest))) = PMF.pure false := by
      intro k hk rest
      have hlen : k.length = 1 := BitString.length_of_mem_support_uniformList hk
      have hne : k ≠ [] := fun h => by simp [h] at hlen
      simp only [brokenKEMMUAttack, ProbComp.eval_pure, encList_cons, encBits_apply,
        undelimit_delimit_append, Encryption.encKEMChallenge, dropDelimited_encProd,
        undelimit_encProd_encBits]
      cases k with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    refine (PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun rest _ => hconst k hk rest).trans
      (PMF.bind_const _ _)
  rw [hreal, hideal, ← NNReal.coe_inj, Game.coe_advantage]
  simp [Game.succProbability]

/-- Negative witness: the broken empty-key KEM is NOT `KEM-MU` secure for 2 users. -/
theorem not_kemINDCPAMU_brokenKEM :
    ¬ Encryption.KEMINDCPAMU (fun _ => 1) brokenKEMKeyGen brokenKEMEncaps (fun _ => 2) := by
  intro hsec
  have hneg := hsec brokenKEMMUAttack isPPT_brokenKEMMUAttack
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    refine negligible_of_le hneg fun n => ?_
    rw [advantage_brokenKEM_mu_eq_one (fun _ => 2) (by omega)]
  exact not_negligible_const one_ne_zero hconst

/-! ### 5. Concrete Non-Trivial Parameter Regime Evaluation -/

/-- Concrete non-trivial sampler emitting `[true]` with probability `1 / 128` and `[false]` with
probability `127 / 128`, independent of the security parameter. -/
@[expose] noncomputable def rareOneBitSampler : ℕ → ProbComp (List Bool) := fun _ => do
  let bits ← BitString.sampleList 7
  return [bits.all id]

/-- Constant `[false]` sampler, distinct from `rareOneBitSampler` with total variation distance
`1 / 128`. -/
@[expose] def alwaysFalseBitSampler : ℕ → ProbComp (List Bool) := fun _ => pure [false]

private theorem eval_rareOneBitSampler_bind_advantage (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (singleSampleGame rareOneBitSampler D n))
        (ProbComp.eval (singleSampleGame alwaysFalseBitSampler D n)) ≤
      (1 : ℝ≥0) / 128 := by
  let allTrue : BitString 7 := fun _ => true
  have hall : ∀ b : BitString 7, (List.ofFn b).all id = decide (b = allTrue) := by
    intro b
    cases h : decide (b = allTrue)
    · rw [decide_eq_false_iff_not] at h
      simp only [List.all_eq_false, List.mem_ofFn, id_eq, Bool.not_eq_true]
      by_contra hno
      push Not at hno
      apply h
      funext i
      exact Bool.eq_true_of_not_eq_false (hno (b i) ⟨i, rfl⟩)
    · rw [decide_eq_true_eq] at h
      subst h
      simp [allTrue]
  have hreal : ProbComp.eval (singleSampleGame rareOneBitSampler D n) =
      (PMF.uniformOfFintype (BitString 7)).bind fun b =>
        ProbComp.eval (D n [decide (b = allTrue)]) := by
    simp only [singleSampleGame, rareOneBitSampler, ProbComp.eval_bind, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, hall]
  have hideal : ProbComp.eval (singleSampleGame alwaysFalseBitSampler D n) =
      (PMF.uniformOfFintype (BitString 7)).bind fun _ =>
        ProbComp.eval (D n [false]) := by
    simp only [singleSampleGame, alwaysFalseBitSampler, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]
  rw [hreal, hideal]
  have hcard : Fintype.card (BitString 7) = 128 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hsum :
      Game.advantage
          ((PMF.uniformOfFintype (BitString 7)).bind fun b =>
            ProbComp.eval (D n [decide (b = allTrue)]))
          ((PMF.uniformOfFintype (BitString 7)).bind fun _ =>
            ProbComp.eval (D n [false])) ≤
        (∑ b : BitString 7,
          Game.advantage (ProbComp.eval (D n [decide (b = allTrue)]))
            (ProbComp.eval (D n [false]))) / (Fintype.card (BitString 7) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_div, NNReal.coe_sum]
    simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, ← mul_sub, abs_mul, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => le_of_eq ?_)
    rw [Game.coe_advantage]
    simp only [Game.coe_succProbability]
  refine hsum.trans ?_
  rw [Finset.sum_eq_single allTrue]
  · rw [hcard]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Game.advantage_le_one _ _
  · intro b _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ allTrue) h

/-- Positive statistical witness: instantiates `indistinguishableWithError_muSampleGame_unbounded`
on two genuinely distinct samplers (`rareOneBitSampler` vs. `alwaysFalseBitSampler`, single-user TV
distance `1 / 128`) at `users = 10`, yielding concrete non-trivial 10-user unbounded-adversary
bound `10 * (1 / 128) = 5 / 64 < 1`. -/
theorem concrete_muSample_regime_witness :
    Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (muSampleGame (fun _ => 10) rareOneBitSampler D n))
      (fun D n => ProbComp.eval (muSampleGame (fun _ => 10) alwaysFalseBitSampler D n))
      (fun _ => True) (fun _ => ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128)) ∧
    ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128) < 1 :=
  ⟨indistinguishableWithError_muSampleGame_unbounded (users := fun _ => 10)
    (fun D _ n => eval_rareOneBitSampler_bind_advantage D n), by norm_num⟩

/-- Positive statistical witness: instantiates `indistinguishableWithError_muOracleGame_unbounded`
on key generators `rareOneBitSampler` vs. `alwaysFalseBitSampler` with the key-echo oracle at
`users = 10`, yielding concrete non-trivial 10-user unbounded-adversary bound
`10 * (1 / 128) = 5 / 64 < 1`. -/
theorem concrete_muOracle_regime_witness :
    Game.IndistinguishableWithError
      (fun A n => ProbComp.eval
        (muOracleGame (fun _ => 10) rareOneBitSampler (fun _ k (_ : Unit × List Bool) => pure k)
          A n))
      (fun A n => ProbComp.eval
        (muOracleGame (fun _ => 10) alwaysFalseBitSampler
          (fun _ k (_ : Unit × List Bool) => pure k) A n))
      (fun _ => True) (fun _ => ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128)) ∧
    ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128) < 1 :=
  ⟨indistinguishableWithError_muOracleGame_unbounded (users := fun _ => 10)
    (fun A _ n =>
      eval_rareOneBitSampler_bind_advantage (fun n k => (A n []).run (fun _ => pure k)) n),
    by norm_num⟩

/-- Non-interactive sampler applying `G` to a uniform `n`-bit seed. -/
@[expose] noncomputable def lengthDoublingSampler (G : List Bool → List Bool) (n : ℕ) :
    ProbComp (List Bool) :=
  G <$> BitString.sampleList n

private theorem succProbability_uniformList_contains_le (S : List (List Bool)) (m : ℕ) :
    Game.succProbability
        (ProbComp.eval (singleSampleGame (fun _ => BitString.sampleList m)
          (fun _ x => pure (S.contains x)) 0)) ≤
      (S.length : ℝ≥0) / (2 ^ m : ℝ≥0) := by
  have heval : ProbComp.eval (singleSampleGame (fun _ => BitString.sampleList m)
      (fun _ x => pure (S.contains x)) 0) = (BitString.uniformList m).map S.contains := by
    simp only [singleSampleGame, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.map, Function.comp_def]
  rw [heval, Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  have hset : S.contains ⁻¹' {true} = (S.toFinset : Set (List Bool)) := by
    ext x
    simp
  rw [hset]
  refine (BitString.toOuterMeasure_uniformList_finset_le m S.toFinset).trans ?_
  rw [mul_one_div, ENNReal.coe_div (by positivity), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  gcongr
  exact_mod_cast List.toFinset_card_le S

private theorem succProbability_uniformList_contains_two_mul_le {S : List (List Bool)} {n₀ : ℕ}
    (hS : S.length = 2 ^ n₀) :
    Game.succProbability
        (ProbComp.eval (singleSampleGame (fun _ => BitString.sampleList (2 * n₀))
          (fun _ x => pure (S.contains x)) 0)) ≤
      ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹ := by
  have hle := succProbability_uniformList_contains_le S (2 * n₀)
  have hdiv : ((2 ^ n₀ : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ (2 * n₀)) = ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹ := by
    rw [two_mul, pow_add, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div,
      div_self (by positivity), one_div]
  simpa only [hS, hdiv] using hle

/-- Negative collapse witness: `Game.IndistinguishableWithError` instantiated with `IsPPT encBool`
fails for EVERY function `G : List Bool → List Bool` (even a secure PRG) whenever
`ε n₀ < 1 - (2 ^ n₀)⁻¹`, because hardcoding the finite image of `BitString n₀` under `G` into a
constant-list lookup distinguisher satisfies `IsPPT encBool`. -/
theorem not_indistinguishableWithError_isPPT_lengthDoubling (G : List Bool → List Bool)
    {n₀ : ℕ} {ε : ℕ → ℝ≥0} (hε : ε n₀ < 1 - ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (singleSampleGame (lengthDoublingSampler G) D n))
      (fun D n => ProbComp.eval (singleSampleGame (fun n => BitString.sampleList (2 * n)) D n))
      (IsPPT encBool) ε := by
  classical
  intro hind
  let S : List (List Bool) :=
    (Finset.univ : Finset (BitString n₀)).toList.map fun b => G (List.ofFn b)
  let D : Distinguisher := fun _ x => pure (S.contains x)
  have hD : IsPPT encBool D :=
    ((ComputableInPolyTime.const S (encIn := encProd encUnary encBits)
      (encOut := encList encBits)).contains
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn.isPPT
  have hreal : ProbComp.eval (singleSampleGame (lengthDoublingSampler G) D n₀) = PMF.pure true := by
    simp only [singleSampleGame, lengthDoublingSampler, D, ProbComp.eval_bind, ProbComp.eval_map,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
    have hmem : G (List.ofFn b) ∈ S :=
      List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
    simp [hmem]
  have hideal : Game.succProbability
      (ProbComp.eval (singleSampleGame (fun n => BitString.sampleList (2 * n)) D n₀)) ≤
      ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹ :=
    succProbability_uniformList_contains_two_mul_le (by
      simp [S, Fintype.card_bool, Fintype.card_fin])
  have hadv := hind D hD n₀
  dsimp only at hadv
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq] at hadv
  exact not_le_of_gt hε (hadv.trans' (tsub_le_tsub_left hideal 1))

/-- Concrete negative witness at `n₀ = 1`, `G s = s ++ s`, `ε 1 < 1 / 2`: `IsPPT`-admissible
`Game.IndistinguishableWithError` fails on the length-doubling sampler. -/
theorem not_indistinguishableWithError_isPPT_doubleBit {ε : ℕ → ℝ≥0} (hε : ε 1 < 1 / 2) :
    ¬ Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (singleSampleGame (lengthDoublingSampler fun s => s ++ s) D n))
      (fun D n => ProbComp.eval (singleSampleGame (fun n => BitString.sampleList (2 * n)) D n))
      (IsPPT encBool) ε :=
  not_indistinguishableWithError_isPPT_lengthDoubling (fun s => s ++ s) (n₀ := 1) (by
    have hsub : (1 : ℝ≥0) - ((2 ^ 1 : ℕ) : ℝ≥0)⁻¹ = 1 / 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    simpa only [hsub] using hε)

/-- Negative collapse witness for `IsOraclePPT`: `Game.IndistinguishableWithError` instantiated
with `IsOraclePPT encBool` fails for EVERY function `G : List Bool → List Bool` (even a secure PRG)
on `singleUserOracleGame` with the key-echo oracle whenever `ε n₀ < 1 - (2 ^ n₀)⁻¹`, because a
single-query `List.take (2 * n₀)` distinguisher with a hardcoded finite lookup table of
`(2 * n₀)`-bit prefixes satisfies `IsOraclePPT encBool`. -/
theorem not_indistinguishableWithError_isOraclePPT_lengthDoubling (G : List Bool → List Bool)
    {n₀ : ℕ} {ε : ℕ → ℝ≥0} (hε : ε n₀ < 1 - ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithError
      (fun A n => ProbComp.eval (singleUserOracleGame (lengthDoublingSampler G)
        (fun _ k (_ : Unit × List Bool) => pure k) A n))
      (fun A n => ProbComp.eval (singleUserOracleGame (fun n => BitString.sampleList (2 * n))
        (fun _ k (_ : Unit × List Bool) => pure k) A n))
      (IsOraclePPT encBool) ε := by
  classical
  intro hind
  let S : List (List Bool) :=
    (Finset.univ : Finset (BitString n₀)).toList.map fun b =>
      List.take (2 * n₀) (G (List.ofFn b))
  let A : OracleDistinguisher := fun _ _ => do
    let x ← List.take (2 * n₀) <$> ProbOracleComp.query ((), [])
    return S.contains x
  have hA : IsOraclePPT encBool A :=
    IsOraclePPTOn.isOraclePPT <|
      (IsOraclePPTOn.query_take (Operation := Unit) ()
          (ComputableInPolyTime.const ([] : List Bool))
          (ComputableInPolyTime.const (2 * n₀))).bind_with
        ((ComputableInPolyTime.const S (encIn := encProd (encProd encUnary encBits) encBits)
            (encOut := encList encBits)).contains
          (ComputableInPolyTime.snd (encProd encUnary encBits) encBits)).isOraclePPTOn
  have hreal : ProbComp.eval (singleUserOracleGame (lengthDoublingSampler G)
      (fun _ k (_ : Unit × List Bool) => pure k) A n₀) = PMF.pure true := by
    simp only [singleUserOracleGame, lengthDoublingSampler, A, ProbComp.eval_bind,
      ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, ProbOracleComp.eval_run,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, ProbComp.eval_pure, pmf_norm, Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
    have hmem : List.take (2 * n₀) (G (List.ofFn b)) ∈ S :=
      List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
    simp [hmem]
  have hideal : Game.succProbability
      (ProbComp.eval (singleUserOracleGame (fun n => BitString.sampleList (2 * n))
        (fun _ k (_ : Unit × List Bool) => pure k) A n₀)) ≤ ((2 ^ n₀ : ℕ) : ℝ≥0)⁻¹ := by
    have heq : ProbComp.eval (singleUserOracleGame (fun n => BitString.sampleList (2 * n))
        (fun _ k (_ : Unit × List Bool) => pure k) A n₀) =
        ProbComp.eval (singleSampleGame (fun _ => BitString.sampleList (2 * n₀))
          (fun _ x => pure (S.contains x)) 0) := by
      simp only [singleUserOracleGame, singleSampleGame, A, ProbComp.eval_bind,
        BitString.eval_sampleList, ProbOracleComp.eval_run, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
        ProbComp.eval_pure, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hk).le]
    rw [heq]
    exact succProbability_uniformList_contains_two_mul_le (by
      simp [S, Fintype.card_bool, Fintype.card_fin])
  have hadv := hind A hA n₀
  dsimp only at hadv
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq] at hadv
  exact not_le_of_gt hε (hadv.trans' (tsub_le_tsub_left hideal 1))

/-- Concrete negative witness for `IsOraclePPT` at `n₀ = 1`, `G s = s ++ s`, `ε 1 < 1 / 2`:
`IsOraclePPT`-admissible `Game.IndistinguishableWithError` fails on `singleUserOracleGame` with
the key-echo oracle. -/
theorem not_indistinguishableWithError_isOraclePPT_doubleBit {ε : ℕ → ℝ≥0} (hε : ε 1 < 1 / 2) :
    ¬ Game.IndistinguishableWithError
      (fun A n => ProbComp.eval (singleUserOracleGame (lengthDoublingSampler fun s => s ++ s)
        (fun _ k (_ : Unit × List Bool) => pure k) A n))
      (fun A n => ProbComp.eval (singleUserOracleGame (fun n => BitString.sampleList (2 * n))
        (fun _ k (_ : Unit × List Bool) => pure k) A n))
      (IsOraclePPT encBool) ε :=
  not_indistinguishableWithError_isOraclePPT_lengthDoubling (fun s => s ++ s) (n₀ := 1) (by
    have hsub : (1 : ℝ≥0) - ((2 ^ 1 : ℕ) : ℝ≥0)⁻¹ = 1 / 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    simpa only [hsub] using hε)

/-- Positive witness: concretely instantiates the tight multi-user AE bound
`aeMU_encryptThenMAC_le` on `brokenConstCipher`, `brokenAcceptMAC`, `brokenCPAMUAttack`, and
`brokenCIMUAttack`. -/
theorem concrete_aeMU_encryptThenMAC_le_witness (n : ℕ) :
    ∃ hctLen : ∀ m, brokenConstCipher.CiphertextLength m (brokenAcceptMAC.msgLen m),
      Game.advantage
          (ProbComp.eval ((encryptThenMAC brokenConstCipher brokenAcceptMAC hctLen).cpaMUGame
            (fun _ => 2) brokenCPAMUAttack false n))
          (ProbComp.eval ((encryptThenMAC brokenConstCipher brokenAcceptMAC hctLen).cpaMUGame
            (fun _ => 2) brokenCPAMUAttack true n)) +
        Game.succProbability
          (ProbComp.eval ((encryptThenMAC brokenConstCipher brokenAcceptMAC hctLen).ciMUGame
            (fun _ => 2) brokenCIMUAttack n)) ≤
        Game.advantage
          (ProbComp.eval (brokenConstCipher.cpaMUGame (fun _ => 2)
            (etmMUToCPAMUAdversary brokenAcceptMAC (fun _ => 2) brokenCPAMUAttack) false n))
          (ProbComp.eval (brokenConstCipher.cpaMUGame (fun _ => 2)
            (etmMUToCPAMUAdversary brokenAcceptMAC (fun _ => 2) brokenCPAMUAttack) true n)) +
        Game.succProbability
          (ProbComp.eval (brokenAcceptMAC.sufCmaMUGame (fun _ => 2)
            (etmMUToMACMUForger brokenConstCipher (fun _ => 2) (fun _ => 0) brokenCIMUAttack)
            n)) := by
  have hctLen : ∀ m, brokenConstCipher.CiphertextLength m (brokenAcceptMAC.msgLen m) := by
    intro m k _ msg hmsg ct hct
    simp only [brokenConstCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    simpa [brokenAcceptMAC, hct] using hmsg
  refine ⟨hctLen, aeMU_encryptThenMAC_le brokenConstCipher brokenAcceptMAC hctLen
    (fun _ => 2) (fun _ => 0) brokenCPAMUAttack brokenCIMUAttack n ?_⟩
  intro sk _ msg _ tag htag
  simp only [brokenAcceptMAC, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  simp [htag]

/-- Concrete instantiation of `isOraclePPT_muToSingleUserHybrid` on `muTwoUserQueryAdversary`,
confirming all PPT reduction hypotheses are jointly satisfiable on a non-trivial two-query
adversary. -/
theorem concrete_hybrid_reduction_ppt_witness :
    IsOraclePPT encBool
      (muToSingleUserHybrid (fun _ => 10) (muDyadicSlot (fun _ => 10))
        BitString.sampleList BitString.sampleList
        (fun _ k _ => pure k) (fun _ k _ => pure k)
        (fun n _ => n) muTwoUserQueryAdversary) :=
  isOraclePPT_muToSingleUserHybrid (encOp := encFinEnum Unit)
    (ComputableInPolyTime.const 10)
    (isPPTOn_muDyadicSlot (ComputableInPolyTime.const 10))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) isOraclePPT_muTwoUserQueryAdversary

/-- Concrete instantiation of `isOraclePPT_etmMUToCPAMUAdversary` on `brokenAcceptMAC` and
`brokenCPAMUAttack`, confirming the multi-user Encrypt-then-MAC reduction efficiency certificate
is jointly satisfiable on concrete parameters. -/
theorem concrete_etm_reduction_ppt_witness :
    IsOraclePPT encBool
      (etmMUToCPAMUAdversary brokenAcceptMAC (fun _ => 10) brokenCPAMUAttack) :=
  isOraclePPT_etmMUToCPAMUAdversary brokenAcceptMAC
    (ComputableInPolyTime.const 10) isOraclePPT_brokenCPAMUAttack

/-! ### 6. Concrete `WithinQueries` Multi-User Transfer and `IsOraclePPT` Error-Collapse Witness -/

/-- Single-user rare-hit oracle emitting `[true]` with probability `2 ^ (-n)` and `[false]`
otherwise. -/
@[expose] noncomputable def rareHitOracle :
    ℕ → List Bool → Unit × List Bool → ProbComp (List Bool) :=
  fun n _ _ => (fun bs => [bs.all id]) <$> BitString.sampleList n

/-- Single-user null oracle always emitting `[false]`. -/
@[expose] def nullBitOracle : ℕ → List Bool → Unit × List Bool → ProbComp (List Bool) :=
  fun _ _ _ => pure [false]

private theorem list_ofFn_all_id_eq_decide (n : ℕ) (b : BitString n) :
    (List.ofFn b).all id = decide (b = fun _ => true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.forall_mem_ofFn_iff, id_eq, decide_eq_true_eq, funext_iff]

private theorem eval_rareHitOracle (n : ℕ) (k : List Bool) (req : Unit × List Bool) :
    ProbComp.eval (rareHitOracle n k req) =
      (PMF.uniformOfFintype (BitString n)).map fun b => [decide (b = fun _ => true)] := by
  simp only [rareHitOracle, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp, Function.comp_def, list_ofFn_all_id_eq_decide]

private theorem closeTo_rareHitOracle (n : ℕ) (k : List Bool) (req : Unit × List Bool) :
    CloseTo (ProbComp.eval (rareHitOracle n k req)) (ProbComp.eval (nullBitOracle n k req))
      (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0∞) := by
  have h1 : ProbComp.eval (rareHitOracle n k req) =
      (PMF.uniformOfFintype (BitString n)).bind fun b => PMF.pure [decide (b = fun _ => true)] := by
    simp only [eval_rareHitOracle, PMF.map, Function.comp_def]
  have h2 : ProbComp.eval (nullBitOracle n k req) =
      (PMF.uniformOfFintype (BitString n)).bind fun _ => PMF.pure [false] := by
    simp [nullBitOracle]
  rw [h1, h2]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (BitString n)) _ _
    {fun _ => true} (fun b _ hne => by
      have hne' : b ≠ fun _ => true := hne
      rw [decide_eq_false hne'])).mono ?_
  rw [PMF.toOuterMeasure_apply_singleton]
  simp [PMF.uniformOfFintype_apply, BitString]

private theorem singleUser_rareHit_withinQueries :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (singleUserOracleGame (fun _ => pure []) rareHitOracle A n))
      (fun A n => ProbComp.eval (singleUserOracleGame (fun _ => pure []) nullBitOracle A n))
      Game.WithinQueries (fun n q => q * ((2 : ℝ≥0) ^ n)⁻¹) := by
  intro n q A hq
  have hcl := ProbOracleComp.closeTo_run_of_isQueryBounded
    (rareHitOracle n []) (nullBitOracle n []) hq (closeTo_rareHitOracle n [])
  have hcast : (q : ℝ≥0∞) * (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0∞) =
      ((q * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.coe_mul, ENNReal.coe_inv]
  rw [hcast] at hcl
  simpa only [singleUserOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
    Game.closeTo_iff_advantage_le.mp hcl

/-- Positive witness: `indistinguishableWithin_muOracleGame_queries` lifts the single-user
`WithinQueries` bound `q / 2 ^ n` on `rareHitOracle` vs. `nullBitOracle` (with no reply-length cap)
to a `5`-user concrete bound `5 * (q / 2 ^ n)` with non-trivial concrete evaluation
`5 * (2 / 2 ^ 6) < 1`. -/
theorem concrete_muOracle_withinQueries_witness :
    Game.IndistinguishableWithin
      (fun A n =>
        ProbComp.eval (muOracleGame (fun _ => 5) (fun _ => pure []) rareHitOracle A n))
      (fun A n =>
        ProbComp.eval (muOracleGame (fun _ => 5) (fun _ => pure []) nullBitOracle A n))
      Game.WithinQueries (fun n q => ((5 : ℕ) : ℝ≥0) * (q * ((2 : ℝ≥0) ^ n)⁻¹)) ∧
    ((5 : ℕ) : ℝ≥0) * ((2 : ℕ) * ((2 : ℝ≥0) ^ 6)⁻¹) < 1 :=
  ⟨indistinguishableWithin_muOracleGame_queries singleUser_rareHit_withinQueries, by norm_num⟩

/-- Constant-`k`-query distinguisher querying `((), [])` `k` times (reading 1 bit per reply) and
returning `true` iff any reply starts with `true`. -/
private def repeatHitAttack : ℕ → OracleDistinguisher
  | 0 => fun _ _ => pure false
  | k + 1 => fun n aux => do
      let r ← List.take 1 <$> ProbOracleComp.query ((), [])
      let rest ← repeatHitAttack k n aux
      return (r.headD false || rest)

private theorem isOraclePPT_repeatHitAttack (k : ℕ) :
    IsOraclePPT encBool (repeatHitAttack k) := by
  induction k with
  | zero => exact (ComputableInPolyTime.const false).isOraclePPTOn.isOraclePPT
  | succ k ih =>
    have hq : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
        (fun _ : ℕ × List Bool =>
          List.take 1 <$> ProbOracleComp.query ((), ([] : List Bool))) :=
      IsOraclePPTOn.query_take () (ComputableInPolyTime.const ([] : List Bool))
        (ComputableInPolyTime.const 1)
    have hrest : IsOraclePPTOn (Operation := Unit)
        (encProd (encProd encUnary encBits) encBits) encBool
        (fun p : (ℕ × List Bool) × List Bool => repeatHitAttack k p.1.1 p.1.2) :=
      ih.on.preprocess (ComputableInPolyTime.fst (encProd encUnary encBits) encBits)
    have hor : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × Bool => q.1.2.headD false || q.2)
        (encProd (encProd (encProd encUnary encBits) encBits) encBool) encBool := by
      realize_ppt
    exact IsOraclePPTOn.isOraclePPT (hq.bind_with (hrest.bind_with hor.isOraclePPTOn))

private theorem eval_singleUser_null_repeatHitAttack (k n : ℕ) :
    ProbComp.eval (singleUserOracleGame (fun _ => pure []) nullBitOracle (repeatHitAttack k) n) =
      PMF.pure false := by
  induction k with
  | zero => simp [singleUserOracleGame, repeatHitAttack]
  | succ k ih =>
    simp only [singleUserOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at ih ⊢
    simp [repeatHitAttack, nullBitOracle, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ih]

private theorem eval_singleUser_rareHit_repeatHitAttack_false (k n : ℕ) :
    ProbComp.eval (singleUserOracleGame (fun _ => pure []) rareHitOracle (repeatHitAttack k) n)
        false =
      (1 - ((2 : ℝ≥0∞) ^ n)⁻¹) ^ k := by
  induction k with
  | zero => simp [singleUserOracleGame, repeatHitAttack]
  | succ k ih =>
    simp only [singleUserOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at ih ⊢
    simp only [repeatHitAttack, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, eval_rareHitOracle, PMF.bind_map, PMF.bind_apply, Function.comp_def]
    have hsum : ∀ b : BitString n,
        (∑' a : Bool,
          (ProbComp.eval ((repeatHitAttack k n []).run (rareHitOracle n []))) a *
            (PMF.pure (decide (b = fun _ => true) || a)) false) =
          if b = fun _ => true then 0 else (1 - ((2 : ℝ≥0∞) ^ n)⁻¹) ^ k := by
      intro b
      by_cases hb : b = fun _ => true
      · simp [hb]
      · simp [hb, ih]
    simp_rw [List.take_succ_cons, List.take_zero, List.headD_cons, hsum]
    rw [tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun b : BitString n => ¬ b = fun _ => true).card =
        2 ^ n - 1 := by
      have hfilt : (Finset.univ.filter fun b : BitString n => b = fun _ => true) =
          {fun _ => true} := by
        ext b
        simp
      rw [Finset.filter_not, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_singleton, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have hmul : ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 ^ n - 1 : ℕ) : ℝ≥0∞) * (1 - ((2 : ℝ≥0∞) ^ n)⁻¹) ^ k) =
        (((2 ^ n - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) * (1 - ((2 : ℝ≥0∞) ^ n)⁻¹) ^ k := by
      ring
    rw [hmul, pow_succ']
    congr 1
    refine ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) ?_
    calc
      ((2 ^ n - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ + ((2 : ℝ≥0∞) ^ n)⁻¹
        = (((2 ^ n - 1 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by ring
      _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
          congr 1
          exact_mod_cast Nat.sub_add_cancel hpos
      _ = 1 := by
          rw [Nat.cast_pow, Nat.cast_ofNat,
            ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
              (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- Negative witness: instantiating `Game.IndistinguishableWithError` with `IsOraclePPT encBool`
collapses even on the `q / 2 ^ n`-statistically-close `rareHitOracle` vs. `nullBitOracle` pair,
refuting every concrete error bound `ε` with `ε n₀ < 1` at any parameter `n₀`. -/
theorem not_indistinguishableWithError_singleUser_rareHit_isOraclePPT (n₀ : ℕ) {ε : ℕ → ℝ≥0}
    (hε : ε n₀ < 1) :
    ¬ Game.IndistinguishableWithError
        (fun A n => ProbComp.eval (singleUserOracleGame (fun _ => pure []) rareHitOracle A n))
        (fun A n => ProbComp.eval (singleUserOracleGame (fun _ => pure []) nullBitOracle A n))
        (IsOraclePPT encBool) ε := by
  intro hind
  have hbase_lt : (1 - ((2 : ℝ≥0) ^ n₀)⁻¹ : ℝ≥0) < 1 :=
    tsub_lt_self zero_lt_one (inv_pos.mpr (pow_pos two_pos n₀))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (tsub_pos_of_lt hε) hbase_lt
  have hle := hind (repeatHitAttack k) (isOraclePPT_repeatHitAttack k) n₀
  dsimp only at hle
  rw [eval_singleUser_null_repeatHitAttack, Game.advantage_pure_false] at hle
  have hfail : (1 : ℝ≥0) - ε n₀ ≤ (1 - ((2 : ℝ≥0) ^ n₀)⁻¹) ^ k := by
    have h1 := tsub_le_tsub_left hle 1
    rw [← Game.failProbability_eq, Game.failProbability,
      eval_singleUser_rareHit_repeatHitAttack_false, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)),
      ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
      at h1
    exact h1
  exact not_lt_of_ge hfail hk

end CslibFrontierTests.Crypto.MultiUser
