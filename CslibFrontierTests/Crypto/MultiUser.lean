/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Game.MultiUser.EncryptThenMAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Basic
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
     (refuting `CiphertextIntegrityMU`).
   * `brokenAcceptSignature` (`WordSignatureScheme`): an oracle-PPT attacker achieves exact
     `EUF-CMA-MU` success probability `= 1` (refuting `EUFCMAMU`).
   * `brokenAcceptMAC` (`MACScheme`): an oracle-PPT attacker achieves exact `SUF-CMA-MU` success
     probability `= 1` (refuting `SUFCMAMU`).
   * `brokenKEMKeyGen` / `brokenKEMEncaps`: a PPT attacker achieves exact `KEM-MU` advantage `= 1`
     (refuting `KEMINDCPAMU`).
3. **Concrete non-trivial parameter regime evaluation** instantiating
   `indistinguishableWithError_muSampleGame` on two genuinely distinct PPT samplers
   (`rareOneBitSampler` vs. `alwaysFalseBitSampler`, single-user TV distance `1 / 128`, 10-user
   bound `10 * (1 / 128) = 5 / 64 < 1`).
-/

public section

namespace CslibFrontierTests.Crypto.MultiUser

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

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

/-- Concrete instantiation of `indistinguishableWithError_muSampleGame` on two genuinely distinct
samplers (`rareOneBitSampler` vs. `alwaysFalseBitSampler`, single-user TV distance `1 / 128`) at
`users = 10`, yielding concrete non-trivial 10-user bound `10 * (1 / 128) = 5 / 64 < 1`. -/
theorem concrete_muSample_regime_witness :
    Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (muSampleGame (fun _ => 10) rareOneBitSampler D n))
      (fun D n => ProbComp.eval (muSampleGame (fun _ => 10) alwaysFalseBitSampler D n))
      (IsPPT encBool) (fun _ => ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128)) ∧
    ((10 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 128) < 1 := by
  refine ⟨indistinguishableWithError_muSampleGame (users := fun _ => 10)
    (ComputableInPolyTime.const 10) ?_ ?_ (fun D _ n => eval_rareOneBitSampler_bind_advantage D n),
    by norm_num⟩
  · have hall : ComputableInPolyTime (fun bs : List Bool => [bs.all id]) encBits encBits := by
      have h1 : ComputableInPolyTime (fun bs : List Bool => !bs.contains false)
          encBits encBool := by
        realize_ppt
      have h2 : (fun bs : List Bool => [bs.all id]) = fun bs => [!bs.contains false] := by
        funext bs
        congr 1
        induction bs with
        | nil => rfl
        | cons b rest ih => cases b <;> simp [ih]
      rw [h2]
      realize_ppt
    have h7 : IsPPTOn encUnary encBits (fun _ : ℕ => BitString.sampleList 7) := by
      realize_ppt
    exact h7.bind_with (hall.comp (ComputableInPolyTime.snd encUnary encBits)).isPPTOn
  · exact (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn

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

end CslibFrontierTests.Crypto.MultiUser
