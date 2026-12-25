/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.CPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Ciphertext Integrity, Authenticated Encryption, and Chosen-Ciphertext Security Games

This module defines the ciphertext-integrity (`ciGame`, `CiphertextIntegrity`, `ciOneTimeGame`,
`OneTimeCiphertextIntegrity`), authenticated-encryption (`AuthenticatedEncryption`,
`OneTimeAuthenticatedEncryption`), and adaptive/one-time chosen-ciphertext security (`ccaGame`,
`INDCCA`, `ccaOneTimeGame`, `OneTimeINDCCA`) games for `SymmetricCipher`, together with their
strict-PPT experiment certificates and multi-query-to-one-time query-limiting reductions
([BonehShoup2023], Sections 9.1 and 9.2.2, Attack Games 9.1–9.2, Definitions 9.1–9.6, printed
pp. 358–363).

## Main definitions

* `Cslib.Crypto.SymmetricCipher.ciEncryptionOracle`, `ciGame`, `ciEncryptionOracleOn`, `ciGameOn`,
  `CiphertextIntegrity`, `AuthenticatedEncryption`: multi-query ciphertext integrity, admission
  policy variants, and authenticated encryption.
* `Cslib.Crypto.SymmetricCipher.oneTimeCIEncryptionOracle`, `ciOneTimeGame`,
  `OneTimeCiphertextIntegrity`, `ciOneTimeFilterHandler`, `ciLimitToOneQuery`,
  `OneTimeAuthenticatedEncryption`: one-time ciphertext integrity, query-limiting reduction, and
  one-time authenticated encryption.
* `Cslib.Crypto.SymmetricCipher.ccaOracle`, `ccaGame`, `ccaOracleOn`, `ccaGameOn`, `INDCCA`:
  adaptive chosen-ciphertext oracle, experiment, admission-policy family, and security predicate.
* `Cslib.Crypto.SymmetricCipher.oneTimeCCAOracle`, `ccaOneTimeGame`, `OneTimeINDCCA`,
  `ccaOneTimeFilterHandler`, `ccaLimitToOneEncryptionQuery`: one-time CCA oracle, experiment,
  security predicate, and query-limiting reduction.

## Main results

* `Cslib.Crypto.SymmetricCipher.isPPTOn_run_loggingEncryptionOracle`, `isPPTOn_ciGame`,
  `isPPT_ciGame`, `isPPTOn_ciOneTimeGame`, `isPPT_ciOneTimeGame`, `isPPTOn_ccaGame`,
  `isPPT_ccaGame`, `isPPTOn_ccaOneTimeGame`, `isPPT_ccaOneTimeGame`: strict-PPT certificates for
  the multi-query and one-time CI and CCA experiments.
* `Cslib.Crypto.SymmetricCipher.CiphertextIntegrity.oneTimeCiphertextIntegrity`,
  `Cslib.Crypto.SymmetricCipher.AuthenticatedEncryption.oneTimeAuthenticatedEncryption`,
  `Cslib.Crypto.SymmetricCipher.INDCCA.oneTimeINDCCA`: multi-query security implies the
  corresponding one-time security notion.

## Implementation notes

* **Encryption-admission policies (`allow : List (List Bool) → Bool`)**: the full-query and
  one-time CI and CCA games differ only in whether an encryption query is answered unconditionally
  (`fun _ => true`) or only while the ciphertext log is empty (`List.isEmpty`). Factoring both
  oracles and games through `ciEncryptionOracleOn`, `ciGameOn`, `ccaOracleOn`, and `ccaGameOn` lets
  `Authenticated.AEImpliesCCA` prove Theorem 9.1 once for both regimes.
* **Shared one-time log-filter simulation**: `oneTimeLogFilterStep` proves the single-step
  simulation coupling a `Bool` "already queried" flag with a ciphertext log for both
  `eval_ciGame_ciLimitToOneQuery` and `eval_ccaGame_ccaLimitToOneEncryptionQuery`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Chapter 9, Sections 9.1 and 9.2.2 (pp. 357–363).
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Single-step simulation coupling a `Bool` "already queried" flag with a ciphertext log:
forwarding at most one admitted query through an outer logging oracle (truncating replies to
`ctBound`) matches the one-time logging oracle directly. -/
private theorem oneTimeLogFilterStep {Op : Type} (op : Op)
    (accept : List Bool → Bool) (enc : List Bool → ProbComp (List Bool)) (ctBound : ℕ)
    (oOuter : Op × List Bool → StateT (List (List Bool)) PMF (List Bool))
    (hoOuter : ∀ w e, oOuter (op, w) e =
      ProbComp.eval (if accept w then do
        let ct ← enc w
        return (ct, ct :: e)
      else return ([], e)))
    (hbound : ∀ w, accept w = true →
      ∀ ct ∈ (ProbComp.eval (enc w)).support, ct.length ≤ ctBound)
    (w : List Bool) (queried : List (List Bool)) :
    (ProbComp.eval (if queried.isEmpty && accept w then do
        let ct ← enc w
        return (ct, [ct])
      else return ([], queried))).map (fun p => (p.1, (!p.2.isEmpty, p.2))) =
    (ProbOracleComp.runWith oOuter
      (if !(!queried.isEmpty) && accept w then
        (fun ct => (ct, true)) <$> (List.take ctBound <$> ProbOracleComp.query (op, w))
       else pure ([], !queried.isEmpty)) queried).map
      (fun ⟨⟨a, u'⟩, e'⟩ => (a, u', e')) := by
  cases queried with
  | cons _ _ =>
    simp [runWith_norm, pmf_norm]
  | nil =>
    cases ha : accept w
    · simp [runWith_norm, pmf_norm]
    · simp only [List.isEmpty_nil, Bool.not_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      simp only [Functor.map_map, runWith_norm, hoOuter, ha, ↓reduceIte, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
      simp [List.take_of_length_le (hbound w ha ct hct)]

/-! ### Ciphertext Integrity and Authenticated Encryption (`ciGame`, `CiphertextIntegrity`,
`AuthenticatedEncryption`) -/

/-- Stateful encryption oracle for the ciphertext-integrity game ([BonehShoup2023], Section 9.1,
Attack Game 9.1): if `request.2.length == n`, encrypt `request.2` under `k`, prepend the resulting
ciphertext to `queriedCiphertexts`, and return it; otherwise return `[]` without modifying the
ciphertext log. -/
noncomputable def ciEncryptionOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.2.length == n then do
      let ct ← E.encrypt n k request.2
      return (ct, ct :: queriedCiphertexts)
    else
      return ([], queriedCiphertexts)

/-- The ciphertext-integrity experiment ([BonehShoup2023], Section 9.1, Attack Game 9.1):
sample `k ← E.keyGen n`, run `adversary n []` with oracle access to `E.ciEncryptionOracle n k`, and
accept when the adversary outputs a candidate ciphertext `ct` that was never returned by the
encryption oracle (`!out.2.contains out.1`) and decrypts without rejection
(`(E.decrypt n k out.1).isSome`).

This is Attack Game 9.1 on the ciphertext space `C = E.ctSpace n`: a candidate outside `C`
decrypts to `none` (`decrypt_eq_none_of_ctSpace_eq_false`) and loses, so the adversary wins
exactly when it outputs a fresh word of `C` that decrypts, which is the source's winning event. The
same holds for `ciOneTimeGame`. -/
noncomputable def ciGame (E : SymmetricCipher) (adversary : CIAdversary) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ciEncryptionOracle n k)) (adversary n [])).run []
  return !out.2.contains out.1 && (E.decrypt n k out.1).isSome

/-! #### Encryption-Admission Policies -/

/-- `ciEncryptionOracle` answering an encryption query only when `allow` admits the current
ciphertext log. -/
noncomputable def ciEncryptionOracleOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (n : ℕ) (k : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if allow queriedCiphertexts && (request.2.length == n) then do
      let ct ← E.encrypt n k request.2
      return (ct, ct :: queriedCiphertexts)
    else
      return ([], queriedCiphertexts)

/-- `ciGame` against `ciEncryptionOracleOn allow`. -/
noncomputable def ciGameOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (adversary : CIAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ciEncryptionOracleOn allow n k)) (adversary n [])).run []
  return !out.2.contains out.1 && (E.decrypt n k out.1).isSome

/-- Running an oracle-PPT adversary against a stateful encryption oracle gated by
`allow log && (request.2.length == n)` that encrypts `request.2` and prepends
`logEntry request.2 ct` to the word log is uniformly strict PPT in `(n, k)` whenever `allow` and
`logEntry` are computable in polynomial time. -/
theorem isPPTOn_run_loggingEncryptionOracle (E : SymmetricCipher)
    {β : Type} {encOut : β ↪ List Bool}
    {allow : List (List Bool) → Bool}
    (hallow : ComputableInPolyTime allow (encList encBits) encBool)
    {logEntry : List Bool → List Bool → List Bool}
    (hlogEntry : ComputableInPolyTime (fun p : List Bool × List Bool => logEntry p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit β}
    (hadversary : IsOraclePPT encOut adversary) :
    IsPPTOn (encProd encUnary encBits) (encProd encOut (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (fun (request : Unit × List Bool) (log : List (List Bool)) =>
              if allow log && (request.2.length == caller.1) then do
                let ct ← E.encrypt caller.1 caller.2 request.2
                return (ct, logEntry request.2 ct :: log)
              else
                return ([], log)))
          (adversary caller.1 [])).run []) := by
  -- Extract polynomial output-length caps for `E.encrypt` and `logEntry` to bound per-query log
  -- growth.
  obtain ⟨c, d, hlen⟩ := E.encrypt_ppt.length_le
  obtain ⟨c₂, d₂, hlogLen⟩ := hlogEntry.polyBounded_length.exists_le
  let growth (caller : ℕ × List Bool) (query : List Bool) : ℕ :=
    2 * (c₂ * (2 * query.length +
      c * (2 * caller.1 + 2 * caller.2.length + query.length + 4) ^ d + 3) ^ d₂) + 2
  apply hadversary.run_interpret_preprocess_of_bounded_growth
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List (List Bool)))
    (growth := growth)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly [growth])
  -- Verify that each oracle step increases the encoded log length by at most `growth`.
  intro caller request queried _ result hresult
  supp_cases hresult [apply_ite ProbComp.eval] with ⟨-, ct, hct, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · have hctLen := hlen (caller.1, caller.2, request.2) ct hct
    have hEntry := hlogLen (request.2, ct)
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
      at hctLen hEntry
    have hbound : ct.length ≤ c * (2 * caller.1 + 2 * caller.2.length + request.2.length + 4) ^ d :=
      hctLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by lia) d))
    have hEntryBound : (logEntry request.2 ct).length ≤
        c₂ * (2 * request.2.length +
          c * (2 * caller.1 + 2 * caller.2.length + request.2.length + 4) ^ d + 3) ^ d₂ :=
      hEntry.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by lia) d₂))
    exact ⟨trivial, by enc_len [growth]⟩
  · exact ⟨trivial, Nat.le_add_right _ _⟩

/-- Running an oracle-PPT CI adversary against `ciEncryptionOracle` is uniformly strict PPT in
`(n, k)`. -/
@[program_certificate]
theorem isPPTOn_run_ciEncryptionOracle (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.ciEncryptionOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  E.isPPTOn_run_loggingEncryptionOracle (allow := fun _ => true) (by fun_prop)
    (logEntry := fun _ ct => ct) (by fun_prop) hadversary

/-- The ciphertext-integrity experiment is uniformly strict PPT in the unary security parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_ciGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn encUnary encBool (E.ciGame adversary) := by
  have _ := E.isPPTOn_run_ciEncryptionOracle hadversary
  realize_ppt [ciGame]

/-- The ciphertext-integrity experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_ciGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPT encBool (fun n _ => E.ciGame adversary n) :=
  ((E.isPPTOn_ciGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Ciphertext integrity (`CiphertextIntegrity`, or CI) for a symmetric cipher
([BonehShoup2023], Section 9.1, Attack Game 9.1 and Definition 9.1): every uniform strict
`IsOraclePPT encBits` adversary has negligible probability of outputting a fresh valid
ciphertext. -/
def CiphertextIntegrity (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.ciGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

/-- Authenticated encryption (`AuthenticatedEncryption`, or AE-security) for a symmetric cipher
([BonehShoup2023], Section 9.1, Definition 9.2): the cipher satisfies both `INDCPA` and
`CiphertextIntegrity`. -/
def AuthenticatedEncryption (E : SymmetricCipher) : Prop :=
  E.INDCPA ∧ E.CiphertextIntegrity

/-- Stateful one-time encryption oracle for the one-time ciphertext-integrity game
([BonehShoup2023], Section 9.1.1, Definition 9.3, printed p. 360): if no ciphertext has been
returned yet (`queriedCiphertexts.isEmpty`) and `request.2.length == n`, encrypt `request.2` under
`k`, record `[ct]`, and return `ct`; otherwise return `[]` without modifying
`queriedCiphertexts`. -/
noncomputable def oneTimeCIEncryptionOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if queriedCiphertexts.isEmpty && (request.2.length == n) then do
      let ct ← E.encrypt n k request.2
      return (ct, [ct])
    else
      return ([], queriedCiphertexts)

/-- The one-time ciphertext-integrity experiment ([BonehShoup2023], Section 9.1.1,
Definition 9.3, printed p. 360): sample `k ← E.keyGen n`, run `adversary n []` with oracle access
to `E.oneTimeCIEncryptionOracle n k`, and accept when the adversary outputs a candidate ciphertext
`ct` that was not returned by the encryption oracle (`!out.2.contains out.1`) and decrypts without
rejection (`(E.decrypt n k out.1).isSome`). -/
noncomputable def ciOneTimeGame (E : SymmetricCipher) (adversary : CIAdversary) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.oneTimeCIEncryptionOracle n k)) (adversary n [])).run []
  return !out.2.contains out.1 && (E.decrypt n k out.1).isSome

/-- `oneTimeCIEncryptionOracle` is `ciEncryptionOracleOn` under the policy `List.isEmpty`. -/
theorem oneTimeCIEncryptionOracle_eq_on (E : SymmetricCipher) :
    E.oneTimeCIEncryptionOracle = E.ciEncryptionOracleOn List.isEmpty := by
  funext n k request queried
  cases queried <;> rfl

/-- `ciOneTimeGame` is `ciGameOn` under the policy `List.isEmpty`. -/
theorem ciOneTimeGame_eq_on (E : SymmetricCipher) : E.ciOneTimeGame = E.ciGameOn List.isEmpty := by
  funext adversary n
  simp only [ciOneTimeGame, ciGameOn, oneTimeCIEncryptionOracle_eq_on]

/-- Running an oracle-PPT CI adversary against `oneTimeCIEncryptionOracle` is uniformly strict PPT
in `(n, k)`. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeCIEncryptionOracle (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.oneTimeCIEncryptionOracle caller.1 caller.2)) (adversary caller.1 [])).run []) := by
  rw [oneTimeCIEncryptionOracle_eq_on]
  exact E.isPPTOn_run_loggingEncryptionOracle (allow := List.isEmpty) (by fun_prop)
    (logEntry := fun _ ct => ct) (by fun_prop) hadversary

/-- The one-time ciphertext-integrity experiment is uniformly strict PPT in the unary security
parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_ciOneTimeGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn encUnary encBool (E.ciOneTimeGame adversary) := by
  have _ := E.isPPTOn_run_oneTimeCIEncryptionOracle hadversary
  realize_ppt [ciOneTimeGame]

/-- The one-time ciphertext-integrity experiment is uniformly strict PPT, independently of unused
auxiliary input. -/
@[program_certificate]
theorem isPPT_ciOneTimeGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPT encBool (fun n _ => E.ciOneTimeGame adversary n) :=
  ((E.isPPTOn_ciOneTimeGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- One-time ciphertext integrity (`OneTimeCiphertextIntegrity`, or 1CI) for a symmetric cipher
([BonehShoup2023], Section 9.1.1, Definition 9.3, printed p. 360): every uniform strict
`IsOraclePPT encBits` adversary has negligible probability of outputting a fresh valid ciphertext
in `ciOneTimeGame`. -/
def OneTimeCiphertextIntegrity (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.ciOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

/-- One-time authenticated encryption (`OneTimeAuthenticatedEncryption`, or `1AE`-security) for a
symmetric cipher ([BonehShoup2023], Section 9.1.1, Definition 9.4, printed p. 360): the cipher
satisfies both `OneTimeINDCPA` (semantic security under a single encryption query) and
`OneTimeCiphertextIntegrity`. -/
def OneTimeAuthenticatedEncryption (E : SymmetricCipher) : Prop :=
  E.OneTimeINDCPA ∧ E.OneTimeCiphertextIntegrity

/-- Ciphertext integrity gives negligible winning probability in `ciGame` for every oracle-PPT CI
adversary. -/
theorem CiphertextIntegrity.negligible {E : SymmetricCipher} (h : E.CiphertextIntegrity)
    (adversary : CIAdversary) (hadversary : IsOraclePPT encBits adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (E.ciGame adversary n))) := by
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- Establish `CiphertextIntegrity` by bounding every oracle-PPT CI adversary's winning
probability. -/
theorem CiphertextIntegrity.of_negligible {E : SymmetricCipher}
    (h : ∀ adversary, IsOraclePPT encBits adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (E.ciGame adversary n)))) :
    E.CiphertextIntegrity := by
  intro adversary hadversary
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- One-time ciphertext integrity gives negligible winning probability in `ciOneTimeGame` for every
oracle-PPT CI adversary. -/
theorem OneTimeCiphertextIntegrity.negligible {E : SymmetricCipher}
    (h : E.OneTimeCiphertextIntegrity) (adversary : CIAdversary)
    (hadversary : IsOraclePPT encBits adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (E.ciOneTimeGame adversary n))) := by
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- Establish `OneTimeCiphertextIntegrity` by bounding every oracle-PPT CI adversary's winning
probability in `ciOneTimeGame`. -/
theorem OneTimeCiphertextIntegrity.of_negligible {E : SymmetricCipher}
    (h : ∀ adversary, IsOraclePPT encBits adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (E.ciOneTimeGame adversary n)))) :
    E.OneTimeCiphertextIntegrity := by
  intro adversary hadversary
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- Stateful filter handler that forwards at most one valid `n`-bit CI encryption query to an
external multi-query CI encryption oracle (truncating replies to `ctBound`). -/
noncomputable def ciOneTimeFilterHandler (n ctBound : ℕ) (request : Unit × List Bool) :
    StateT Bool (FunctionOracleComp Unit) (List Bool) :=
  fun alreadyQueried =>
    if !alreadyQueried && (request.2.length == n) then
      (fun ct => (ct, true)) <$> (List.take ctBound <$> ProbOracleComp.query ((), request.2))
    else
      pure ([], alreadyQueried)

/-- Reduction from `ciOneTimeGame` to `ciGame`: run `adversary n []` against
`ciOneTimeFilterHandler n (ctBound n)` starting from `alreadyQueried = false`. -/
noncomputable def ciLimitToOneQuery (ctBound : ℕ → ℕ) (adversary : CIAdversary) : CIAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ciOneTimeFilterHandler n (ctBound n)))
      (adversary n [])).run false
    return out.1

/-- `ciLimitToOneQuery` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ciLimitToOneQuery {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : CIAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT encBits (ciLimitToOneQuery ctBound adversary) :=
  isOraclePPT_oneTimeFilter (accept := fun n req => req.length == n) (post := id)
    (by fun_prop) hctBound (by fun_prop) hadversary

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages,
running `ciLimitToOneQuery ctBound adversary` in `ciGame` has the exact same output distribution as
`ciOneTimeGame adversary`. -/
theorem eval_ciGame_ciLimitToOneQuery (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CIAdversary) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.ciGame (ciLimitToOneQuery ctBound adversary) n) =
      ProbComp.eval (E.ciOneTimeGame adversary n) := by
  simp only [ciGame, ciOneTimeGame, ciLimitToOneQuery, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := ProbOracleComp.runWith_run_interpret_map
    (ciOneTimeFilterHandler n (ctBound n))
    (fun q s => ProbComp.eval (E.ciEncryptionOracle n k q s))
    (fun q s => ProbComp.eval (E.oneTimeCIEncryptionOracle n k q s))
    (fun queried => !queried.isEmpty) id
    (fun request queried => by
      simpa only [StateT.run, oneTimeCIEncryptionOracle, ciOneTimeFilterHandler, id_eq] using
        oneTimeLogFilterStep () (·.length == n) (E.encrypt n k) (ctBound n)
          (fun q s => ProbComp.eval (E.ciEncryptionOracle n k q s)) (fun _ _ => rfl)
          (fun w hw ct hct => hctBound k hk w (beq_iff_eq.mp hw) ct hct) request.2 queried)
    (adversary n []) []
  dsimp only [List.isEmpty, not, id_eq] at hsim
  rw [hsim]
  simp only [PMF.bind_map, Function.comp_def]

/-- Multi-query `CiphertextIntegrity` implies `OneTimeCiphertextIntegrity`. -/
theorem CiphertextIntegrity.oneTimeCiphertextIntegrity {E : SymmetricCipher}
    (hci : E.CiphertextIntegrity) : E.OneTimeCiphertextIntegrity := by
  apply OneTimeCiphertextIntegrity.of_negligible
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hneg := hci.negligible (ciLimitToOneQuery ctBound adversary)
    (isOraclePPT_ciLimitToOneQuery hctBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  rw [eval_ciGame_ciLimitToOneQuery E ctBound adversary n (hctBound n)]

/-- Multi-query `AuthenticatedEncryption` implies `OneTimeAuthenticatedEncryption`. -/
theorem AuthenticatedEncryption.oneTimeAuthenticatedEncryption {E : SymmetricCipher}
    (h : E.AuthenticatedEncryption) : E.OneTimeAuthenticatedEncryption :=
  ⟨h.1.oneTimeINDCPA, h.2.oneTimeCiphertextIntegrity⟩

/-! ### Adaptive and One-Time Chosen-Ciphertext Security (`ccaGame`, `INDCCA`) -/

/-- Stateful two-channel oracle for the adaptive chosen-ciphertext experiment
([BonehShoup2023], Section 9.2.2, Attack Game 9.2):
* On an encryption query `(false, req)`: decode `m0 = undelimit req` and `m1 = dropDelimited req`;
  if both have length `n`, encrypt `if bit then m1 else m0` under `k`, prepend the resulting
  ciphertext `ct` to `queriedCiphertexts`, and return `ct`; otherwise return `[]`.
* On a decryption query `(true, ct)`: if `queriedCiphertexts.contains ct` is `true`, return `[]`
  (prohibited challenge ciphertext); otherwise return `encSilentOption encBits (E.decrypt n k ct)`.

Attack Game 9.2 takes decryption queries from the ciphertext space `C = E.ctSpace n`. A query
outside `C` is answered here with the rejection `[] = encSilentOption encBits none`
(`decrypt_eq_none_of_ctSpace_eq_false`), and a query inside `C` as in the source, so an adversary
that asks only the source's queries sees the source's oracle and `INDCCA` implies CCA security on
`C`. Conversely, when `C` is efficiently recognizable, as [BonehShoup2023], Definition 2.10
requires, an adversary can answer its queries outside `C` itself, so CCA security on `C` implies
`INDCCA`. The same holds for `oneTimeCCAOracle`. -/
noncomputable def ccaOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool) (bit : Bool)
    (request : Bool × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      if queriedCiphertexts.contains request.2 then
        return ([], queriedCiphertexts)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

/-- The adaptive chosen-ciphertext experiment ([BonehShoup2023], Section 9.2.2, Attack Game 9.2):
sample `k ← E.keyGen n` and run `adversary n []` against `E.ccaOracle n k bit`. -/
noncomputable def ccaGame (E : SymmetricCipher) (adversary : CCAAdversary) (bit : Bool) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ccaOracle n k bit)) (adversary n [])).run []
  return out.1

/-- `ccaOracle` answering an encryption query only when `allow` admits the current ciphertext
log. -/
noncomputable def ccaOracleOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (n : ℕ) (k : List Bool) (bit : Bool) (request : Bool × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      if queriedCiphertexts.contains request.2 then
        return ([], queriedCiphertexts)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if allow queriedCiphertexts && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

/-- `ccaGame` against `ccaOracleOn allow`. -/
noncomputable def ccaGameOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ccaOracleOn allow n k bit)) (adversary n [])).run []
  return out.1

/-- Running an oracle-PPT CCA adversary against `ccaOracleOn allow` is uniformly strict PPT in
`(n, k)` for each challenge bit `bit` when the policy is computable in polynomial time. -/
private theorem isPPTOn_run_ccaOracleOn (E : SymmetricCipher) {allow : List (List Bool) → Bool}
    (hallow : ComputableInPolyTime allow (encList encBits) encBool) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.ccaOracleOn allow caller.1 caller.2 bit)) (adversary caller.1 [])).run []) := by
  -- Only admitted encryption queries grow the ciphertext log, and their plaintexts have length
  -- `caller.1`, giving a uniform per-query log-growth bound.
  obtain ⟨ce, de, hlenEnc⟩ := E.encrypt_ppt.length_le
  let growth (caller : ℕ × List Bool) (_ : List Bool) : ℕ :=
    2 * (ce * (3 * caller.1 + 2 * caller.2.length + 4) ^ de) + 2
  apply hadversary.run_interpret_preprocess_of_bounded_growth
    (operationEncoding := encBool)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List (List Bool)))
    (growth := growth)
    (by realize_ppt) (by cases bit <;> realize_ppt [ccaOracleOn]) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly [growth])
  intro caller request queried _ result hresult
  supp_cases hresult [ccaOracleOn, apply_ite ProbComp.eval] with
    ⟨-, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ | ⟨-, ⟨hcond, ct, hct, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩
  · exact ⟨trivial, Nat.le_add_right _ _⟩
  · exact ⟨trivial, Nat.le_add_right _ _⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨-, hm0⟩, hm1⟩ := hcond
    have hmb : (if bit then dropDelimited request.2 else undelimit request.2).length = caller.1 :=
      Bool.casesOn bit hm0 hm1
    have hctLen := hlenEnc (caller.1, caller.2,
      if bit then dropDelimited request.2 else undelimit request.2) ct hct
    have hbound : ct.length ≤ ce * (3 * caller.1 + 2 * caller.2.length + 4) ^ de :=
      hctLen.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len [hmb]) de))
    exact ⟨trivial, by enc_len [growth]⟩
  · exact ⟨trivial, Nat.le_add_right _ _⟩

/-- Running an oracle-PPT CCA adversary against `ccaOracle` is uniformly strict PPT in `(n, k)` for
each challenge bit `bit`. -/
@[program_certificate]
theorem isPPTOn_run_ccaOracle (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.ccaOracle caller.1 caller.2 bit)) (adversary caller.1 [])).run []) :=
  E.isPPTOn_run_ccaOracleOn (allow := fun _ => true) (by fun_prop) hadversary bit

/-- The adaptive CCA experiment is uniformly strict PPT in the unary security parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_ccaGame (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn encUnary encBool (E.ccaGame adversary bit) := by
  have _ := E.isPPTOn_run_ccaOracle hadversary bit
  realize_ppt [ccaGame]

/-- The adaptive CCA experiment is uniformly strict PPT, independently of unused auxiliary input. -/
@[program_certificate]
theorem isPPT_ccaGame (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPT encBool (fun n _ => E.ccaGame adversary bit n) :=
  ((E.isPPTOn_ccaGame hadversary bit).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Adaptive chosen-ciphertext security (`INDCCA`, or CCA-security) for a symmetric cipher
([BonehShoup2023], Section 9.2.2, Attack Game 9.2 and Definition 9.5, printed p. 362): every
uniform strict `IsOraclePPT encBool` CCA adversary has negligible advantage between
`E.ccaGame adversary false` and `E.ccaGame adversary true`.

In [BonehShoup2023], Section 9.2.2, Definition 9.5 defines adaptive multi-query CCA security,
whereas one-time CCA security (`OneTimeINDCCA`, or `1CCA`) is defined in Definition 9.6
(printed p. 363). -/
def INDCCA (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
    (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
    (IsOraclePPT encBool)

/-- Stateful two-channel oracle for the one-time adaptive chosen-ciphertext experiment
([BonehShoup2023], Section 9.2.2, Attack Game 9.2 and Definition 9.6, printed pp. 362–363):
* On an encryption query `(false, req)`: decode `m0 = undelimit req` and `m1 = dropDelimited req`;
  if no challenge ciphertext has been returned yet (`queriedCiphertexts.isEmpty`) and both messages
  have length `n`, encrypt `if bit then m1 else m0` under `k`, record `[ct]`, and return `ct`;
  otherwise return `[]`.
* On a decryption query `(true, ct)`: if `queriedCiphertexts.contains ct` is `true`, return `[]`
  (prohibited challenge ciphertext); otherwise return
  `encSilentOption encBits (E.decrypt n k ct)`. -/
noncomputable def oneTimeCCAOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool) (bit : Bool)
    (request : Bool × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      if queriedCiphertexts.contains request.2 then
        return ([], queriedCiphertexts)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if queriedCiphertexts.isEmpty && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, [ct])
      else
        return ([], queriedCiphertexts)

/-- The one-time adaptive chosen-ciphertext experiment ([BonehShoup2023], Section 9.2.2,
Attack Game 9.2 and Definition 9.6, printed pp. 362–363): sample `k ← E.keyGen n` and run
`adversary n []` against `E.oneTimeCCAOracle n k bit`. -/
noncomputable def ccaOneTimeGame (E : SymmetricCipher) (adversary : CCAAdversary) (bit : Bool)
    (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.oneTimeCCAOracle n k bit)) (adversary n [])).run []
  return out.1

private theorem oneTimeCCAOracle_eq_on (E : SymmetricCipher) :
    E.oneTimeCCAOracle = E.ccaOracleOn List.isEmpty := by
  funext n k bit request queried
  cases queried <;> rfl

/-- `ccaOneTimeGame` is `ccaGameOn` under the policy `List.isEmpty`. -/
theorem ccaOneTimeGame_eq_on (E : SymmetricCipher) :
    E.ccaOneTimeGame = E.ccaGameOn List.isEmpty := by
  funext adversary bit n
  simp only [ccaOneTimeGame, ccaGameOn, oneTimeCCAOracle_eq_on]

/-- Running an oracle-PPT CCA adversary against `oneTimeCCAOracle` is uniformly strict PPT in
`(n, k)` for each challenge bit `bit`. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeCCAOracle (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.oneTimeCCAOracle caller.1 caller.2 bit)) (adversary caller.1 [])).run []) := by
  rw [oneTimeCCAOracle_eq_on]
  exact E.isPPTOn_run_ccaOracleOn (by fun_prop) hadversary bit

/-- The one-time adaptive CCA experiment is uniformly strict PPT in the unary security parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_ccaOneTimeGame (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn encUnary encBool (E.ccaOneTimeGame adversary bit) := by
  have _ := E.isPPTOn_run_oneTimeCCAOracle hadversary bit
  realize_ppt [ccaOneTimeGame]

/-- The one-time adaptive CCA experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_ccaOneTimeGame (E : SymmetricCipher) {adversary : CCAAdversary}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPT encBool (fun n _ => E.ccaOneTimeGame adversary bit n) :=
  ((E.isPPTOn_ccaOneTimeGame hadversary bit).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- One-time adaptive chosen-ciphertext security (`OneTimeINDCCA`, or `1CCA`-security) for a
symmetric cipher ([BonehShoup2023], Section 9.2.2, Attack Game 9.2 and Definition 9.6,
printed pp. 362-363): every uniform strict `IsOraclePPT encBool` CCA adversary has negligible
advantage between `E.ccaOneTimeGame adversary false` and `E.ccaOneTimeGame adversary true`. -/
def OneTimeINDCCA (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.ccaOneTimeGame adversary false n))
    (fun adversary n => ProbComp.eval (E.ccaOneTimeGame adversary true n))
    (IsOraclePPT encBool)

/-! #### One-Time CCA Encryption-Query Limiter -/

/-- Stateful filter handler that forwards all decryption queries `(true, ct)` (truncating replies to
`decBound n ct`) and at most one valid `n`-bit encryption query `(false, req)` (truncating replies
to `ctBound`) to an external multi-query CCA oracle. -/
noncomputable def ccaOneTimeFilterHandler (n ctBound : ℕ) (decBound : ℕ → List Bool → ℕ)
    (request : Bool × List Bool) : StateT Bool (FunctionOracleComp Bool) (List Bool) :=
  fun alreadyEncrypted =>
    if request.1 then
      (fun reply => (reply, alreadyEncrypted)) <$>
        (List.take (decBound n request.2) <$> ProbOracleComp.query (true, request.2))
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if !alreadyEncrypted && (m0.length == n) && (m1.length == n) then
        (fun ct => (ct, true)) <$>
          (List.take ctBound <$> ProbOracleComp.query (false, request.2))
      else
        pure ([], alreadyEncrypted)

/-- Reduction from `ccaOneTimeGame` to `ccaGame`: run `adversary n []` against
`ccaOneTimeFilterHandler n (ctBound n) decBound` starting from `alreadyEncrypted = false`. -/
noncomputable def ccaLimitToOneEncryptionQuery (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (adversary : CCAAdversary) : CCAAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ccaOneTimeFilterHandler n (ctBound n) decBound))
      (adversary n [])).run false
    return out.1

/-- `ccaLimitToOneEncryptionQuery` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ccaLimitToOneEncryptionQuery {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (ccaLimitToOneEncryptionQuery ctBound decBound adversary) := by
  have _ := hadversary.run_interpret_preprocess_open_of_state_le
    (input := encProd encUnary encBits) (operationEncoding := encBool) (stateEncoding := encBool)
    (handler := fun (caller : ℕ × List Bool) =>
      ccaOneTimeFilterHandler caller.1 (ctBound caller.1) decBound)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => false)
    (by realize_ppt) (by realize_ppt [ccaOneTimeFilterHandler]) (.const false)
    (.const 1) fun _ b => by cases b <;> rfl
  realize_ppt [ccaLimitToOneEncryptionQuery]

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages
and `decBound n ct` bounds all encoded decryption replies
`encSilentOption encBits (E.decrypt n k ct)`, running
`ccaLimitToOneEncryptionQuery ctBound decBound adversary` in `ccaGame` has the exact same output
distribution as `ccaOneTimeGame adversary`. -/
theorem eval_ccaGame_ccaLimitToOneEncryptionQuery (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval (E.ccaGame (ccaLimitToOneEncryptionQuery ctBound decBound adversary) bit n) =
      ProbComp.eval (E.ccaOneTimeGame adversary bit n) := by
  -- Couple `alreadyEncrypted` with `!queried.isEmpty` via `runWith_run_interpret_map`.
  simp only [ccaGame, ccaOneTimeGame, ccaLimitToOneEncryptionQuery,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := ProbOracleComp.runWith_run_interpret_map
    (ccaOneTimeFilterHandler n (ctBound n) decBound)
    (fun q s => ProbComp.eval (E.ccaOracle n k bit q s))
    (fun q s => ProbComp.eval (E.oneTimeCCAOracle n k bit q s))
    (fun queried => !queried.isEmpty) id (fun request queried => ?_) (adversary n []) []
  · dsimp only [List.isEmpty, not, id_eq] at hsim
    rw [hsim]
    simp only [PMF.bind_map, Function.comp_def]
  · cases hreq : request.1
    · -- Encryption query: reuse the shared one-time log-filter step.
      simpa only [StateT.run, oneTimeCCAOracle, ccaOneTimeFilterHandler, hreq, id_eq,
        Bool.false_eq_true, ↓reduceIte, Bool.and_assoc] using
        oneTimeLogFilterStep false
          (fun w => (undelimit w).length == n && (dropDelimited w).length == n)
          (fun w => E.encrypt n k (if bit then dropDelimited w else undelimit w)) (ctBound n)
          (fun q s => ProbComp.eval (E.ccaOracle n k bit q s)) (fun _ _ => rfl)
          (fun w hw ct hct => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hw
            obtain ⟨hm0, hm1⟩ := hw
            have hmb : (if bit then dropDelimited w else undelimit w).length = n :=
              Bool.casesOn bit hm0 hm1
            exact hctBound k hk _ hmb ct hct)
          request.2 queried
    · -- Decryption query: forwarded directly, and truncation by `decBound` is a no-op.
      simp only [oneTimeCCAOracle, ccaOneTimeFilterHandler, ccaOracle, StateT.run, hreq, ↓reduceIte,
        Functor.map_map, runWith_norm]
      split_ifs <;> simp [pmf_norm, List.take_of_length_le (hdecBound k hk request.2)]

/-- Multi-query `INDCCA` security implies one-time `OneTimeINDCCA` security. -/
theorem INDCCA.oneTimeINDCCA {E : SymmetricCipher} (hcca : E.INDCCA) :
    E.OneTimeINDCCA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := E.exists_decryption_length_bound
  have hneg := hcca (ccaLimitToOneEncryptionQuery ctBound decBound adversary)
    (isOraclePPT_ccaLimitToOneEncryptionQuery hctBoundPoly hdecBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  dsimp only
  rw [eval_ccaGame_ccaLimitToOneEncryptionQuery E ctBound decBound adversary false n
      (hctBound n) (hdecBound n),
    eval_ccaGame_ccaLimitToOneEncryptionQuery E ctBound decBound adversary true n
      (hctBound n) (hdecBound n)]

end Cslib.Crypto.SymmetricCipher
