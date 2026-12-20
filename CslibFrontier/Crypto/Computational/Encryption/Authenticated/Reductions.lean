/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.UntilBad.PlantedQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Theorem 9.1 Reductions, All-Reject Hybrid Games, and Query-Budget Preservation

This module defines the query-budget predicates, all-reject hybrid CCA games, and CPA / CI
reductions used in the proof of [BonehShoup2023], Section 9.2.3, Theorem 9.1 (printed pp. 363–365),
together with their strict oracle-PPT certificates, exact CPA distribution equivalences, and
encryption-query preservation theorems.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.IsEncryptionQueryBounded`, `IsDecryptionQueryBounded`: structural
  encryption- and decryption-query budgets on two-channel CCA computations (`Operation = Bool`).
* `Cslib.Crypto.SymmetricCipher.ccaRejectOracle`, `ccaRejectGame`, `ccaRejectOracleOn`,
  `ccaRejectGameOn`, `oneTimeCCARejectOracle`, `ccaOneTimeRejectGame`: all-reject hybrid CCA
  oracles and games (Game 1 of Theorem 9.1) in multi-query, one-time, and admission-policy forms.
* `Cslib.Crypto.SymmetricCipher.ccaToCPAHandler`, `ccaToCPAAdversary`: CPA reduction
  $B_{\mathrm{cpa}}$ rejecting decryption queries locally and forwarding valid encryption queries.
* `Cslib.Crypto.SymmetricCipher.encCCAToCIState`, `ccaToCIHandler`, `ccaToCIAtIndexAdversary`,
  `ccaToCIAdversary`, `ccaToCIHiddenBitAdversary`: CI reduction $B_{\mathrm{ci}}$ guessing a
  decryption-query index via dyadic sampling (and optionally a hidden challenge bit).

## Main results

* `Cslib.Crypto.SymmetricCipher.isEncryptionQueryBounded_of_isQueryBounded`,
  `Cslib.Crypto.SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded`: total query bounds
  imply per-channel encryption and decryption bounds.
* `Cslib.Crypto.SymmetricCipher.isOraclePPT_ccaToCPAAdversary`,
  `Cslib.Crypto.SymmetricCipher.isOraclePPT_ccaToCIAdversary`,
  `Cslib.Crypto.SymmetricCipher.isOraclePPT_ccaToCIHiddenBitAdversary`: strict oracle-PPT
  preservation for the Theorem 9.1 reductions.
* `Cslib.Crypto.SymmetricCipher.eval_cpaGame_ccaToCPAAdversary`,
  `Cslib.Crypto.SymmetricCipher.eval_cpaOneTimeGame_ccaToCPAAdversary`: exact distribution
  equivalences between `cpaGame` / `cpaOneTimeGame` under `ccaToCPAAdversary` and the all-reject
  hybrid games `ccaRejectGame` / `ccaOneTimeRejectGame`.
* `Cslib.Crypto.SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded`,
  `Cslib.Crypto.SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded`,
  `Cslib.Crypto.SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded`,
  `isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded`:
  encryption-query count preservation for every Theorem 9.1 reduction.
* `Cslib.Crypto.AEWithinQueries`, `Cslib.Crypto.aeWithinQueries_of_withinQueries`: separate
  encryption/decryption query budgets `(Qe, Qd)` for `CCAAdversary` on empty auxiliary input.

## Implementation notes

* **Policy-generic CPA simulation**: `runWith_ccaToCPAAdversary_eq` proves the oracle simulation
  between `ccaToCPAAdversary` and `ccaRejectOracleOn allow` once for any admission policy `allow`
  and state projection `proj`, discharging both `eval_cpaGame_ccaToCPAAdversary` (stateless CPA,
  `proj = fun _ => ()`) and `eval_cpaOneTimeGame_ccaToCPAAdversary` (one-time CPA,
  `proj = fun l => !l.isEmpty`).
* **Dyadic index sampling**: `ccaToCIAdversary` draws its target decryption-query index using
  `ProbComp.sampleDyadicIndex (Qd n - 1)` so that the reduction runs in strict polynomial time with
  fair coins.
* **Named state encoding**: `encCCAToCIState` encodes `ProbOracleComp.PlantedState (List Bool)`
  via `enc_structure`, matching `encProd encUnary (encProd encBool encBits)` definitionally.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Chapter 9, Section 9.2.3, Theorem 9.1 (pp. 363–365).
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Per-Channel CCA Query-Budget Predicates -/

/-- Structural encryption-query bound for a two-channel CCA computation (`Operation = Bool`,
where `false` is the encryption channel and `true` is the decryption channel): every execution path
makes at most `Qe` encryption-oracle queries (`(false, _)`), while allowing arbitrary random-coin
queries and decryption-oracle queries ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
printed p. 363). -/
abbrev IsEncryptionQueryBounded {α : Type} (program : FunctionOracleComp Bool α) (Qe : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (fun req : Bool × List Bool => if req.1 then 0 else 1))
    program Qe

/-- Every total-query bound `program.IsQueryBounded Q` implies the encryption-query bound
`IsEncryptionQueryBounded program Q`. -/
theorem isEncryptionQueryBounded_of_isQueryBounded {α : Type}
    {program : FunctionOracleComp Bool α} {Q : ℕ}
    (hq : program.IsQueryBounded Q) :
    IsEncryptionQueryBounded program Q :=
  OracleComp.IsCostBounded.of_le hq fun
    | Sum.inl _ => le_rfl
    | Sum.inr ⟨op, _⟩ => by cases op <;> simp

/-- Structural decryption-query bound for a two-channel CCA computation: every execution path
makes at most `Qd` decryption-oracle queries (`(true, _)`), while allowing arbitrary random-coin
queries and encryption-oracle queries. This is the budget `Q_d` of [BonehShoup2023], Section 9.2.3,
Theorem 9.1, printed p. 363. -/
abbrev IsDecryptionQueryBounded {α : Type} (program : FunctionOracleComp Bool α) (Qd : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (fun req : Bool × List Bool => if req.1 then 1 else 0))
    program Qd

/-- Every total-query bound `program.IsQueryBounded Q` implies the decryption-query bound
`IsDecryptionQueryBounded program Q`. -/
theorem isDecryptionQueryBounded_of_isQueryBounded {α : Type}
    {program : FunctionOracleComp Bool α} {Q : ℕ}
    (hq : program.IsQueryBounded Q) :
    IsDecryptionQueryBounded program Q :=
  OracleComp.IsCostBounded.of_le hq fun
    | Sum.inl _ => le_rfl
    | Sum.inr ⟨op, _⟩ => by cases op <;> simp

/-! ### All-Reject Hybrid CCA Games (Game 1 of Theorem 9.1) -/

/-- Hybrid two-channel oracle for Game 1 in the proof of [BonehShoup2023], Theorem 9.1
(Section 9.2.3, printed pp. 363–364): encryption queries `(false, req)` behave identically to
`ccaOracle`, whereas every decryption query `(true, _)` immediately returns `[]` (rejection) without
invoking `decrypt`. -/
noncomputable def ccaRejectOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool) (bit : Bool)
    (request : Bool × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      return ([], queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

/-- The all-reject hybrid CCA experiment (Game 1 in [BonehShoup2023], Section 9.2.3,
Theorem 9.1): sample `k ← E.keyGen n` and run `adversary n []` against
`E.ccaRejectOracle n k bit`. -/
noncomputable def ccaRejectGame (E : SymmetricCipher) (adversary : CCAAdversary) (bit : Bool)
    (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ccaRejectOracle n k bit)) (adversary n [])).run []
  return out.1

/-- `ccaRejectOracle` answering an encryption query only when `allow` admits the current
ciphertext log. -/
noncomputable def ccaRejectOracleOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (n : ℕ) (k : List Bool) (bit : Bool) (request : Bool × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      return ([], queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if allow queriedCiphertexts && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

/-- `ccaRejectGame` against `ccaRejectOracleOn allow`. -/
noncomputable def ccaRejectGameOn (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.ccaRejectOracleOn allow n k bit)) (adversary n [])).run []
  return out.1

/-- Hybrid two-channel oracle for the one-time Game 1 in the proof of [BonehShoup2023],
Theorem 9.1 (Section 9.2.3, printed pp. 363–364): encryption queries `(false, req)` behave
identically to `oneTimeCCAOracle`, whereas every decryption query `(true, _)` immediately returns
`[]` (rejection) without invoking `decrypt`. -/
noncomputable def oneTimeCCARejectOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool) (bit : Bool)
    (request : Bool × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      return ([], queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if queriedCiphertexts.isEmpty && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, [ct])
      else
        return ([], queriedCiphertexts)

/-- The one-time all-reject hybrid CCA experiment (one-time Game 1 in [BonehShoup2023],
Section 9.2.3, Theorem 9.1): sample `k ← E.keyGen n` and run `adversary n []` against
`E.oneTimeCCARejectOracle n k bit`. -/
noncomputable def ccaOneTimeRejectGame (E : SymmetricCipher) (adversary : CCAAdversary)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.oneTimeCCARejectOracle n k bit)) (adversary n [])).run []
  return out.1

private theorem oneTimeCCARejectOracle_eq_on (E : SymmetricCipher) :
    E.oneTimeCCARejectOracle = E.ccaRejectOracleOn List.isEmpty := by
  funext n k bit request queried
  cases queried <;> rfl

/-- `ccaOneTimeRejectGame` is `ccaRejectGameOn` under the policy `List.isEmpty`. -/
theorem ccaOneTimeRejectGame_eq_on (E : SymmetricCipher) :
    E.ccaOneTimeRejectGame = E.ccaRejectGameOn List.isEmpty := by
  funext adversary bit n
  simp only [ccaOneTimeRejectGame, ccaRejectGameOn, oneTimeCCARejectOracle_eq_on]

/-! ### CPA Reduction (`ccaToCPAAdversary`) -/

/-- Stateful handler for `ccaToCPAAdversary` ([BonehShoup2023], Section 9.2.3, Theorem 9.1):
reject all decryption queries `(true, _)` with `[]`, and forward valid left-or-right encryption
queries `(false, req)` to the external CPA encryption oracle (truncating replies to `ctBound`). -/
noncomputable def ccaToCPAHandler (n ctBound : ℕ) (request : Bool × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) :=
  fun _ =>
    if request.1 then
      pure ([], ())
    else
      if ((undelimit request.2).length == n) && ((dropDelimited request.2).length == n) then
        (fun ct => (ct, ())) <$> (List.take ctBound <$> ProbOracleComp.query ((), request.2))
      else
        pure ([], ())

/-- Reduction from the all-reject hybrid `ccaRejectGame` to the adaptive CPA experiment `cpaGame`
([BonehShoup2023], Section 9.2.3, adversary $B_{\mathrm{cpa}}$ in Theorem 9.1): run `adversary n []`
against `ccaToCPAHandler n (ctBound n)`. -/
noncomputable def ccaToCPAAdversary (ctBound : ℕ → ℕ) (adversary : CCAAdversary) :
    OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ccaToCPAHandler n (ctBound n)))
      (adversary n [])).run ()
    return out.1

/-- `ccaToCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ccaToCPAAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (ccaToCPAAdversary ctBound adversary) := by
  have := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encBool) (stateEncoding := encUnit)
    (handler := fun caller => ccaToCPAHandler caller.1 (ctBound caller.1))
    (prepare := fun caller => (caller.1, [])) (initial := fun _ => ())
    (by realize_ppt) (by realize_ppt [ccaToCPAHandler, encHandlerCall]) (.const ())
  realize_ppt [ccaToCPAAdversary]

private theorem runWith_ccaToCPAAdversary_eq (E : SymmetricCipher) (ctBound : ℕ → ℕ) {S : Type}
    (allow : List (List Bool) → Bool) (adversary : CCAAdversary)
    (bit : Bool) (n : ℕ) (k : List Bool) (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (oCPA : Unit × List Bool → StateT S PMF (List Bool)) (proj : List (List Bool) → S)
    (hoCPA : ∀ w l, oCPA ((), w) (proj l) =
      if allow l && ((undelimit w).length == n) && ((dropDelimited w).length == n) then
        (ProbComp.eval (E.encrypt n k (if bit then dropDelimited w else undelimit w))).map
          fun ct => (ct, proj (ct :: l))
      else PMF.pure ([], proj l)) :
    (ProbOracleComp.runWith oCPA (ccaToCPAAdversary ctBound adversary n []) (proj [])).map
        Prod.fst =
      (ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
        (adversary n []) []).map Prod.fst := by
  simp only [ccaToCPAAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
  rw [ProbOracleComp.runWith_run_interpret_map (ccaToCPAHandler n (ctBound n)) oCPA
      (fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
      (fun _ => ()) proj (fun ⟨isDec, w⟩ l => ?_) (adversary n []) [], PMF.bind_map]
  · rfl
  · cases isDec
    · simp only [StateT.run, ccaRejectOracleOn, ccaToCPAHandler, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : ((undelimit w).length == n) && ((dropDelimited w).length == n)
      · cases ha : allow l
        · simp [hlen, ha, Functor.map_map, runWith_norm, hoCPA, pmf_norm]
        · simp only [hlen, ha, Bool.true_and, ↓reduceIte, Functor.map_map, runWith_norm, hoCPA,
            pmf_norm, ← PMF.bind_pure_comp]
          refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
          simp [List.take_of_length_le (hctBound k hk _ (by cases bit <;> grind) ct hct)]
      · simp [Bool.and_assoc, hlen, runWith_norm, pmf_norm]
    · simp [StateT.run, ccaRejectOracleOn, ccaToCPAHandler, runWith_norm, pmf_norm]

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages,
running `ccaToCPAAdversary ctBound adversary` in `cpaGame` has the exact same output distribution as
`ccaRejectGame adversary` ([BonehShoup2023], Section 9.2.3, equation (9.7) in the proof of
Theorem 9.1, printed p. 365). -/
theorem eval_cpaGame_ccaToCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaRejectGame adversary bit n) := by
  simp only [cpaGame, symmetricCPAGameOn, ccaRejectGame, bind_pure_comp, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  simpa only [ccaRejectOracleOn, ccaRejectOracle, Bool.true_and, runWith_norm, pmf_norm]
    using E.runWith_ccaToCPAAdversary_eq ctBound (fun _ => true) adversary bit n k hk hctBound
      (fun q s => (ProbComp.eval (symmetricCPAReplyOn
        (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n)) E.encrypt n k bit q)).map (·, s))
      (fun _ => ()) fun w _ => by
        simp only [symmetricCPAReplyOn, Bool.true_and]
        split_ifs <;> simp [ProbComp.eval_pure]

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages,
running `ccaToCPAAdversary ctBound adversary` in `cpaOneTimeGame` has the exact same output
distribution as `ccaOneTimeRejectGame adversary` ([BonehShoup2023], Section 9.2.3, Theorem 9.1). -/
theorem eval_cpaOneTimeGame_ccaToCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaOneTimeRejectGame adversary bit n) := by
  simp only [ccaOneTimeRejectGame_eq_on, cpaOneTimeGame, ccaRejectGameOn, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine E.runWith_ccaToCPAAdversary_eq ctBound List.isEmpty adversary bit n k hk hctBound _
    (fun l => !l.isEmpty) fun w l => ?_
  cases l
  · simp only [oneTimeCPAEncryptionOracle, List.isEmpty, Bool.not_true, Bool.not_false,
      Bool.true_and]
    split_ifs <;> simp
  · simp [oneTimeCPAEncryptionOracle]

/-! ### Ciphertext-Integrity Reduction (`ccaToCIAdversary`, `ccaToCIHiddenBitAdversary`) -/

/-- Multi-tape encoding of `ProbOracleComp.PlantedState (List Bool)`, matching the right-nested
tuple layout `encProd encUnary (encProd encBool encBits)` definitionally (`rfl`). -/
enc_structure encCCAToCIState : ProbOracleComp.PlantedState (List Bool) where
  rem : encUnary, hasCaptured : encBool, candidate : encBits

/-- Stateful handler for `ccaToCIAtIndexAdversary` and `ccaToCIAdversary`
([BonehShoup2023], Section 9.2.3, adversary $B_{\mathrm{ci}}$ in Theorem 9.1): execute one
CCA-to-CI query against the external CI encryption oracle, maintaining a named countdown-and-capture
record `ProbOracleComp.PlantedState (List Bool)`.
* Once `state.hasCaptured = true`, all subsequent queries return `[]` without calling the external
  CI encryption oracle and leave `state` unchanged.
* While `state.hasCaptured = false`, a decryption query `(true, ct)` is answered with `[]` (reject);
  it captures `⟨0, true, ct⟩` if `state.rem == 0` and otherwise steps to
  `⟨state.rem - 1, false, []⟩`. So the countdown runs over decryption queries only, and starting
  from `rem = j` captures the decryption query with zero-based index `j`.
* While `state.hasCaptured = false`, an encryption query `(false, req)` with
  `(undelimit req).length == n && (dropDelimited req).length == n` queries the external CI
  encryption oracle on `if bit then dropDelimited req else undelimit req` (truncating the reply to
  its first `ctBound` bits), and any other encryption query returns `[]`; neither changes `state`.
-/
noncomputable def ccaToCIHandler (n ctBound : ℕ) (bit : Bool) (request : Bool × List Bool) :
    StateT (ProbOracleComp.PlantedState (List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun state =>
    if state.hasCaptured then
      pure ([], state)
    else
      if request.1 then
        if state.rem == 0 then
          pure ([], ⟨0, true, request.2⟩)
        else
          pure ([], ⟨state.rem - 1, false, []⟩)
      else
        if ((undelimit request.2).length == n) && ((dropDelimited request.2).length == n) then
          (fun ct => (ct, state)) <$>
            (List.take ctBound <$>
              ProbOracleComp.query
                ((), if bit then dropDelimited request.2 else undelimit request.2))
        else
          pure ([], state)

/-- Deterministic-index ciphertext-integrity reduction at decryption-query index `j`
([BonehShoup2023], Section 9.2.3, Theorem 9.1): run `adversary n []` against
`ccaToCIHandler n (ctBound n) bit` starting from `ProbOracleComp.PlantedState.init j []` and output
the captured ciphertext candidate `out.2.candidate`, which is the decryption query with zero-based
index `j` when there is one and `[]` otherwise. -/
noncomputable def ccaToCIAtIndexAdversary (ctBound : ℕ → ℕ) (j : ℕ) (bit : Bool)
    (adversary : CCAAdversary) : CIAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ccaToCIHandler n (ctBound n) bit))
      (adversary n [])).run (ProbOracleComp.PlantedState.init j [])
    return out.2.candidate

/-- Reduction from decryption-oracle forgery in `ccaRejectGame` to the ciphertext-integrity game
`ciGame` for fixed challenge bit `bit` ([BonehShoup2023], Section 9.2.3, adversary $B_{\mathrm{ci}}$
in Theorem 9.1): for a decryption-query budget `Qd`, sample a decryption-query index uniformly from
`{0, ..., dyadicSize (Qd n - 1) - 1}` with
`ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Qd n - 1))` and run
`ccaToCIAtIndexAdversary ctBound j bit adversary`. The book samples from `{1, ..., Qd}`; with fair
coins a fixed-time sampler draws from a power-of-two range, and `dyadicSize (Qd - 1)` is the least
power of two that is at least `Qd` when `2 ≤ Qd`. -/
noncomputable def ccaToCIAdversary (ctBound Qd : ℕ → ℕ) (bit : Bool)
    (adversary : CCAAdversary) : CIAdversary :=
  fun n aux => do
    let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Qd n - 1))
    ccaToCIAtIndexAdversary ctBound j bit adversary n aux

/-- Single-adversary ciphertext-integrity reduction that samples a hidden challenge bit uniformly
via `BitString.sampleList 1` and invokes `ccaToCIAdversary` ([BonehShoup2023], Section 9.2.3,
proof of Theorem 9.1, printed p. 364). -/
noncomputable def ccaToCIHiddenBitAdversary (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) : CIAdversary :=
  fun n aux => do
    let bits ← ProbOracleComp.sample (BitString.sampleList 1)
    if bits == [true] then
      ccaToCIAdversary ctBound Qd true adversary n aux
    else
      ccaToCIAdversary ctBound Qd false adversary n aux

/-- Running an oracle-PPT CCA adversary through `ccaToCIHandler` from `PlantedState.init j []` is
uniformly strict oracle-PPT in `(n, j)`. -/
private theorem isOraclePPTOn_run_ccaToCIHandler {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) (bit : Bool)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encProd encUnary encUnary) (encProd encBool encCCAToCIState)
      (fun caller : ℕ × ℕ =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ccaToCIHandler caller.1 (ctBound caller.1) bit))
          (adversary caller.1 [])).run (ProbOracleComp.PlantedState.init caller.2 [])) := by
  apply hadversary.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encBool)
    (prepare := fun caller : ℕ × ℕ => (caller.1, ([] : List Bool)))
    (initial := fun caller : ℕ × ℕ => ProbOracleComp.PlantedState.init caller.2 ([] : List Bool))
    (growth := fun _ query => query.length + 4)
    (by realize_ppt) (by cases bit <;> realize_ppt [ccaToCIHandler])
    (by realize_ppt [ProbOracleComp.PlantedState.init])
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
  intro caller request state _ result hresult
  supp_cases hresult [ccaToCIHandler]
  all_goals first
    | exact ⟨trivial, Nat.le_add_right _ _⟩
    | exact ⟨trivial, by enc_len [encCCAToCIState_apply, encCCAToCIStateFields]⟩

/-- `ccaToCIAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ccaToCIAdversary {ctBound Qd : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hQd : ComputableInPolyTime Qd encUnary encUnary) (bit : Bool)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBits (ccaToCIAdversary ctBound Qd bit adversary) := by
  have := (isOraclePPTOn_run_ccaToCIHandler hctBound bit hadversary).preprocess
    (input := encProd (encProd encUnary encBits) encUnary)
    (prepare := fun ⟨⟨n, _⟩, j⟩ => (n, j)) (by realize_ppt)
  realize_ppt [ccaToCIAdversary, ccaToCIAtIndexAdversary]

/-- `ccaToCIHiddenBitAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ccaToCIHiddenBitAdversary {ctBound Qd : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hQd : ComputableInPolyTime Qd encUnary encUnary)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBits (ccaToCIHiddenBitAdversary ctBound Qd adversary) := by
  have := isOraclePPT_ccaToCIAdversary hctBound hQd true hadversary
  have := isOraclePPT_ccaToCIAdversary hctBound hQd false hadversary
  realize_ppt [ccaToCIHiddenBitAdversary]

/-! ### Encryption-Query Preservation for Theorem 9.1 Reductions -/

/-- **Encryption-query preservation for `ccaToCPAAdversary`** ([BonehShoup2023], Section 9.2.3,
Theorem 9.1, printed p. 363): if `adversary n []` makes at most `Qe` encryption queries, then
`ccaToCPAAdversary ctBound adversary n aux` makes at most `Qe` CPA encryption queries. -/
theorem isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (aux : List Bool) {Qe : ℕ}
    (hq : IsEncryptionQueryBounded (adversary n []) Qe) :
    (ccaToCPAAdversary ctBound adversary n aux).IsQueryBounded Qe := by
  simpa only [ccaToCPAAdversary, bind_pure_comp] using
    ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun ⟨isDec, word⟩ _ => by
      cases isDec <;> simp only [ccaToCPAHandler, StateT.run, Bool.false_eq_true, ↓reduceIte] <;>
        try split_ifs
      all_goals simp [OracleComp.isCostBounded_map_iff, ProbOracleComp.IsQueryBounded.query,
        OracleComp.IsCostBounded.pure]) hq ()

/-- If `adversary n []` makes at most `Q` total oracle queries, then
`ccaToCPAAdversary ctBound adversary n aux` makes at most `Q` CPA encryption queries. -/
theorem isQueryBounded_ccaToCPAAdversary (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (ccaToCPAAdversary ctBound adversary n aux).IsQueryBounded Q :=
  isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound adversary n aux
    (isEncryptionQueryBounded_of_isQueryBounded hq)

/-- **Encryption-query preservation for `ccaToCIAtIndexAdversary`** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed p. 363): if `adversary n []` makes at most `Qe` encryption
queries, then `ccaToCIAtIndexAdversary ctBound j bit adversary n aux` makes at most `Qe` CI
encryption queries. -/
theorem isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded (ctBound : ℕ → ℕ)
    (j : ℕ) (bit : Bool) (adversary : CCAAdversary)
    (n : ℕ) (aux : List Bool) {Qe : ℕ}
    (hq : IsEncryptionQueryBounded (adversary n []) Qe) :
    (ccaToCIAtIndexAdversary ctBound j bit adversary n aux).IsQueryBounded Qe := by
  simpa only [ccaToCIAtIndexAdversary, bind_pure_comp, OracleComp.isCostBounded_map_iff] using
    ProbOracleComp.IsCostBounded.run_interpret (fun ⟨isDec, word⟩ _ => by
      cases isDec <;> simp only [ccaToCIHandler, StateT.run, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp [OracleComp.isCostBounded_map_iff, ProbOracleComp.IsQueryBounded.query,
          OracleComp.IsCostBounded.pure]) hq (ProbOracleComp.PlantedState.init j [])

/-- If `adversary n []` makes at most `Q` total oracle queries, then
`ccaToCIAtIndexAdversary ctBound j bit adversary n aux` makes at most `Q` CI encryption queries. -/
theorem isQueryBounded_ccaToCIAtIndexAdversary (ctBound : ℕ → ℕ)
    (j : ℕ) (bit : Bool) (adversary : CCAAdversary)
    (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (ccaToCIAtIndexAdversary ctBound j bit adversary n aux).IsQueryBounded Q :=
  isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound j bit adversary n aux
    (isEncryptionQueryBounded_of_isQueryBounded hq)

/-- **Encryption-query preservation for `ccaToCIAdversary`** ([BonehShoup2023], Section 9.2.3,
Theorem 9.1, printed p. 363): if `adversary n []` makes at most `Qe` encryption queries, then
`ccaToCIAdversary ctBound Qd bit adversary n aux` makes at most `Qe` CI encryption queries. -/
theorem isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded (ctBound Qd : ℕ → ℕ)
    (bit : Bool) (adversary : CCAAdversary)
    (n : ℕ) (aux : List Bool) {Qe : ℕ}
    (hq : IsEncryptionQueryBounded (adversary n []) Qe) :
    (ccaToCIAdversary ctBound Qd bit adversary n aux).IsQueryBounded Qe :=
  ProbOracleComp.isCostBounded_sample_bind fun j =>
    isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
      ctBound j bit adversary n aux hq

/-- If `adversary n []` makes at most `Q` total oracle queries, then
`ccaToCIAdversary ctBound Qd bit adversary n aux` makes at most `Q` CI encryption queries. -/
theorem isQueryBounded_ccaToCIAdversary (ctBound Qd : ℕ → ℕ)
    (bit : Bool) (adversary : CCAAdversary)
    (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (ccaToCIAdversary ctBound Qd bit adversary n aux).IsQueryBounded Q :=
  isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound Qd bit adversary n aux
    (isEncryptionQueryBounded_of_isQueryBounded hq)

/-- **Encryption-query preservation for `ccaToCIHiddenBitAdversary`** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed p. 363): if `adversary n []` makes at most `Qe` encryption
queries, then `ccaToCIHiddenBitAdversary ctBound Qd adversary n aux` makes at most `Qe` CI
encryption queries. -/
theorem isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (aux : List Bool) {Qe : ℕ}
    (hq : IsEncryptionQueryBounded (adversary n []) Qe) :
    (ccaToCIHiddenBitAdversary ctBound Qd adversary n aux).IsQueryBounded Qe :=
  ProbOracleComp.isCostBounded_sample_bind fun _ => by
    split_ifs <;> exact isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded
      ctBound Qd _ adversary n aux hq

/-- If `adversary n []` makes at most `Q` total oracle queries, then
`ccaToCIHiddenBitAdversary ctBound Qd adversary n aux` makes at most `Q` CI encryption queries. -/
theorem isQueryBounded_ccaToCIHiddenBitAdversary (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (ccaToCIHiddenBitAdversary ctBound Qd adversary n aux).IsQueryBounded Q :=
  isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded ctBound Qd adversary n aux
    (isEncryptionQueryBounded_of_isQueryBounded hq)

end Cslib.Crypto.SymmetricCipher

namespace Cslib.Crypto

/-- Separate encryption-query (`r.1`) and decryption-query (`r.2`) budgets for a `CCAAdversary` on
empty auxiliary input at security parameter `n`. -/
def AEWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  SymmetricCipher.IsEncryptionQueryBounded (adversary n []) r.1 ∧
    SymmetricCipher.IsDecryptionQueryBounded (adversary n []) r.2

/-- Every total `q`-query bound `(adversary n []).IsQueryBounded q` implies
`AEWithinQueries n (q, q)` (in particular for `Game.WithinQueries n q adversary`). -/
theorem aeWithinQueries_of_withinQueries {n q : ℕ} {adversary : CCAAdversary}
    (hq : (adversary n []).IsQueryBounded q) :
    AEWithinQueries n (q, q) adversary :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_of_isQueryBounded hq,
   SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded hq⟩

end Cslib.Crypto
