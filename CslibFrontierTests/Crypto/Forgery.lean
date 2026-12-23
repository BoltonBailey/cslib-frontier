/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Signature.Bridge

/-! Clients of the forgery experiment (`forgeExperiment`, `Signer`), typed signature schemes
(`Signature.Scheme`) and the word-level bridges (`SignatureScheme.toScheme`, `Forger.toTyped`). -/

namespace CslibFrontierTests.Forgery

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Signing policies -/

-- The one-time policy answers the first query and refuses every later one.
example (sign : Unit → Bool → ProbComp Bool) (m : Bool) :
    (Signer.ofSign sign).oneTime () [] m = some (sign () m) := by simp

example (sign : Unit → Bool → ProbComp Bool) (p : Bool × Bool) (m : Bool) :
    (Signer.ofSign sign).oneTime () [p] m = none := by simp

-- The restricted policy refuses an inadmissible query. A refused query is not logged, so under
-- `oneTime` it leaves the one answer for the next admissible query.
example (sign : Unit → Bool → ProbComp Bool) :
    (Signer.ofSign sign).restrict id () [] false = none := by simp

example (sign : Unit → Bool → ProbComp Bool) :
    ((Signer.ofSign sign).restrict id).oneTime () [] true = some (sign () true) := by simp

-- The indexed policy refuses a used index and signs a fresh one below the capacity.
example (sign : Unit → ℕ → Bool → ProbComp Bool) :
    Signer.indexed 2 sign () [((0, true), false)] (0, false) = none := by simp [Signer.indexed]

example (sign : Unit → ℕ → Bool → ProbComp Bool) :
    Signer.indexed 2 sign () [((0, true), false)] (1, false) = some (sign () 1 false) := by
  simp [Signer.indexed]

-- The counter policy signs the second query with index `1` and tags the signature with it, and
-- refuses every query beyond its capacity.
example (sign : Unit → ℕ → Bool → ProbComp Bool) (σ : ℕ × Bool) :
    Signer.counter 2 sign () [(true, σ)] false = some ((1, ·) <$> sign () 1 false) := by
  simp [Signer.counter]

example (sign : Unit → ℕ → Bool → ProbComp Bool) (σ : ℕ × Bool) :
    Signer.counter 1 sign () [(true, σ)] false = none := by
  simp [Signer.counter]

/-! ### A toy scheme -/

/-- The insecure scheme whose signature on `m` is `m` itself. -/
def echo : Signature.Scheme Unit Unit Bool Bool where
  keyGen := pure ((), ())
  sign _ m := pure m
  verify _ m σ := σ == m

-- A forger that outputs a valid pair without querying wins the existential experiment.
example : ProbComp.eval (echo.eufCmaExperiment fun _ => pure (true, true)) = PMF.pure true := by
  simp [forgeExperiment, ProbOracleComp.runLogWith, ProbOracleComp.runState, echo, freshMessage]

-- Replaying the answer to a query is not an existential forgery.
example : ProbComp.eval (echo.eufCmaExperiment fun _ => do
    let σ ← ProbOracleComp.query true
    return (true, σ)) = PMF.pure false := by
  simp [forgeExperiment, ProbOracleComp.runLogWith, ProbOracleComp.runState, echo, freshMessage]

-- The echo scheme is correct and has unique signatures, so its strong and existential
-- experiments coincide for every forger.
example (A : Signature.Forger Unit Bool Bool) :
    ProbComp.eval (echo.sufCmaExperiment A) = ProbComp.eval (echo.eufCmaExperiment A) := by
  refine Signature.Scheme.sufCmaExperiment_eq_eufCmaExperiment ?_ ?_ A
  · intro _ _ m σ hσ
    simp only [echo, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hσ
    simp [echo, hσ]
  · intro _ _ m σ σ' h h'
    simp only [echo, beq_iff_eq] at h h'
    rw [h, h']

/-! ### Word-level schemes and `Scheme.Correct` / `Scheme.restrict` compatibility -/

-- `S.toScheme n` restricts messages at the type level to `{m : List Bool // m.length = n}`,
-- so every `SignatureScheme` satisfies total `Signature.Scheme.Correct` on `S.toScheme n`,
-- enabling `Signature.Scheme.sufCmaExperiment_eq_eufCmaExperiment` when valid `n`-bit signatures
-- are unique.
example (S : SignatureScheme) (n : ℕ) (sk sig : List Bool)
    (msg : {m : List Bool // m.length = n}) :
    (S.toScheme n).sign sk msg = S.sign sk msg.val ∧
      (S.toScheme n).verify sk msg sig = S.verify sk msg.val sig ∧
      (S.toScheme n).Correct :=
  ⟨rfl, rfl, S.correct_toScheme n⟩

example (S : SignatureScheme) (n : ℕ)
    (hunique : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ (m : {m : List Bool // m.length = n}) σ σ',
        S.verify keys.1 m.val σ = true → S.verify keys.1 m.val σ' = true → σ = σ')
    (A : Signature.Forger (List Bool) {m : List Bool // m.length = n} (List Bool)) :
    ProbComp.eval ((S.toScheme n).sufCmaExperiment A) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment A) :=
  Signature.Scheme.sufCmaExperiment_eq_eufCmaExperiment (S.correct_toScheme n) hunique A

-- Embedding `S.toScheme n` back into ambient `List Bool` via `Signature.Scheme.ofSubtype`
-- recovers `Signature.Scheme.restrict` on `(·.length == n)`, satisfies `Scheme.CorrectOn`,
-- and rejects / signs out-of-length words as `false` / `pure []`.
example (S : SignatureScheme) (n : ℕ) (pk sk sig : List Bool) :
    (S.toScheme n).ofSubtype =
      Signature.Scheme.restrict ⟨S.keyGen n, S.sign, S.verify⟩ (·.length == n) ∧
    (S.toScheme n).ofSubtype.restrict (fun m => decide (m.length = n)) =
      (S.toScheme n).ofSubtype ∧
    (S.toScheme n).ofSubtype.CorrectOn (·.length == n) ∧
    (S.toScheme 2).ofSubtype.verify pk [true] sig = false ∧
    (S.toScheme 2).ofSubtype.sign sk [true] = pure [] :=
  ⟨S.ofSubtype_toScheme_eq_restrict n,
    Signature.Scheme.restrict_ofSubtype (S.toScheme n),
    S.correctOn_ofSubtype_toScheme n,
    by simp,
    by simp [show (default : List Bool) = [] from rfl]⟩

-- Even when a word forger queries and outputs an out-of-length message (`[true]` at `n = 2`),
-- `SignatureScheme.eufCmaGame` agrees in exact `PMF` law with `(S.toScheme 2).eufCmaExperiment`
-- played by `adversary.toNBit 2` (both evaluate to `PMF.pure false`).
example (S : SignatureScheme) :
    let badForger : Forger := fun _ _ => do
      let sig ← ProbOracleComp.query ((), [true])
      return ([true], sig)
    ProbComp.eval (S.eufCmaGame badForger 2) =
      ProbComp.eval ((S.toScheme 2).eufCmaExperiment (badForger.toNBit 2)) ∧
    ProbComp.eval ((S.toScheme 2).eufCmaExperiment (badForger.toNBit 2)) = PMF.pure false := by
  intro badForger
  have heq := S.eufCmaGame_eq_eufCmaExperiment badForger 2
  refine ⟨heq, heq.symm.trans ?_⟩
  have horacle : ∀ sk, (S.signingOracle 2 sk ((), [true])).run [] = pure ([], []) := fun _ => rfl
  simp [SignatureScheme.eufCmaGame, badForger, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_map, horacle, ProbComp.eval_map, PMF.map, Function.comp_def,
    PMF.bind_const]

-- The word signing oracle refuses a message of another length: it answers `[]` and records
-- nothing.
example (S : SignatureScheme) (sk : List Bool) (queried : List (List Bool)) :
    S.signingOracle 2 sk ((), [true]) queried = pure ([], queried) := rfl

-- The typed forger asks the message of each word request.
example (pk msg : List Bool) :
    Forger.toTyped (fun _ _ => do
      let sig ← ProbOracleComp.query ((), msg)
      return (msg, sig)) 0 pk =
      (do
        let sig ← ProbOracleComp.query msg
        return (msg, sig)) := by
  simp [Forger.toTyped, ProbOracleComp.query]

end CslibFrontierTests.Forgery
