/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ConverseEnv
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Query-Preservation and Corrupt-Signer Bounds for UC Signatures (`sigProtocol` ↔ `EUFCMA`)

Original library infrastructure (no cited theorem) establishing query-preservation bounds for the
bidirectional `sigProtocol S` / `fsig` reductions and the unconditional corrupt-signer UC security
bound in this library's static-corruption, single-session, pull-based word-port UC model
(`#11047`, `#6043`, `#4088`), built additively on `UCSignature` and `UCSignature.ConverseEnv`:

* `isQueryBounded_ucForger`: `1:1` signing-query upper bound (`q ↦ q`) from any UC
  environment to `ucForger`.
* `sigForgerEnv_isQueryBounded`: `3 * q + 6` UC-query upper bound for `sigForgerEnv forger` from a
  `q`-signing-query `Forger` (`3` queries for key generation, `3` per signing query through
  `sigForgerSignHandler`, and `3` for verification).
* `sig_corrupt_indistinguishableWithin`: unconditional `0`-advantage `Game.IndistinguishableWithin`
  bound whenever signer `0 ∈ C` over an arbitrary resource predicate `Within`.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger`: `1:1` query upper bound for `ucForger`.
* `Cslib.Crypto.Protocols.UC.sigForgerEnv_isQueryBounded`: `3 * q + 6` UC-query upper bound for
  `sigForgerEnv`.
* `Cslib.Crypto.Protocols.UC.sig_corrupt_indistinguishableWithin`: unconditional `0`-error
  `Game.IndistinguishableWithin` bound for corrupt signer `0 ∈ C`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision, Sections 2.2 and 2.3, Theorem 2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 3.11 and 13.1 (Attack Game 13.1 and concrete reduction accounting).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Query-bound helpers for `ucForger` (`1:1`) and `sigForgerEnv` (`3 * q + 6`) -/

private theorem sigForgeMachine_isExtQueryBounded_one (S : WordSignatureScheme) (pk : List Bool) :
    (sigForgeMachine S pk).IsExtQueryBounded 1 := by
  intro q f
  cases q with
  | getKey | register | verify _ _ _ =>
    exact OracleComp.IsCostBounded.pure _ 1
  | sign msg =>
    dsimp only [sigForgeMachine, StateT.run]
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind
        (cost := fun _ : Unit × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1

private theorem sigHybrid_isBounded_one (κ : ℕ) (C : Finset (Fin 2)) :
    (sigHybrid.toMachine κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | (_ | _ | _)
  · exact (OracleComp.IsCostBounded.query _).bind_pure
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    split_ifs
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ 1
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    cases s.pendingSign with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ => exact (OracleComp.IsCostBounded.query _).bind_pure
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    cases s.pendingVerify with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ => exact (OracleComp.IsCostBounded.query _).bind_pure

/-- `1:1` query upper bound for `ucForger`: whenever `Z κ z` makes at most `q` UC queries
for every `z ∈ (draw κ).eval.support`, `ucForger S C Z draw κ pk` makes at most `q` signing
queries. -/
theorem isQueryBounded_ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (κ q : ℕ) (pk : List Bool)
    (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded q) :
    (ucForger S C Z draw κ pk).IsQueryBounded q := by
  dsimp only [ucForger]
  rw [← Nat.zero_add q]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind_on_support fun z hz => ?_
  rw [ProbOracleComp.support_sample] at hz
  have hlink := Machine.isExtQueryBounded_link
    (isBounded_routeCorrupt C (sigHybrid_isBounded_one κ C)).isExtQueryBounded (hZ z hz)
  have hrun := Machine.isExtQueryBounded_runFrom
    (sigForgeMachine_isExtQueryBounded_one S pk) hlink {}
  simpa only [Nat.one_mul] using hrun.bind_pure

private theorem isQueryBounded_three_bind {ι α : Type} {spec : ι → Type}
    {q₁ q₂ q₃ : ι} {k : spec q₃ → ProbOracleComp spec α} {n : ℕ}
    (hk : ∀ r, (k r).IsQueryBounded n) :
    (do let _ ← ProbOracleComp.query q₁
        let _ ← ProbOracleComp.query q₂
        let r ← ProbOracleComp.query q₃
        k r).IsQueryBounded (n + 3) :=
  ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun r => hk r

private theorem sigForgerSignHandler_isQueryBounded_three (req : Unit × List Bool)
    (log : List (List Bool)) :
    (sigForgerSignHandler req log).IsQueryBounded 3 :=
  isQueryBounded_three_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `3 * q + 6` query upper bound for `sigForgerEnv forger`: key generation uses `3` UC
queries, each signing query translates via `sigForgerSignHandler` into `3` UC queries, and final
verification uses `3` UC queries. -/
theorem sigForgerEnv_isQueryBounded (forger : Forger) (κ q : ℕ)
    (hf : ∀ pk, (forger κ pk).IsQueryBounded q) (z : List Bool) :
    (sigForgerEnv forger κ z).IsQueryBounded (3 * q + 6) := by
  dsimp only [sigForgerEnv]
  refine isQueryBounded_three_bind (n := 3 * q + 3) fun keyReply => ?_
  rcases keyReply with _ | (pk | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ _
  have hmul : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      (forger κ pk) (3 * q) := by
    rw [Nat.mul_comm]
    exact (hf pk).mul_of_le (cost' := Sum.elim (fun _ => 0) (fun _ => 3)) fun x => by
      cases x <;> simp
  have hloop : ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) (forger κ pk)).run []).IsQueryBounded (3 * q) :=
    ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 3) (cost' := fun _ => 1)
      sigForgerSignHandler_isQueryBounded_three hmul []
  refine hloop.bind (m := 3) fun out => ?_
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact isQueryBounded_three_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-! ### Unconditional corrupt-signer UC security -/

/-- Unconditional concrete `Game.IndistinguishableWithin` bound whenever signer `0 ∈ C` over
an arbitrary resource predicate `Within`: the real and ideal executions coincide identically (`0`
advantage) because the key pair remains sealed inside `sigResource S`. -/
theorem sig_corrupt_indistinguishableWithin (S : WordSignatureScheme)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Res : Type*}
    (Within : ℕ → Res → Environment 2 SigInput SigOutput Q R × Computational.Sampler → Prop) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
          tester.2 κ)
      Within (fun _ _ => 0) := by
  intro κ _ tester _
  dsimp only
  have heq : Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ =
      Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
        tester.2 κ :=
    congrArg ((tester.2 κ).eval.bind ·) (funext fun z =>
      eval_exec_sigProtocol_of_mem S A h0 tester.1 κ z)
  rw [heq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC
