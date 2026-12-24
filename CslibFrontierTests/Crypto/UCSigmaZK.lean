/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZKConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# UC Sigma zero-knowledge functionality, PPT, and encoding tests
-/

/-!
## Tests for Language-Membership UC Zero-Knowledge from Sigma Protocols

Module-mode client tests exercising the public API of `fzkMembership`, `fcomVal`, and
`sigmaZKProtocol`:

1. **Ideal functionality `fzkMembership` and `fcomVal` execution tests**: end-to-end UC execution
   of `fzkMembership testRel` on valid and invalid witnesses (`eval_exec_fzkMembership_valid`,
   `eval_exec_fzkMembership_invalid`), plus polymorphic `eval_exec_fcomVal_receiptBeforeOpen`
   verifying that premature `deliverOpen` before `deliverCommit` leaves `fcomVal sender E`
   unchanged (`none`), `deliverCommit` releases `some .receipt`, and subsequent `deliverOpen`
   releases `some (.opened v)`.
2. **Non-surjective linear Schnorr instantiation over `ZMod 7 × ZMod 7`** with generator `(1, 0)`:
   proves `(0, 1)` genuinely has no witness (`schnorr7ProdRel_not_mem`), checks that
   `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` and accepts `corruptProve (3, 0)`,
   instantiates concrete `RealizesWithin` (advantage at most `1 / 7`,
   `realizesWithin_schnorr7Prod`), asymptotic `Realizes` via `(κ + 1)`-fold parallel repetition
   (`realizes_schnorr7Prod_repeated`), UC composition with any protocol realizing
   `fcomVal 1 (List (ZMod 7))` (`realizes_compose_schnorr7Prod_repeated`), and honest-run
   completeness (`eval_exec_honest_schnorr7Prod`, `eval_exec_honest_schnorr7Prod_repeated`).
-/

section

namespace CslibFrontierTests.Crypto.UCSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. End-to-end `fzkMembership` and `fcomVal` execution tests -/

/-- Concrete test relation on `Bool × Fin 3`: only statement `1` has a valid witness (`true`). -/
def testRel (w : Bool) (x : Fin 3) : Prop := w = true ∧ x = 1

local instance : DecidableRel testRel := fun w x => inferInstanceAs (Decidable (w = true ∧ x = 1))

/-- End-to-end honest UC execution environment for `fzkMembership testRel`: proves `(x, w)`,
delivers via the backdoor, and checks whether verifier `1` observes `some (.verified x)`. -/
def fzkMembershipHonestEnv (x : Fin 3) (w : Bool) :
    Environment 2 (ZKInput (Fin 3) Bool) (ZKOutput (Fin 3))
      (RoutedNetQ 2 (ZKInput (Fin 3) Bool) (ZKBackdoor (Fin 3)))
      (RoutedNetR (ZKOutput (Fin 3)) (Option (Fin 3))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr ZKBackdoor.deliver))
    let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
    return decide (out = some (.verified x))

private theorem stateT_run_map {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x : StateT σ m β) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

theorem eval_exec_fzkMembership_valid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 true) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

theorem eval_exec_fzkMembership_invalid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 false) κ z).eval = PMF.pure false := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

/-- Environment exercising the receipt-before-open delivery order on `fcomVal sender E`:
committer `sender` commits `v` and immediately opens; the adversary sends a premature `deliverOpen`
before `deliverCommit` (receiver `recv` still reads `none`), then sends `deliverCommit` (receiver
reads `some .receipt`), then sends `deliverOpen` (receiver reads `some (.opened v)`). -/
def fcomValReceiptOrderEnv {E : Type} [DecidableEq E] (sender recv : Fin 2) (v : E) :
    Environment 2 (ValComInput E) (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.commit v))
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.openCom))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rPremature ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))
    let rReceipt ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rOpened ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    return decide (rPremature = none ∧ rReceipt = some .receipt ∧ rOpened = some (.opened v))

/-- Premature `deliverOpen` leaves `fcomVal sender E` unchanged until `deliverCommit` is sent,
after which `deliverOpen` releases `some (.opened v)` to receiver `recv`. -/
theorem eval_exec_fcomVal_receiptBeforeOpen {E : Type} [DecidableEq E]
    (sender recv : Fin 2) (hne : recv ≠ sender) (v : E) (κ : ℕ) (z : List Bool) :
    (exec (fcomVal sender E).toProtocol (dummyAdversary 2 _ _) ∅
      (fcomValReceiptOrderEnv sender recv v) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fcomValReceiptOrderEnv, IdealFunctionality.toProtocol,
    fcomVal, ValComState.stepInput, ValComState.stepBackdoor, ValComState.committed,
    ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
    ValComState.receiverView, corruptRouter, hne, StateT.run, stateT_run_map]

/-! ### 2. Non-surjective linear Schnorr instantiation over `ZMod 7 × ZMod 7` -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Generator `(1, 0)` spanning a proper 1-dimensional subspace of `ZMod 7 × ZMod 7`. -/
abbrev schnorr7ProdGen : ZMod 7 × ZMod 7 := (1, 0)

/-- Linear Schnorr Sigma protocol in `ZMod 7 × ZMod 7` with generator `(1, 0)`. -/
noncomputable abbrev schnorr7Prod :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7ProdGen

/-- Non-surjective relation proved by `schnorr7Prod`: `w • (1, 0) = x`. -/
def schnorr7ProdRel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop := w • schnorr7ProdGen = x

local instance : DecidableRel schnorr7ProdRel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7ProdGen = x))

/-- Explicit `ProbComp` commitment sampler for `schnorr7Prod`. -/
noncomputable def schnorr7ProdCommit (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • schnorr7ProdGen, r)

private noncomputable def schnorr7ProdSim (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • schnorr7ProdGen - e • x, z)

private theorem schnorr7ProdCommit_realized :
    schnorr7Prod.CommitRealizedBy schnorr7ProdCommit := by
  intro w x
  simp only [schnorr7ProdCommit, schnorr7Prod, schnorr, linear, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map, Function.comp_def,
    LinearMap.toSpanSingleton_apply]

private theorem isQueryBounded_replicate_one {α : Type} {p : ProbComp α}
    (hp : p.IsQueryBounded 1) : ∀ k, (OracleComp.replicate k p).IsQueryBounded k
  | 0 => by simpa [OracleComp.replicate_zero] using OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [OracleComp.replicate_succ, Nat.add_comm]
    exact hp.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_replicate_one hp k)

private theorem schnorr7ProdCommit_bounded (w : ZMod 7) (x : ZMod 7 × ZMod 7) :
    (schnorr7ProdCommit w x).IsQueryBounded 1 := by
  simpa [schnorr7ProdCommit] using
    (ProbComp.isQueryBounded_uniform (ZMod 7)).bind fun r =>
      OracleComp.IsCostBounded.pure (r • schnorr7ProdGen, r) 0

private theorem schnorr7ProdSim_bounded (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    (schnorr7ProdSim x e).IsQueryBounded 1 := by
  simpa [schnorr7ProdSim] using
    (ProbComp.isQueryBounded_uniform (ZMod 7)).bind fun z =>
      OracleComp.IsCostBounded.pure (z • schnorr7ProdGen - e • x, z) 0

private theorem schnorr7ProdSim_eval (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    (schnorr7ProdSim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7ProdGen)
        id (Function.Embedding.refl (ZMod 7)) x e := by
  simp only [schnorr7ProdSim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
    Function.Embedding.refl_apply, id_eq]

/-- Genuine negative statement: `(0, 1) : ZMod 7 × ZMod 7` has no witness under `schnorr7ProdRel`.
-/
theorem schnorr7ProdRel_not_mem : ¬ ∃ w : ZMod 7, schnorr7ProdRel w (0, 1) := by
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7ProdGen] at h2

/-- `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` (outside the language) and
accepts `corruptProve (3, 0)` (in the language with witness `3`). -/
example :
    let s0 : ZKState (ZMod 7 × ZMod 7) := { corrupt0 := true }
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (0, 1))).run s0) = pure (none, s0) ∧
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (3, 0))).run s0) =
      pure (none, { corrupt0 := true, stmt := some (3, 0), delivered := false }) := by
  refine ⟨?_, ?_⟩
  · simp [fzkMembership, schnorr7ProdRel_not_mem, StateT.run]
  · have hmem : ∃ w : ZMod 7, schnorr7ProdRel w (3, 0) :=
      ⟨3, by simp [schnorr7ProdRel, schnorr7ProdGen]⟩
    simp [fzkMembership, hmem, StateT.run]

/-- Concrete single-round UC realization of `fzkMembership schnorr7ProdRel` on the non-surjective
`(ZMod 7) × (ZMod 7)` relation with advantage at most `1 / 7` (uniform challenge atom `1 / 7`). -/
theorem realizesWithin_schnorr7Prod :
    RealizesWithin
      (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (fzkMembership schnorr7ProdRel) (compSimPoly (1 + Polynomial.C 1 + 2))
      (fun _ _ _ => (7 : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK_const (R := schnorr7ProdRel) schnorr7Prod
    schnorr7ProdCommit schnorr7ProdSim schnorr7ProdCommit_realized schnorr7ProdSim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7ProdSim_eval
  simpa [ZMod.card] using h

/-- Asymptotic UC realization of `fzkMembership schnorr7ProdRel` via `(κ + 1)`-fold parallel
repetition on the non-surjective `(ZMod 7) × (ZMod 7)` relation. -/
theorem realizes_schnorr7Prod_repeated :
    Realizes
      (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (fzkMembership schnorr7ProdRel) :=
  realizes_sigmaZK_listRepetition (R := schnorr7ProdRel) schnorr7Prod (by simp [ZMod.card])
    schnorr7ProdCommit schnorr7ProdSim schnorr7ProdCommit_realized schnorr7ProdSim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7ProdSim_eval

/-- UC composition instantiation: replacing `fcomVal 1 (List (ZMod 7))` in parallel-repeated
`schnorr7Prod` by any protocol `π` realizing `fcomVal 1 (List (ZMod 7))` realizes
`fzkMembership schnorr7ProdRel`. -/
theorem realizes_compose_schnorr7Prod_repeated {NQ NR : Type}
    {π : Protocol 2 (ValComInput (List (ZMod 7))) (ValComOutput (List (ZMod 7))) NQ NR}
    (hπ : Realizes π (fcomVal 1 (List (ZMod 7)))) :
    Realizes
      (UC.compose
        (sigmaZKHybrid (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit)) π)
      (fzkMembership schnorr7ProdRel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded
      (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit)
      (pCom := Polynomial.X + 1) (pCh := Polynomial.X + 1)
      (fun κ w x => by
        have h := (isQueryBounded_replicate_one (schnorr7ProdCommit_bounded w x) (κ + 1)).bind
          fun tss => OracleComp.IsCostBounded.pure (tss.map Prod.fst, tss.map Prod.snd) 0
        simpa [listRepetitionParams, listRepetition, schnorr7Prod, schnorr, linear,
          Polynomial.eval_add] using h)
      (fun κ => by
        simpa [listRepetitionParams, Polynomial.eval_add] using
          isQueryBounded_replicate_one (ProbComp.isQueryBounded_uniform (ZMod 7)) (κ + 1)))
    hπ realizes_schnorr7Prod_repeated

/-- Honest-run completeness instantiation for single-round `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_const (R := schnorr7ProdRel) schnorr7Prod schnorr7ProdCommit
    schnorr7ProdCommit_realized schnorr_specialHVZK
    (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

/-- Honest-run completeness instantiation for parallel-repeated `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod_repeated (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_listRepetition (R := schnorr7ProdRel) schnorr7Prod schnorr7ProdCommit
    schnorr7ProdCommit_realized schnorr_specialHVZK
    (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

end CslibFrontierTests.Crypto.UCSigmaZK

end

/-!
## Module-Mode Client Tests for Strict-PPT `SigmaZK` and Parallel Repetition

Ordinary `module` client (zero public declarations, zero linter suppressions) exercising
`Ports.lean`, `SimBounds.lean`, `Certificates.lean`, `Realize.lean`, and `Repetition.lean`:

1. Concrete wire-layout `decide` checks matching the `Ports.lean` docstrings and off-image total
   decoding on short/empty words.
2. Definitional `rfl` checks matching `sigmaZKRealNetPort` with `Computational.outerNetPort` and
   `zkPartyPort` party-index computability.
3. Pre-padded state codec checks (`encSimState` pad length and off-image pad restoration).
4. Admissibility of both `dummyAdversary` and a concrete non-dummy stateless adversary dropping
   routed party queries (`.inl _ ↦ .inl none`).
5. Non-vacuous end-to-end instantiation of `sigmaZK_emulatesOn_admissible` and
   `sigmaZKDummyWitness` on the non-empty equality relation `w = x` over `Bool` with `(κ + 1)`-bit
   uniform challenges (`BitString.sampleList`) over unbounded `List Bool` carriers, exposing both
   full universal `Computational.Witness` conclusions alongside the interactive proving-and-delivery
   environment `sigmaZKHonestEnv true true` (strict-PPT certified via `sigmaZKHonestEnv_isPPT`,
   with honest-run completeness `PMF.pure true` at `C = ∅`).
6. Concrete toy `(ZMod 2)²` parallel-repeated `SigmaProtocol.schnorr` witness exercising
   `sigmaZK_listRepetition_emulatesOn_admissible`, exposing the full universal
   `Computational.Witness` alongside `dummyAdversary` + `sigmaZKHonestEnv (1, 1) 1` closeness and
   honest-run completeness (`PMF.pure true` at `C = ∅`), plus concrete `listRepetitionSim`
   evaluations at the padding and trimming challenge-list boundaries.
-/

namespace CslibFrontierTests.Crypto.UCSigmaZKPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.SigmaZKInternal Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete wire-layout and off-image decoding checks -/

example :
    (zkBackPort Decoder.bool).query .query = [false, false] ∧
      (zkBackPort Decoder.bool).query .deliver = [false, true] ∧
      (zkBackPort Decoder.bool).query (.corruptProve true) = [true, true] ∧
      (zkBackPort Decoder.bool).reply none = [] ∧
      (zkBackPort Decoder.bool).reply (some false) = [true, false] := by
  decide

example :
    (valComBackPort Decoder.bool).query .query = [] ∧
      (valComBackPort Decoder.bool).query .deliverCommit = [true, false] ∧
      (valComBackPort Decoder.bool).query .deliverOpen = [true, true] ∧
      (valComBackPort Decoder.bool).reply none = [] ∧
      (valComBackPort Decoder.bool).reply (some .receipt) = [true] ∧
      (valComBackPort Decoder.bool).reply (some (.opened true)) = [true, true, true] := by
  decide

example :
    (valComInputPort Decoder.bool).query (.commit false) = [false, false] ∧
      (valComInputPort Decoder.bool).query .openCom = [true, false] ∧
      (valComInputPort Decoder.bool).query .query = [true, true] ∧
      (valComInputPort Decoder.bool).reply .receipt = [] ∧
      (valComInputPort Decoder.bool).reply (.opened true) = [true, true] := by
  decide

example :
    (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .initChallenge = [false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readCommit =
        [false, true, false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readResp =
        [false, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query (.deliverResp true) =
        [true, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).reply .ack = [] := by
  decide

example :
    (zkInputPort Decoder.bool Decoder.bool).query .query = [] ∧
      (zkInputPort Decoder.bool Decoder.bool).query (.prove true false) =
        [true, true, true, false, false] ∧
      (zkPartyPort Decoder.bool Decoder.bool).queryDecoder.decode [] = (0, ZKInput.query) ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [] = none ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [true] = some false := by
  decide

/-! ### 2. Definitional `outerNetPort` and `WordPort.party` layout checks -/

example {W X T E Z : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    {encT : T ↪ List Bool} {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    sigmaZKRealNetPort decX decW decT decE decZ =
      Computational.outerNetPort (zkPartyPort decX decW) (sigmaZKNetPort decX decT decZ)
        (valComPartyPort decE) (valComBackPort decE) :=
  rfl

example {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) :
    zkIdealNetPort decX decW = WordPort.sum (zkPartyPort decX decW) (zkBackPort decX) ∧
      ComputableInPolyTime
        (fun w => ((zkPartyPort decX decW).queryDecoder.decode w).1)
        encBits (encFinite (Fin 2)) :=
  ⟨rfl, WordPort.computable_partyIndex (zkInputPort decX decW)⟩

/-! ### 3. Pre-padded state codec: reserve pad length and off-image normalization -/

example :
    let wc := simStateWordCodec 3 2 Decoder.bool Decoder.bool Decoder.bits Decoder.bool
    let e : List Bool := [true, false]
    let s : SigmaZKSimState Bool Bool (List Bool) Bool :=
      ⟨.active e ⟨false, false, false⟩, .idle, none, false⟩
    let offImg : List Bool :=
      encPaddedRep encBool encBool encBits encBool (false, s.fcom, .idle, .inl 0)
    (wc.enc s).length = offImg.length + 12 ∧
      wc.decode offImg = s ∧
      wc.decode (wc.enc (wc.decode offImg)) = s := by
  intro wc e s offImg
  have hd : wc.decode offImg = s := by
    simp only [wc, offImg, simStateWordCodec, Decoder.decode_enc]; rfl
  exact ⟨by decide, hd, by rw [hd, wc.decode_enc]⟩

/-! ### 4. Non-dummy `SigmaZKAdversaryAdmissible` witness (drops `.inl _` party queries) -/

example :
    let realP := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool
    let dropPartyAdv : ExecAdversary 2 (ZKInput Bool Bool) (ZKOutput Bool)
        (SigmaZKFullNetQ Bool Bool (List Bool) Bool)
        (SigmaZKFullNetR Bool Bool (List Bool) Bool)
        (RoutedNetQ 2 (ZKInput Bool Bool) (SigmaZKFullNetQ Bool Bool (List Bool) Bool))
        (RoutedNetR (ZKOutput Bool) (SigmaZKFullNetR Bool Bool (List Bool) Bool)) :=
      fun _ _ => {
        State := PUnit
        init := pure .unit
        handle := fun q s => match q with
          | .inl _ => pure (.inl none, s)
          | .inr r => (fun rep => (rep, s)) <$> ProbOracleComp.query (Sum.inr r)
      }
    SigmaZKAdversaryAdmissible Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool realP dropPartyAdv := by
  intro realP dropPartyAdv
  let hcert : PPTCertificate dropPartyAdv (WordInterface.net realP) (WordInterface.net realP) := by
    let eH := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        x.1.replyBound) eH encUnary := by unfold eH encHandlerCall; fun_prop
    have hq := realP.queryDecoder.computableInPolyTime.comp
      (by unfold eH encHandlerCall; fun_prop :
        ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
          eH encBits)
    have hfwd := ((IsOraclePPTOn.query_take () hq.encoding_comp hrb).map
      realP.replyDecoder.computableInPolyTime).map
        ((ComputableInPolyTime.id'.encoding_comp).prod
          (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
    have hdrop : IsOraclePPTOn (Operation := Unit) eH (encProd encBits encBits)
        (fun _ => pure (realP.reply (.inl none), [])) :=
      (ComputableInPolyTime.const (realP.reply (.inl none), [])).isOraclePPTOn
    refine {
      codec := fun _ _ => ⟨encUnit, fun _ => .unit, fun _ => rfl⟩
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
        simp [dropPartyAdv]
      normalize := .const []
      handle := (IsOraclePPTOn.cond
        ((ComputableInPolyTime.sumElim (.const true) (.const false)).comp hq) hdrop hfwd).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
          dsimp only [wordHandle, dropPartyAdv, StateT.run, ProbOracleComp.lowerWith,
            Function.comp_apply]
          have hcase (q : RoutedNetQ 2 (ZKInput Bool Bool)
              (SigmaZKFullNetQ Bool Bool (List Bool) Bool)) :
              (if Sum.elim (fun _ => true) (fun _ => false) q = true then
                pure (realP.reply (.inl none), ([] : List Bool))
              else
                (fun a => (realP.reply a, [])) <$> realP.replyDecoder.decode <$>
                  List.take x.1.replyBound <$> ProbOracleComp.query ((), realP.query q)) =
              (fun result => (realP.reply result.1, encUnit result.2)) <$>
                ProbOracleComp.simulate ((WordInterface.net realP).lowerQuery x.1.replyBound)
                  (match q with
                    | .inl _ => pure (.inl none, PUnit.unit)
                    | .inr r => (fun rep => (rep, PUnit.unit)) <$>
                        ProbOracleComp.query (Sum.inr r)) := by
            cases q <;>
              simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true,
                ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
                ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
                map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] <;> rfl
          exact hcase (realP.queryDecoder.decode x.2.1.2))
      growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0
      preserve := fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr; exact le_rfl }
  refine ⟨hcert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit), ?_⟩
  obtain ⟨cq, dq, hq⟩ := realP.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨fun _ req => cq * (req.length + 1) ^ dq, by fun_prop, fun _ _ req _ => ?_⟩
  cases hdec : realP.queryDecoder.decode req with
  | inl _ => exact OracleComp.QueriesSatisfy.pure _
  | inr r =>
    have hb := hq req; rw [hdec] at hb
    refine (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query ?_)
    rcases r with (_ | _ | ⟨x, t⟩ | _ | _) | (⟨i, e | _ | _⟩ | _) <;> try trivial
    · exact ⟨(length_encX_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb,
        (length_encT_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb⟩
    · exact (length_encE_le_sigmaZKRealNetPort_commit _ _ _ _ _ i e).trans hb

/-! ### 5. Non-vacuous end-to-end witness for `sigmaZK_emulatesOn_admissible` -/

private def retagPrefix (fromPfx toPfx w : List Bool) : Option (List Bool) :=
  if w.take fromPfx.length = fromPfx then some (toPfx ++ w.drop fromPfx.length) else none

@[local fun_prop]
private theorem computableInPolyTime_retagPrefix (fromPfx toPfx : List Bool) :
    ComputableInPolyTime (retagPrefix fromPfx toPfx) encBits (encSilentOption encBits) := by
  realize_ppt [retagPrefix]

private theorem sigmaZKHonestEnv_isPPT {W X T E Z : Type} [DecidableEq X]
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (w : W) :
    (sigmaZKHonestEnv (T := T) (E := E) (Z := Z) x w).IsPPT
      (zkPartyPort decX decW) (sigmaZKRealNetPort decX decW decT decE decZ) := by
  let pParty := zkPartyPort decX decW
  let pReal := sigmaZKRealNetPort decX decW decT decE decZ
  let call (e : EnvParam) (ch : Unit ⊕ Unit) (msg : List Bool) :
      FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (ch, msg)
  let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
    let _ ← call e (.inl ()) (pParty.query (0, .prove x w))
    let _ ← call e (.inr ()) (pReal.query (.inr (.inl .initChallenge)))
    let _ ← call e (.inr ()) (pReal.query (.inr (.inr (.inr .deliverCommit))))
    let rcW ← call e (.inr ()) (pReal.query (.inr (.inl .readCommit)))
    (retagPrefix [true, false, true, false, true] [true, false, true, false]
      (pReal.reply (pReal.replyDecoder.decode rcW))).elim (pure false) fun qDelC => do
      let _ ← call e (.inr ()) qDelC
      let _ ← call e (.inr ()) (pReal.query (.inr (.inr (.inr .deliverOpen))))
      let rrW ← call e (.inr ()) (pReal.query (.inr (.inl .readResp)))
      (retagPrefix [true, false, true, true, true] [true, false, true, true]
        (pReal.reply (pReal.replyDecoder.decode rrW))).elim (pure false) fun qDelR => do
        let _ ← call e (.inr ()) qDelR
        let outW ← call e (.inl ()) (pParty.query (1, .query))
        return decide (pParty.replyDecoder.decode outW = some (.verified x))
  have hprog : IsOraclePPTOn encEnvParam encBool prog := by
    realize_ppt [prog, call]
  have hcomTag (r : RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :
      retagPrefix [true, false, true, false, true] [true, false, true, false] (pReal.reply r) =
        match r with
        | .inr (.inl (.commitMsg (some (x', t)))) =>
            some (pReal.query (.inr (.inl (.deliverCommit x' t))))
        | _ => none := by
    rcases r with _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> rfl
  have hrespTag (r : RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :
      retagPrefix [true, false, true, true, true] [true, false, true, true] (pReal.reply r) =
        match r with
        | .inr (.inl (.respMsg (some z))) => some (pReal.query (.inr (.inl (.deliverResp z))))
        | _ => none := by
    rcases r with _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> rfl
  refine hprog.of_eq fun e => ?_
  simp only [prog, call, sigmaZKHonestEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, bind_map_left]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun rcW => ?_
  rw [hcomTag]
  rcases pReal.replyDecoder.decode (List.take e.replyBound rcW) with
    _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> try rfl
  simp only [Option.elim_some, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Sum.map_inr, Sum.elim_inr, bind_map_left]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun rrW => ?_
  rw [hrespTag]
  rcases pReal.replyDecoder.decode (List.take e.replyBound rrW) with
    _ | ((_ | ⟨_, _⟩) | (_ | z) | _) | _ <;> rfl

example (C : Finset (Fin 2)) :
    let decE := Decoder.bits
    let pParty := zkPartyPort Decoder.bool Decoder.bool
    let pReal := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    let idProto : SigmaProtocol Bool Bool Bool (List Bool) Bool := {
      State := Unit
      commit := fun _ x => PMF.pure (x, ())
      respond := fun w _ _ _ => w
      verify := fun x t _ z => decide (x = t ∧ x = z)
    }
    let cfg : SigmaZKParams Bool Bool Bool (List Bool) Bool := {
      rel := fun w x => w = x
      proto := fun _ => idProto
      sampleCommit := fun _ _ x => pure (x, ())
      sampleChallenge := fun κ => BitString.sampleList (κ + 1)
    }
    let simComp : ℕ → Bool → List Bool → ProbComp (Bool × Bool) :=
      fun _ x _ => pure (x, x)
    let honestEnv := sigmaZKHonestEnv (T := Bool) (E := List Bool) (Z := Bool) true true
    (∃ w x, cfg.rel w x) ∧
      Computational.Witness pParty pReal
        (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal)
        (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _)
        (sigmaZKProtocol cfg) (fzkMembership (fun w x : Bool => w = x)).toProtocol
        (dummyAdversary 2 _ _) (sigmaZKSim cfg simComp) ∧
      (∃ S,
        Computational.Witness pParty pReal
          (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal)
          (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _)
          (sigmaZKProtocol cfg) (fzkMembership (fun w x : Bool => w = x)).toProtocol
          (dummyAdversary 2 _ _) S ∧
        (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal).Tests
          pParty pReal (dummyAdversary 2 _ _) C honestEnv ∧
        (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _).Tests pParty pReal S C honestEnv ∧
        Negligible (fun κ => Game.advantage
          (Computational.sampled
            (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C honestEnv) (fun _ => pure []) κ)
          (Computational.sampled
            (exec (fzkMembership (fun w x : Bool => w = x)).toProtocol S C honestEnv)
            (fun _ => pure []) κ))) ∧
      (∀ κ aux,
        (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ honestEnv κ aux).eval =
          PMF.pure true) := by
  intro decE pParty pReal idProto cfg simComp honestEnv
  have hverify : SigmaProtocol.EfficientVerifier cfg.proto
      (sigmaZKEncoding encBool encBool encBits encBool) := by
    refine ⟨fun p =>
      decide (Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.1 ∧
        Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.2.2), ?_, fun _ _ _ _ _ => rfl⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (Decoder.bool.decode p.2.1, Decoder.bool.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd encBool (encProd encBool encBool)) := by
      fun_prop
    exact (ComputableInPolyTime.of_finite
      (fun q : Bool × Bool × Bool => decide (q.1 = q.2.1 ∧ q.1 = q.2.2))).comp hdec
  have hsim : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encBool encBool encBits encBool) simComp := by
    refine SigmaProtocol.Simulator.IsPPT.of_word
      (program := fun p => pure (p.2.1, p.2.1)) ?_ fun _ x _ => by
        rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure]; rfl
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.2.1, p.2.1))
        (SigmaProtocol.encSimulatorWordInput encUnary) (encProd encBits encBits)).isPPTOn
  have hppt : cfg.IsPPT simComp encBool encBool encBits encBool :=
    { verify := hverify
      sampleChallenge :=
        (by fun_prop : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary).sampleList
      sim := hsim }
  have hsec : SigmaZKSecurity cfg simComp (fun _ => 0) (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    { commit_realized := fun _ _ _ => rfl
      sound := fun _ =>
        ⟨fun _ _ _ z _ _ => z, fun _ _ _ _ _ _ _ hv _ => (of_decide_eq_true hv).2.symm⟩
      hvzk := fun _ w x hR _ => by
        subst hR
        simp only [cfg, idProto, simComp, SigmaProtocol.transcript, PMF.pure_map,
          ProbComp.eval_pure, ENNReal.coe_zero]
        exact CloseTo.refl _
      challenge_atom := fun κ es => by
        simpa [cfg, BitString.eval_sampleList, ENNReal.coe_div] using
          BitString.uniformList_apply_le (κ + 1) es }
  have hα : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    negligible_of_le negligible_one_div_two_pow fun κ => by
      gcongr
      · norm_num
      · omega
  have hemul := sigmaZK_emulatesOn_admissible cfg Decoder.bool Decoder.bool Decoder.bool decE
    Decoder.bool pReal hppt hsec negligible_zero hα
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool)
  have htest : (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
      pReal).Tests pParty pReal (dummyAdversary 2 _ _) C honestEnv :=
    ⟨sigmaZKHonestEnv_isPPT Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool true true,
      trivial⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hdw := sigmaZKDummyWitness cfg Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    hppt hsec negligible_zero hα
  have hcomp : ∀ κ aux,
      (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ honestEnv κ aux).eval = PMF.pure true :=
    fun κ aux => eval_exec_sigmaZKHonestEnv cfg κ rfl (fun _ _ => rfl)
      (fun _ _ tz htz => by
        simp only [cfg, idProto, SigmaProtocol.transcript, PMF.pure_map,
          PMF.mem_support_pure_iff] at htz
        subst htz; rfl) aux
  exact ⟨⟨true, true, rfl⟩, hdw, ⟨S, hw, htest, hw.carry C honestEnv htest,
    hw.close C honestEnv htest (fun _ => pure []) hdraw⟩, hcomp⟩

/-! ### 6. Toy `(ZMod 2)²` parallel-repeated Schnorr witness (end-to-end) -/

example :
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    rel 1 (1, 1) ∧ ¬ ∃ α : ZMod 2, rel α (1, 0) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨α, h⟩; fin_cases α <;> cases h

example (C : Finset (Fin 2)) :
    let z2Eq : ZMod 2 ≃ Bool := {
      toFun := fun a => decide (a = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun a => by fin_cases a <;> rfl
      right_inv := fun b => by cases b <;> decide
    }
    let encZ2 := z2Eq.toEmbedding.trans encBool
    let decZ2 : Decoder encZ2 := Decoder.bool.mapEquiv z2Eq
    let decZ2Sq := Decoder.pair decZ2 decZ2
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    let proto := SigmaProtocol.schnorr z2Eq.symm.toEmbedding ((1, 1) : ZMod 2 × ZMod 2)
    let commit (_ : ZMod 2) (_ : ZMod 2 × ZMod 2) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let r := z2Eq.symm b
      return (r • ((1, 1) : ZMod 2 × ZMod 2), r)
    let sim (u : ZMod 2 × ZMod 2) (c : Bool) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let z := z2Eq.symm b
      return (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u, z)
    let params := listRepetitionParams rel proto commit
    let pParty := zkPartyPort decZ2Sq decZ2
    let pReal := sigmaZKRealNetPort decZ2Sq decZ2 (Decoder.list decZ2Sq)
      (Decoder.list Decoder.bool) (Decoder.list decZ2)
    let honestEnv := sigmaZKHonestEnv (T := List (ZMod 2 × ZMod 2)) (E := List Bool)
      (Z := List (ZMod 2)) ((1, 1) : ZMod 2 × ZMod 2) (1 : ZMod 2)
    (∃ S,
      Computational.Witness pParty pReal
        (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
          (Decoder.list decZ2) pReal)
        (sigmaZKTargetProfile decZ2Sq decZ2 _ _)
        (sigmaZKProtocol params)
        (fzkMembership (fun (α : ZMod 2) (u : ZMod 2 × ZMod 2) =>
          α • ((1, 1) : ZMod 2 × ZMod 2) = u)).toProtocol
        (dummyAdversary 2 _ _) S ∧
      (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
        (Decoder.list decZ2) pReal).Tests pParty pReal (dummyAdversary 2 _ _) C honestEnv ∧
      (sigmaZKTargetProfile decZ2Sq decZ2 _ _).Tests pParty pReal S C honestEnv ∧
      Negligible (fun k => Game.advantage
        (Computational.sampled
          (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) C honestEnv) (fun _ => pure []) k)
        (Computational.sampled
          (exec (fzkMembership (fun (α : ZMod 2) (u : ZMod 2 × ZMod 2) =>
            α • ((1, 1) : ZMod 2 × ZMod 2) = u)).toProtocol S C honestEnv)
          (fun _ => pure []) k))) ∧
    (∀ k aux,
      (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) ∅ honestEnv k aux).eval =
        PMF.pure true) ∧
    (∀ tz ∈ (listRepetitionSim false sim 1 (1, 1) [true]).eval.support,
      tz.1.length = 2 ∧ tz.2.length = 1 ∧
        (tz.1.zip ([true].zip tz.2)).all
          (fun (t, e, z) => proto.verify (1, 1) t e z) = true) ∧
    (∀ tz ∈ (listRepetitionSim false sim 0 (1, 1) [true, false]).eval.support,
      tz.1.length = 1 ∧ tz.2.length = 1 ∧
        (listRepetition proto 1).verify (1, 1) tz.1 [true] tz.2 = true) := by
  intro z2Eq encZ2 decZ2 decZ2Sq rel proto commit sim params pParty pReal honestEnv
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hunif : (ProbComp.uniform Bool).eval.map z2Eq.symm = PMF.uniformOfFintype (ZMod 2) := by
    ext a
    rw [ProbComp.eval_uniform, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
      tsum_eq_single (z2Eq a)]
    · simp [Probability.PMF.uniformOfFintype_apply]
    · intro b hb; simp [show a ≠ z2Eq.symm b from fun h => hb (by rw [h, z2Eq.apply_symm_apply])]
  have hcom : proto.CommitRealizedBy commit := fun _ _ => by
    simp only [commit, proto, SigmaProtocol.schnorr, SigmaProtocol.linear, ProbComp.eval_bind,
      ProbComp.eval_pure, ← hunif, PMF.map_comp, Function.comp_def,
      LinearMap.toSpanSingleton_apply]; rfl
  have hsimEq (u : ZMod 2 × ZMod 2) (c : Bool) : (sim u c).eval =
      SigmaProtocol.linearSimulate
        (fun _ => LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) (1, 1))
        id z2Eq.symm.toEmbedding u c := by
    simp only [sim, SigmaProtocol.linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ← hunif, PMF.map_comp, Function.comp_def, LinearMap.toSpanSingleton_apply, id_eq,
      Equiv.coe_toEmbedding]; rfl
  have hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => proto)
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2) := by
    refine ⟨fun p => proto.verify (decZ2Sq.decode p.2.1) (decZ2Sq.decode p.2.2.1)
      (Decoder.bool.decode p.2.2.2.1) (decZ2.decode p.2.2.2.2), ?_, fun _ x t e z => by
      simp only [Decoder.decode_enc]⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (decZ2Sq.decode p.2.1, decZ2Sq.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.1, decZ2.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd (encProd encZ2 encZ2) (encProd (encProd encZ2 encZ2) (encProd encBool encZ2))) :=
      by fun_prop
    exact (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × Bool × ZMod 2 =>
        proto.verify q.1 q.2.1 q.2.2.1 q.2.2.2)).comp hdec
  have hsimPPT : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2)
      (fun _ => sim) := by
    refine SigmaProtocol.Simulator.IsPPT.of_word (program := fun p => do
      let b ← ProbComp.uniform Bool
      let z := z2Eq.symm b
      let u := decZ2Sq.decode p.2.1
      let c := Decoder.bool.decode p.2.2
      return (encProd encZ2 encZ2 (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u), encZ2 z))
      ?_ fun _ x e => by
      simp only [sim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind, Decoder.decode_enc]
      rfl
    let simPair : (ℕ × List Bool × List Bool) → Bool → List Bool × List Bool := fun p b =>
      (encProd encZ2 encZ2 (z2Eq.symm b • ((1, 1) : ZMod 2 × ZMod 2) -
        z2Eq.symm (Decoder.bool.decode p.2.2) • decZ2Sq.decode p.2.1),
        encZ2 (z2Eq.symm b))
    have hdec : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × Bool =>
          (decZ2Sq.decode q.1.2.1, Decoder.bool.decode q.1.2.2, q.2))
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd (encProd encZ2 encZ2) (encProd encBool encBool)) := by
      unfold SigmaProtocol.encSimulatorWordInput; fun_prop
    have hleft : ComputableInPolyTime (fun q => (simPair q.1 q.2).1)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encProd encZ2 encZ2)
        (fun r : (ZMod 2 × ZMod 2) × Bool × Bool =>
          z2Eq.symm r.2.2 • ((1, 1) : ZMod 2 × ZMod 2) -
            z2Eq.symm r.2.1 • r.1)).comp hdec).encoding_comp
    have hright : ComputableInPolyTime (fun q => (simPair q.1 q.2).2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encZ2) (fun b : Bool => z2Eq.symm b)).comp
        (by unfold SigmaProtocol.encSimulatorWordInput; fun_prop)).encoding_comp
    have hstep : ComputableInPolyTime (fun q => simPair q.1 q.2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd encBits encBits) :=
      hleft.prod hright
    have hunifPPT : IsPPTOn (SigmaProtocol.encSimulatorWordInput encUnary) encBool
        (fun _ => ProbComp.uniform Bool) := isPPTOn_uniform_bool _
    exact (hunifPPT.map_with (f := simPair) hstep).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]; rfl
  have hemul := sigmaZK_listRepetition_emulatesOn_admissible proto (by decide) commit sim
    decZ2Sq decZ2 decZ2Sq Decoder.bool decZ2 pReal hver
    (isPPTOn_uniform_bool encUnary) hsimPPT hcom SigmaProtocol.schnorr_specialSoundness
    SigmaProtocol.schnorr_specialHVZK hsimEq
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy decZ2Sq decZ2 _ _ _)
  have htest : (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq)
      (Decoder.list Decoder.bool) (Decoder.list decZ2) pReal).Tests
      pParty pReal (dummyAdversary 2 _ _) C honestEnv :=
    ⟨sigmaZKHonestEnv_isPPT decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
      (Decoder.list decZ2) (1, 1) 1, trivial⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hcomp : ∀ k aux,
      (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) ∅ honestEnv k aux).eval =
        PMF.pure true :=
    fun k aux => eval_exec_sigmaZKHonestEnv_listRepetition proto commit hcom
      SigmaProtocol.schnorr_specialHVZK (by decide) k aux
  refine ⟨⟨S, hw, htest, hw.carry C honestEnv htest,
      hw.close C honestEnv htest (fun _ => pure []) hdraw⟩, hcomp, ?_, ?_⟩
  · intro tz htz
    have hpad : (([true] ++ List.replicate (1 + 1 - [true].length) false).take (1 + 1) :
        List Bool) = [true, false] := by decide
    rw [listRepetitionSim, hpad] at htz
    simp only [sim, List.length_singleton, List.mapM_cons, List.mapM_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, b1, -, rfl⟩
    simp [proto, SigmaProtocol.schnorr, SigmaProtocol.linear]
  · intro tz htz
    have htrim : (([true, false] ++ List.replicate (0 + 1 - [true, false].length) false).take
        (0 + 1) : List Bool) = [true] := by decide
    rw [listRepetitionSim, htrim] at htz
    simp only [sim, List.length_cons, List.length_nil, List.mapM_cons, List.mapM_nil,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, rfl⟩
    simp [listRepetition, proto, SigmaProtocol.schnorr, SigmaProtocol.linear]

end CslibFrontierTests.Crypto.UCSigmaZKPPT

/-!
## Encoding-word regression test for `SigmaZKInternal.SimCall`

Checks by `rfl` that `Cslib.Crypto.Protocols.UC.SigmaZKInternal.encSimCall` agrees bit-for-bit
with the former right-nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.SigmaZKSimCall

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.SigmaZKInternal Turing.MultiTapeTM

-- `encSimCall` agrees bit-for-bit with the former right-nested tuple encoding.
example {W X T E Z : Type}
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (x : SimCall W X T E Z) :
    encSimCall decX decW decT decE decZ x =
      encProd (encPPTParam 2)
        (encProd (sigmaZKRealNetPort decX decW decT decE decZ).query
          (encRawState encX encT encE encZ))
        (x.param, x.query, x.state) := rfl

end CslibFrontierTests.Crypto.SigmaZKSimCall

/-!
## Concrete Witness-Indistinguishability, Soundness, and Non-Vacuity Tests for `fzkMembership`

Non-vacuity and sharpness checks exercising all `8` declarations of
`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledgeConcrete.lean` (`0` new user test
exports):
* unconditional `0`-error witness indistinguishability (`exec_fzkMembership_mapWitnessEnv_eq`,
  `fzkMembership_witnessIndistinguishable_indistinguishableWithin`) on the multi-witness relation
  `evenBitRel` (where `Equiv.swap 0 2` genuinely swaps distinct valid witnesses `0 ≠ 2`, unlike
  unique-witness Schnorr DLog `schnorr7ProdRel`) across arbitrary `C : Finset (Fin 2)` and
  `{Resource}` / `Within`, contrasted against a `private` `2`-query `fzkLeaky` witness-leakage
  variant;
* unconditional `0`-error ideal soundness (`execMachine_fzkMembership_mem_support_sound`,
  `fzkMembership_soundnessProgram_support_false`, `fzkMembership_soundness_succWithin`) at `C = {0}`
  in `zkSoundnessGame`, contrasted against a `private` `2`-query `fzkUnchecked` variant failing at
  `< 1 / 2` via `Game.SuccWithin.not_of_lt`.
-/

namespace CslibFrontierTests.Crypto.ConcreteFzkMembership

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def evenBitRel : ℕ → Bool → Prop
  | w, true => w % 2 = 0
  | _, false => False

private theorem evenBitRel_swap_iff (x : Bool) (w : ℕ) :
    evenBitRel (Equiv.swap 0 2 w) x ↔ evenBitRel w x := by
  cases x
  · rfl
  · simp only [evenBitRel]
    rcases eq_or_ne w 0 with rfl | h0
    · decide
    · rcases eq_or_ne w 2 with rfl | h2
      · decide
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

private inductive ZKLeakyBackdoor (X : Type) : Type
  | base (q : ZKBackdoor X)
  | leakWitness

private inductive ZKLeakyBackR (X W : Type) : Type
  | stmt (s : Option X)
  | wit (w : Option W)

private structure ZKLeakyState (X W : Type) : Type where
  base : ZKState X := {}
  wit : Option W := none

private noncomputable def fzkLeaky (R : ℕ → Bool → Prop) :
    IdealFunctionality 2 (ZKInput Bool ℕ) (ZKOutput Bool) (ZKLeakyBackdoor Bool)
      (ZKLeakyBackR Bool ℕ) where
  State := ZKLeakyState Bool ℕ
  init _ C := pure { base := { corrupt0 := decide ((0 : Fin 2) ∈ C) } }
  onInput i inp s :=
    letI := Classical.propDecidable
    if i = 0 then
      match inp with
      | .prove x w =>
        if s.base.stmt.isNone then
          if R w x then pure (none, { base := { s.base with stmt := some x }, wit := some w })
          else pure (none, s)
        else pure (none, s)
      | .query => pure (none, s)
    else
      match inp with
      | .query => if s.base.delivered then pure (s.base.stmt.map .verified, s) else pure (none, s)
      | .prove _ _ => pure (none, s)
  onBackdoor q s :=
    letI := Classical.propDecidable
    match q with
    | .base .query => pure (.stmt s.base.stmt, s)
    | .base (.corruptProve x) =>
      if s.base.corrupt0 && s.base.stmt.isNone then
        if ∃ w, R w x then pure (.stmt none, { s with base := { s.base with stmt := some x } })
        else pure (.stmt none, s)
      else pure (.stmt none, s)
    | .base .deliver =>
      if s.base.stmt.isSome then
        pure (.stmt none, { s with base := { s.base with delivered := true } })
      else pure (.stmt none, s)
    | .leakWitness => pure (.wit s.wit, s)

private def zkWitnessLeakEnv (x₀ : Bool) (w₀ : ℕ) :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKLeakyBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (ZKLeakyBackR Bool ℕ)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.prove x₀ w₀)
    let r ← queryAdv (.inr .leakWitness)
    match r with
    | .inr (.wit (some w)) => return decide (w = w₀)
    | _ => return false

private theorem zkWitnessLeakEnv_isQueryBounded (x₀ : Bool) (w₀ : ℕ) (κ : ℕ) (z : List Bool) :
    (zkWitnessLeakEnv x₀ w₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkWitnessLeakEnv, queryParty, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono (by decide : 1 + 0 ≤ 1)
  rcases r with _ | ⟨_ | ⟨_ | _⟩⟩ <;> exact .pure _ 0

private theorem fzkLeaky_not_indistinguishableWithin (R : ℕ → Bool → Prop)
    (hw₀ : R 0 true) (hw₂ : R 2 true)
    (f : Bool → ℕ → ℕ) (hf0 : f true 0 = 2) (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv f Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅ Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt κ 2 (zkWitnessLeakEnv true 0)
    (zkWitnessLeakEnv_isQueryBounded true 0 κ []) ?_
  have hL :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv f (zkWitnessLeakEnv true 0)) κ []).eval = PMF.pure false := by
    rw [exec_dummyAdversary]
    simp [Machine.run, Machine.link, mapWitnessEnv, zkWitnessLeakEnv, queryParty, queryAdv,
      IdealFunctionality.toProtocol, fzkLeaky, corruptRouter, routeNet, StateT.run, hf0, hw₂]
    simp [Functor.map, StateT.map, -PFunctor.FreeM.map_eq_map]
  have hR :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (zkWitnessLeakEnv true 0) κ []).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp [Machine.run, Machine.link, zkWitnessLeakEnv, queryParty, queryAdv,
      IdealFunctionality.toProtocol, fzkLeaky, corruptRouter, routeNet, StateT.run, hw₀]
    simp [Functor.map, StateT.map, -PFunctor.FreeM.map_eq_map]
  rw [hL, hR, Game.advantage_pure_of_ne (by decide)]
  norm_num

private noncomputable def fzkUnchecked (R : ℕ → Bool → Prop) :
    IdealFunctionality 2 (ZKInput Bool ℕ) (ZKOutput Bool) (ZKBackdoor Bool) (Option Bool) where
  State := ZKState Bool
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput := (fzkMembership R).onInput
  onBackdoor q s :=
    match q with
    | .query => pure (s.stmt, s)
    | .corruptProve x =>
      if s.corrupt0 && s.stmt.isNone then pure (none, { s with stmt := some x })
      else pure (none, s)
    | .deliver =>
      if s.stmt.isSome then pure (none, { s with delivered := true }) else pure (none, s)

private def zkCorruptProveAttack (x₀ : Bool) :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptProve x₀))
    let _ ← queryAdv (.inr .deliver)
    return false

private theorem zkCorruptProveAttack_isQueryBounded (x₀ : Bool) (κ : ℕ) (z : List Bool) :
    (zkCorruptProveAttack x₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkCorruptProveAttack, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono
    (by decide : 1 + 0 ≤ 1)

/-- Witness-indistinguishability checks for `fzkMembership` on the multi-witness relation
`evenBitRel` (`Equiv.swap 0 2` swaps distinct valid witnesses `0` and `2`) across `{Resource}` /
`Within` / `C`, vs. a `2`-query break of `fzkLeaky`. -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (evenBitRel 0 true ∧ evenBitRel 2 true ∧ Equiv.swap 0 2 0 ≠ 0 ∧ ¬ ∃ w, evenBitRel w false) ∧
    (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2)
          (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true)) κ [] =
      exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true) κ []) ∧
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      Within (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨⟨by simp [evenBitRel], by simp [evenBitRel], by decide, by simp [evenBitRel]⟩,
   exec_fzkMembership_mapWitnessEnv_eq evenBitRel _ evenBitRel_swap_iff _ C _ κ [],
   fzkMembership_witnessIndistinguishable_indistinguishableWithin evenBitRel _ evenBitRel_swap_iff _
     C [] Within,
   fzkLeaky_not_indistinguishableWithin evenBitRel (by simp [evenBitRel]) (by simp [evenBitRel])
     _ rfl κ⟩

/-- Concrete ideal soundness of `fzkMembership evenBitRel` at `C = {0}` across `{Resource}` and
`Within`, vs. a `2`-query `Game.WithinQueries` break on `fzkUnchecked evenBitRel`. -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Within (fun _ _ => 0) ∧
    (∀ st₀ st₁ b,
      st₀ ∈ (execMachine (fzkMembership evenBitRel).toProtocol
        (dummyAdversary 2 _ _) κ {0}).init.eval.support →
      (b, st₁) ∈ (Machine.closeEval
        ((execMachine (fzkMembership evenBitRel).toProtocol
          (dummyAdversary 2 _ _) κ {0}).runFrom
          (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) st₀)).support →
      st₁.2.stmt ≠ some false) ∧
    (∀ Z, ¬ true ∈ (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [] Z κ).support) ∧
    ¬ Game.SuccWithin (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_soundness_succWithin evenBitRel (dummyAdversary 2 _ _) {0} [] Within,
    ?_, ?_, ?_⟩
  · intro st₀ st₁ b hst₀ hx hfalse
    obtain ⟨_, hw⟩ := execMachine_fzkMembership_mem_support_sound evenBitRel
      (dummyAdversary 2 _ _) κ {0}
      (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) hst₀ hx false hfalse
    exact hw
  · intro Z hmem
    exact Bool.false_ne_true
      (fzkMembership_soundnessProgram_support_false evenBitRel (dummyAdversary 2 _ _) {0} [] Z κ
        hmem).symm
  · refine Game.SuccWithin.not_of_lt κ 2 (zkCorruptProveAttack false)
      (zkCorruptProveAttack_isQueryBounded false κ []) ?_
    have hwin :
        Game.succProbability (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
          (dummyAdversary 2 _ _) {0} [] (zkCorruptProveAttack false) κ) = 1 := by
      rw [Game.succProbability_eq_one_iff]
      change (exec (fzkUnchecked evenBitRel).toProtocol (dummyAdversary 2 _ _) {0}
        (fun κ' z => zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ' z) κ []).eval =
        PMF.pure true
      rw [exec_dummyAdversary]
      uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
        isUnsoundZKReply, zkCorruptProveAttack, queryAdv, queryParty, IdealFunctionality.toProtocol,
        fzkUnchecked, fzkMembership, corruptRouter, routeNet, interp_norm, StateT.run_modify,
        evenBitRel]
      simp [StateT.run, uc_norm, pmf_norm]
    rw [hwin]
    norm_num

/-! ### Consuming `.query` and `.prove`-accepting `zkSoundnessGame` witnesses -/

private def zkPopOnceProto : Protocol 2 (ZKInput Bool ℕ) (ZKOutput Bool) Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl (1, .query), false => pure (some (.verified false), true)
        | .inl _, s => pure (none, s)
        | .inr _, s => pure ((), s) }

private def zkProveAcceptProto : Protocol 2 (ZKInput Bool ℕ) (ZKOutput Bool) Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (1, .prove _ _), s => pure (some (.verified false), s)
        | .inl _, s => pure (none, s)
        | .inr _, s => pure ((), s) }

private def zkPollOnceEnv :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) Unit) (RoutedNetR (ZKOutput Bool) Unit) :=
  fun _ _ => queryParty (1 : Fin 2) .query >>= fun _ => pure false

private def zkProveVerifierEnv :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) Unit) (RoutedNetR (ZKOutput Bool) Unit) :=
  fun _ _ => queryParty (1 : Fin 2) (.prove false 0) >>= fun _ => pure false

private theorem succProbability_zkPopOnce_eq_one (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkPopOnceProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkPollOnceEnv κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec zkPopOnceProto (dummyAdversary 2 _ _) ∅
    (fun κ' z => zkSoundnessProgram evenBitRel zkPollOnceEnv κ' z) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
    isUnsoundZKReply, zkPollOnceEnv, queryParty, zkPopOnceProto, corruptRouter, routeNet,
    interp_norm, StateT.run_modify, ite_true, ite_false, evenBitRel]
  simp [StateT.run, uc_norm, pmf_norm]

private theorem succProbability_zkProveAccept_eq_one (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkProveAcceptProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkProveVerifierEnv κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec zkProveAcceptProto (dummyAdversary 2 _ _) ∅
    (fun κ' z => zkSoundnessProgram evenBitRel zkProveVerifierEnv κ' z) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
    isUnsoundZKReply, zkProveVerifierEnv, queryParty, zkProveAcceptProto, corruptRouter, routeNet,
    interp_norm, StateT.run_modify, ite_true, ite_false, evenBitRel]
  simp [StateT.run, uc_norm, pmf_norm]

/-- Negative witnesses for `zkSoundnessGame`: both a consuming pop-once `.query` protocol
(`zkPopOnceProto`) and a `.prove`-accepting protocol (`zkProveAcceptProto`) are caught with
probability `1` by a 1-query environment. -/
example (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkPopOnceProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkPollOnceEnv κ) = 1 ∧
      ¬ Game.SuccWithin (zkSoundnessGame zkPopOnceProto evenBitRel (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.succProbability (zkSoundnessGame zkProveAcceptProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkProveVerifierEnv κ) = 1 ∧
      ¬ Game.SuccWithin (zkSoundnessGame zkProveAcceptProto evenBitRel (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hq1 : (zkPollOnceEnv κ []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hq2 : (zkProveVerifierEnv κ []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  exact ⟨succProbability_zkPopOnce_eq_one κ,
    Game.SuccWithin.not_of_lt κ 1 zkPollOnceEnv hq1
      ((succProbability_zkPopOnce_eq_one κ).symm ▸ by norm_num),
    succProbability_zkProveAccept_eq_one κ,
    Game.SuccWithin.not_of_lt κ 1 zkProveVerifierEnv hq2
      ((succProbability_zkProveAccept_eq_one κ).symm ▸ by norm_num)⟩

/-! ### Stateful two-phase `nizkSoundnessGame` positive and negative witnesses -/

private structure LockedNonceState : Type where
  nonce : List Bool
  locked : Bool := false
  accepted : Bool := false

private def nizkLockedNonceProto :
    Protocol 1 NIZKInput NIZKOutput (Option (List Bool)) (Option (List Bool)) :=
  fun κ _ =>
    { State := LockedNonceState
      init := do
        let r ← Cslib.BitString.uniformBits κ
        return { nonce := r }
      handle
        | .inl (_, .verify _ _), s =>
          if !s.locked then pure (some (.verifyHandle 0), { s with locked := true })
          else pure (none, s)
        | .inl (_, .pollVerify 0), s => pure (some (.verified s.accepted), s)
        | .inl _, s => pure (none, s)
        | .inr none, s => pure (if !s.locked then some s.nonce else none, s)
        | .inr (some g), s =>
          pure (none, if s.locked && g == s.nonce then { s with accepted := true } else s) }

private def nizkLockedNonceAttack :
    NIZKSoundnessAdv 0
      (RoutedNetQ 1 NIZKInput (Option (List Bool)))
      (RoutedNetR NIZKOutput (Option (List Bool))) (List Bool) where
  submit _ _ := do
    let r ← queryAdv (n := 1) (In := NIZKInput) (Out := NIZKOutput) (.inr none)
    match r with
    | .inr (some nonce) => return { stmt := [], proof := [], state := nonce }
    | _ => return { stmt := [], proof := [], state := [] }
  settle _ _ st _ _ _ := do
    let _ ← queryAdv (n := 1) (In := NIZKInput) (Out := NIZKOutput) (.inr (some st))
    return ()

private theorem nizkLockedNonceAttack_isQueryBounded (κ : ℕ) :
    (nizkSoundnessProgram (fun _ _ _ => false) (fun _ => 0) 0 κ []
      nizkLockedNonceAttack).IsQueryBounded 4 := by
  have hsub : (nizkLockedNonceAttack.submit κ []).IsQueryBounded 1 := by
    dsimp only [nizkLockedNonceAttack, queryAdv]
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono (by omega : 1 + 0 ≤ 1)
    rcases r with _ | (_ | _) <;> exact .pure _ 0
  have hset : ∀ st s p h, (nizkLockedNonceAttack.settle κ [] st s p h).IsQueryBounded 1 :=
    fun _ _ _ _ => ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono
      (by omega : 1 + 0 ≤ 1)
  dsimp only [nizkSoundnessProgram]
  refine (hsub.bind fun c => ?_).mono (by omega : 1 + 3 ≤ 4)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun out => ?_).mono (by omega : 1 + 2 ≤ 3)
  rcases out with _ | (_ | _ | h | _)
  · exact .pure _ 2
  · exact .pure _ 2
  · exact .pure _ 2
  · refine ((hset c.state c.stmt c.proof h).bind fun _ => ?_).mono (by omega : 1 + 1 ≤ 2)
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun ver => ?_).mono (by omega : 1 + 0 ≤ 1)
    rcases ver with _ | (_ | _ | _ | b) <;> try exact .pure _ 0
    cases b <;> exact .pure _ 0
  · exact .pure _ 2

private theorem succProbability_nizkLockedNonce_eq_one (κ : ℕ) :
    Game.succProbability (nizkSoundnessGame nizkLockedNonceProto (fun _ _ _ => false) (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 [] nizkLockedNonceAttack κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec nizkLockedNonceProto (dummyAdversary 1 _ _) ∅
    (fun κ' z => nizkSoundnessProgram (fun _ _ _ => false) (fun _ => 0) 0 κ' z
      nizkLockedNonceAttack) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, nizkLockedNonceProto, corruptRouter, routeNet,
    nizkSoundnessProgram, nizkLockedNonceAttack, queryAdv, queryParty, StateT.run,
    Finset.notMem_empty, Bool.not_false, Bool.true_and, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, and_false, exists_const, not_false_eq_true, decide_true]
  exact PMF.bind_const _ _

/-- Positive soundness of `fnizk` and negative stateful 2-query attack against
`nizkLockedNonceProto` winning `nizkSoundnessGame` with probability `1` under `dummyAdversary`. -/
example (κ : ℕ) :
    let R : ℕ → List Bool → List Bool → Bool := fun _ _ _ => false
    let WithinQ : ℕ → ℕ → NIZKSoundnessAdv 0
        (RoutedNetQ 1 NIZKInput (Option (List Bool)))
        (RoutedNetR NIZKOutput (Option (List Bool))) (List Bool) → Prop :=
      fun k q adv =>
        Game.WithinQueries k q (fun k' z => nizkSoundnessProgram R (fun _ => 0) 0 k' z adv)
    (∀ (adv : NIZKSoundnessAdv 0 (RoutedNetQ 1 NIZKInput NIZKBackQ)
        (RoutedNetR NIZKOutput NIZKBackR) (List Bool)) b,
      b ∈ (nizkSoundnessGame (fnizk 0 R (fun _ => 0) (fun _ => 0) (fun _ => 0)).toProtocol
        R (fun _ => 0) (dummyAdversary 1 _ _) ∅ 0 [] adv κ).support → b = false) ∧
    Game.SuccWithin
      (nizkSoundnessGame (fnizk 0 R (fun _ => 0) (fun _ => 0) (fun _ => 0)).toProtocol
        R (fun _ => 0) (dummyAdversary 1 _ _) ∅ 0 [])
      (fun (_ : ℕ) (_ : ℕ) (_ : NIZKSoundnessAdv 0 _ _ (List Bool)) => True) (fun _ _ => 0) ∧
    Game.succProbability (nizkSoundnessGame nizkLockedNonceProto R (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 [] nizkLockedNonceAttack κ) = 1 ∧
    ¬ Game.SuccWithin (nizkSoundnessGame nizkLockedNonceProto R (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 []) WithinQ (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fun adv b hb => fnizk_soundnessProgram_support_false _ _ _ _ _ ∅ 0 [] adv κ hb,
   fnizk_soundness_succWithin _ _ _ _ _ ∅ 0 [] _,
   succProbability_nizkLockedNonce_eq_one κ,
   Game.SuccWithin.not_of_lt κ 4 nizkLockedNonceAttack (nizkLockedNonceAttack_isQueryBounded κ)
     ((succProbability_nizkLockedNonce_eq_one κ).symm ▸ by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteFzkMembership
