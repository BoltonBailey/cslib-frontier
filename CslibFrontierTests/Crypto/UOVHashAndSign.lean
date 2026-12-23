/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UOV.Attacks
import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
import CslibFrontier.Crypto.Protocols.UOV.VinegarRetry
import Mathlib.Algebra.Field.ZMod

/-!
# UOV hash-and-sign and vinegar-retry tests
-/

set_option linter.privateModule false

/-!
## Clients and boundary regressions for classical ROM hash-and-sign UOV

Exercises `Cslib.Crypto.UOV.HashAndSign` through an ordinary module import:
* `idealUOVSystem` over arbitrary finite fields (`idealUOVSystem_toRawScheme`) and `ZMod 5`
  (`v = 1, o = 1`), verifying equality of `.toRawScheme` with `UOV.idealRawScheme` and explicit
  rejection of `none` preimages;
* a concrete invertible `TrapdoorPreimageSystem` (`bijectiveSys` over `ZMod 5`) demonstrating
  completeness (`detScheme_correct`, `saltedScheme_correct`) together with probability-one
  acceptance/winnability witnesses for `detScheme`, `saltedScheme`, and
  `romExtractedConservationExperiment`, plus a probability-zero honest conservation run;
* negative boundary 1: without the random-oracle `Tag` layer, raw `idealUOVSystem.toRawScheme` is
  broken with probability `1` by `UOV.eval_rawZeroForger` (zero queries) and unhashed quadratic
  maps are broken by `UOV.rescaleAttack_freshTarget` (one query);
* negative boundary 2: with `Salt = Unit` (`|Salt| = 1`), `unitSaltForger` instantiates
  `saltedRomWorldEufCma_succProbability_le` with salt-collision slack `1` (making the bound
  trivial at `|Salt| = 1`), whereas `Salt = Fin 64` reduces the slack term to `1 / 64`;
* concrete `idealUOVSystem` (`ZMod 5`, `v = 1, o = 1`) clients instantiating
  `eufCmaGame_detScheme_succProbability_le`, `eufCmaGame_saltedScheme_succProbability_le`,
  `romExtractedConservationExperiment_detScheme_succProbability_le`, and
  `romExtractedConservationExperiment_saltedScheme_succProbability_le`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.UOVHashAndSign

open Cslib Cslib.Crypto Cslib.Crypto.UOV Cslib.Crypto.UOV.HashAndSign
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Conservation
open Cslib.Crypto.Protocols Probability
open scoped NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. `idealUOVSystem` bridge and explicit failure -/

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (v o : ℕ)
    (derive : IdealKeyMaterial F v o → (Fin o → F) → ProbComp (Option (Fin (v + o) → F))) :
    (idealUOVSystem F v o derive).toRawScheme = UOV.idealRawScheme derive :=
  idealUOVSystem_toRawScheme F v o derive

example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
    ProbComp (Option (Fin (1 + 1) → ZMod 5))) :
    (idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme = UOV.idealRawScheme derive :=
  idealUOVSystem_toRawScheme (ZMod 5) 1 1 derive

example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
    ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (P : MultivariateQuadraticMap (ZMod 5) (Fin (1 + 1)) (Fin 1)) (y : Fin 1 → ZMod 5) :
    (idealUOVSystem (ZMod 5) 1 1 derive).check P y none = false := rfl

/-! ### 2. Concrete invertible system, completeness, and winnability witnesses -/

/-- A trivial bijective `TrapdoorPreimageSystem` on `ZMod 5` (`eval () x = x`,
`invert () y = some y`) used to witness completeness, forgery acceptance, and
conservation-game winnability. -/
private noncomputable def bijectiveSys : TrapdoorPreimageSystem Unit Unit (ZMod 5) (ZMod 5) where
  keyGen := pure ((), ())
  eval _ x := x
  invert _ y := pure (some y)
  samplePreimage _ := ProbComp.uniform (ZMod 5)

private theorem bijectiveSys_invertCorrect : bijectiveSys.InvertCorrect := by
  intro _ _ y xOpt hx
  simp only [bijectiveSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
  subst hx
  exact ⟨y, rfl, rfl⟩

example : (detScheme (M := ℕ) bijectiveSys).Correct :=
  detScheme_correct bijectiveSys_invertCorrect

example : (saltedScheme (M := ℕ) bijectiveSys (ZMod 5)).Correct :=
  saltedScheme_correct bijectiveSys_invertCorrect

/-- Zero-sign, one-hash forger against `detScheme bijectiveSys`: queries `H 0` and outputs
`(0, some y)`. -/
private def bijectiveDetForger :
    Unit → ProbOracleComp (ROMSignature.ForgerSpec ℕ ℕ (Option (ZMod 5)) (ZMod 5))
      (ℕ × Option (ZMod 5)) := fun _ => do
  let y ← ProbOracleComp.query
    (spec := ROMSignature.ForgerSpec ℕ ℕ (Option (ZMod 5)) (ZMod 5)) (.inr 0)
  return (0, some y)

example : ProbForgerCallBounded bijectiveDetForger 0 1 := by
  intro _
  refine ⟨?_, ?_⟩
  · exact (OracleComp.IsCostBounded.query
      (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost) (Sum.inr (.inr 0))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.query
      (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost) (Sum.inr (.inr 0))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- `bijectiveDetForger` wins `detScheme bijectiveSys` with probability `1`. -/
example :
    Game.succProbability
      (ROMSignature.worldGame (detScheme bijectiveSys) bijectiveDetForger eufCmaAccept) = 1 := by
  have h :
      ROMSignature.worldGame (detScheme bijectiveSys) bijectiveDetForger eufCmaAccept =
        PMF.pure true := by
    simp only [ROMSignature.worldGame, detScheme, bijectiveSys, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hconst : ∀ f : ZMod 5 → Option (ZMod 5),
        Interactive.World.eval (ROMSignature.world (detScheme bijectiveSys) ((), f))
          (ROMSignature.worldRealize (detScheme bijectiveSys) () (bijectiveDetForger ())
            eufCmaAccept) = PMF.pure true := by
      intro f
      rw [ROMSignature.eval_world_worldRealize, ROMSignature.runLoggedForger,
        ProbOracleComp.runWith_run_interpret]
      simp only [bijectiveDetForger, detScheme, bijectiveSys, TrapdoorPreimageSystem.check,
        eufCmaAccept, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, ROMSignature.logSigning, ROMSignature.forgerWorldImpl,
        OracleComp.sumHandler, StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      change ((ROMSignature.oracle (ZMod 5) 0).run []).bind _ = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
      have hstep : ∀ y : ZMod 5,
          ((OracleComp.interpret (ROMSignature.oracle (ZMod 5))
              (do let y' ← OracleComp.query 0; pure (decide (y = y')))).run [(0, y)]).bind
            (fun verified => PMF.pure verified.1) = PMF.pure true := by
        intro y
        change (((ROMSignature.oracle (ZMod 5) 0).run [(0, y)]).bind
          (fun x => PMF.pure (decide (y = x.1), x.2))).bind _ = _
        rw [ROMSignature.run_oracle_of_lookup_eq_some (c := y) (by simp)]
        simp [PMF.pure_bind]
      simp only [List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true, PMF.pure_bind]
      trans ((PMF.uniformOfFintype (ZMod 5)).bind fun _ => PMF.pure true)
      · congr 1; funext y; exact hstep y
      · exact PMF.bind_const _ _
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    trans ((PMF.pi fun y : ZMod 5 => PMF.pure (some y)).bind fun _ => PMF.pure true)
    · congr 1; funext f; exact hconst f
    · exact PMF.bind_const _ _
  simp [Game.succProbability, h]

/-- Zero-sign, one-hash forger against `saltedScheme bijectiveSys (ZMod 5)`. -/
private def bijectiveSaltedForger :
    Unit → ProbOracleComp
      (ROMSignature.ForgerSpec ℕ (ℕ × ZMod 5) (ZMod 5 × Option (ZMod 5)) (ZMod 5))
      (ℕ × (ZMod 5 × Option (ZMod 5))) := fun _ => do
  let y ← ProbOracleComp.query
    (spec := ROMSignature.ForgerSpec ℕ (ℕ × ZMod 5) (ZMod 5 × Option (ZMod 5)) (ZMod 5))
    (.inr (0, 0))
  return (0, (0, some y))

/-- `bijectiveSaltedForger` wins `saltedScheme bijectiveSys (ZMod 5)` with probability `1`. -/
example :
    Game.succProbability
      (ROMSignature.worldGame (saltedScheme bijectiveSys (ZMod 5))
        bijectiveSaltedForger eufCmaAccept) = 1 := by
  have h :
      ROMSignature.worldGame (saltedScheme bijectiveSys (ZMod 5))
        bijectiveSaltedForger eufCmaAccept = PMF.pure true := by
    simp only [ROMSignature.worldGame, saltedScheme, bijectiveSys, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [ROMSignature.eval_world_worldRealize, ROMSignature.runLoggedForger,
      ProbOracleComp.runWith_run_interpret]
    simp only [bijectiveSaltedForger, TrapdoorPreimageSystem.check,
      eufCmaAccept, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, ROMSignature.logSigning, ROMSignature.forgerWorldImpl,
      OracleComp.sumHandler, StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    change ((ROMSignature.oracle (ZMod 5) (0, 0)).run []).bind _ = _
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
    have hstep : ∀ y : ZMod 5,
        ((OracleComp.interpret (ROMSignature.oracle (ZMod 5))
            (do
              let y' ← OracleComp.query ((0 : ℕ), (0 : ZMod 5))
              pure (decide (y = y')))).run
          [(((0 : ℕ), (0 : ZMod 5)), y)]).bind
          (fun verified => PMF.pure verified.1) = PMF.pure true := by
      intro y
      change (((ROMSignature.oracle (ZMod 5) ((0 : ℕ), (0 : ZMod 5))).run
          [(((0 : ℕ), (0 : ZMod 5)), y)]).bind
        (fun x => PMF.pure (decide (y = x.1), x.2))).bind _ = _
      rw [ROMSignature.run_oracle_of_lookup_eq_some (c := y) (by simp)]
      simp [PMF.pure_bind]
    simp only [List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true, PMF.pure_bind]
    trans ((PMF.uniformOfFintype (ZMod 5)).bind fun _ => PMF.pure true)
    · congr 1; funext y; exact hstep y
    · exact PMF.bind_const _ _
  simp [Game.succProbability, h]

/-- Keyless injective commitment `(nf, ctx, credit)` ignoring opening randomness. -/
private def testCom (nf ctx t _r : ℕ) : ℕ × ℕ × ℕ := (nf, ctx, t)

/-- Keyless `Crypto.Commitment.Scheme` wrapping `testCom`. -/
private def testComScheme :
    Crypto.Commitment.Scheme Unit (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) ℕ where
  keyGen := pure ()
  commit _ m := pure (m, 0)
  verify _ m c _ := decide (m = c)
  nontrivial_msg := ⟨(0, 0, 0), (0, 0, 1), by decide⟩

/-- Conservation adversary against `detScheme bijectiveSys`: queries `H ((1, 1, 10), 0)` directly
without issuing, then submits a forged spend of debit `5`, winning conservation (`0 + 0 < 5`). -/
private def bijectiveConsForger :
    ROMExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ) Unit (Option (ZMod 5))
      ((ℕ × ℕ × ℕ) × ℕ) (ZMod 5) := fun _ => do
  let y ← ProbOracleComp.query
    (spec := (fun _ : Request ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) => Option (Option (ZMod 5))) ⊕ₒ
      (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inr ((1, 1, 10), 0))
  let _ ← ProbOracleComp.query
    (spec := (fun _ : Request ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) => Option (Option (ZMod 5))) ⊕ₒ
      (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inl (.spend
      { ctx := 1, nullifier := 1, debit := 5, refund := 0, changeCommitment := (2, 1, 5),
        oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
        newNullifier := 2, newCredit := 5, newOpening := 0 }))
  return 1

/-- `bijectiveConsForger` wins `romExtractedConservationExperiment` with probability `1`
(non-vacuity / winnability witness). -/
example :
    Game.succProbability
      (romExtractedConservationExperiment testCom (detScheme bijectiveSys)
        bijectiveConsForger) = 1 := by
  have h :
      romExtractedConservationExperiment testCom (detScheme bijectiveSys)
        bijectiveConsForger = PMF.pure true := by
    simp only [romExtractedConservationExperiment, runROMExtractedConservation, detScheme,
      bijectiveSys, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_bind]
    have hconst : ∀ f : ZMod 5 → Option (ZMod 5),
        (ProbOracleComp.runWith
          (romExtractedIssuerHandler testCom (detScheme bijectiveSys) ((), (), f))
          (bijectiveConsForger ()) ([], [])).map
          (fun (targetCtx, _, accepted) =>
            decide (issuedAmount accepted targetCtx + grantedRefund accepted targetCtx <
              spentDebit accepted targetCtx)) = PMF.pure true := by
      intro f
      simp only [bijectiveConsForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, romExtractedIssuerHandler, detScheme, bijectiveSys,
        TrapdoorPreimageSystem.check, testCom, Credit.target, SpendRequest.inputNote,
        hasSpentNullifier, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
        PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind]
      have hstep : ∀ y : ZMod 5,
          (((((ROMSignature.oracle (ZMod 5) ((1, 1, 10), 0)).run [(((1, 1, 10), 0), y)]).bind
              fun x => PMF.pure (decide (y = x.1), x.2)).bind fun x =>
            if x.1 = true then
              (((ROMSignature.oracle (ZMod 5) ((2, 1, 5), 0)).run x.2).bind
                fun x' => PMF.pure (f x'.1, x'.2)).bind fun x' =>
                PMF.pure (some x'.1, x'.2, [Request.spend
                  { ctx := 1, nullifier := 1, debit := 5, refund := 0,
                    changeCommitment := (2, 1, 5), oldCredit := 10, oldOpening := 0,
                    oldRefund := 0, signature := some y, newNullifier := 2, newCredit := 5,
                    newOpening := 0 }])
            else PMF.pure (none, x.2, [])).bind fun (_, _, accepted) =>
              PMF.pure (decide (issuedAmount accepted 1 + grantedRefund accepted 1 <
                spentDebit accepted 1))) = PMF.pure true := by
        intro y
        rw [ROMSignature.run_oracle_of_lookup_eq_some (c := y) (by rfl)]
        simp only [PMF.pure_bind, decide_true, ↓reduceIte, PMF.bind_bind]
        rw [ROMSignature.run_oracle_of_lookup_eq_none (by simp)]
        simp only [PMF.bind_bind, PMF.pure_bind, issuedAmount, grantedRefund, spentDebit,
          issuesIn, spendsIn, spends]
        exact PMF.bind_const (PMF.uniformOfFintype (ZMod 5)) (PMF.pure true)
      simp only [PMF.pure_bind]
      trans ((PMF.uniformOfFintype (ZMod 5)).bind fun _ => PMF.pure true)
      · congr 1; funext y; exact hstep y
      · exact PMF.bind_const _ _
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    trans ((PMF.pi fun y : ZMod 5 => PMF.pure (some y)).bind fun _ => PMF.pure true)
    · congr 1; funext f; exact hconst f
    · exact PMF.bind_const _ _
  simp [Game.succProbability, h]

/-- Honest non-overspending adversary: issues `10` in context `1` and does not overspend. -/
private def honestConsAdversary :
    ROMExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ) Unit (Option (ZMod 5))
      ((ℕ × ℕ × ℕ) × ℕ) (ZMod 5) := fun _ => do
  let _ ← ProbOracleComp.query
    (spec := (fun _ : Request ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) => Option (Option (ZMod 5))) ⊕ₒ
      (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inl (.issue
      { ctx := 1, amount := 10, commitment := (1, 1, 10), nullifier := 1, opening := 0 }))
  return 1

example :
    Game.succProbability
      (romExtractedConservationExperiment testCom (detScheme bijectiveSys)
        honestConsAdversary) = 0 := by
  have h :
      romExtractedConservationExperiment testCom (detScheme bijectiveSys)
        honestConsAdversary = PMF.pure false := by
    simp only [romExtractedConservationExperiment, runROMExtractedConservation, detScheme,
      bijectiveSys, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_bind]
    have hconst : ∀ f : ZMod 5 → Option (ZMod 5),
        (ProbOracleComp.runWith
          (romExtractedIssuerHandler testCom (detScheme bijectiveSys) ((), (), f))
          (honestConsAdversary ()) ([], [])).map
          (fun (targetCtx, _, accepted) =>
            decide (issuedAmount accepted targetCtx + grantedRefund accepted targetCtx <
              spentDebit accepted targetCtx)) = PMF.pure false := by
      intro f
      simp only [honestConsAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, romExtractedIssuerHandler, detScheme, bijectiveSys, testCom,
        decide_true, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
        PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      change (((ROMSignature.oracle (ZMod 5) ((1, 1, 10), 0)).run []).bind
        fun x => PMF.pure (f x.1, x.2)).bind _ = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl)]
      simp only [PMF.bind_bind, PMF.pure_bind, issuedAmount, grantedRefund, spentDebit,
        issuesIn, spendsIn, spends]
      exact PMF.bind_const (PMF.uniformOfFintype (ZMod 5)) (PMF.pure false)
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    trans ((PMF.pi fun y : ZMod 5 => PMF.pure (some y)).bind fun _ => PMF.pure false)
    · congr 1; funext f; exact hconst f
    · exact PMF.bind_const _ _
  simp [Game.succProbability, h]

/-! ### 3. Negative boundary 1: unhashed raw UOV breaks with probability `1` -/

example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
    ProbComp (Option (Fin (1 + 1) → ZMod 5))) :
    ProbComp.eval
        ((idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme.eufCmaExperiment UOV.rawZeroForger) =
      PMF.pure true :=
  UOV.eval_rawZeroForger derive

private def testSquare : QuadraticMap (ZMod 5) (ZMod 5) (ZMod 5) := QuadraticMap.sq

example :
    (ProbComp.eval ((UOV.rescaleAttack (X := ZMod 5) (2 : ZMod 5)
      (((2 : ZMod 5) * 2)⁻¹ • (1 : ZMod 5))).runLog (fun _ => pure 2))).map
      (fun result => decide (testSquare result.1 = 1 ∧
        (1 : ZMod 5) ∉ result.2.map Prod.fst ∧ result.2.length = 1)) = PMF.pure true := by
  apply UOV.rescaleAttack_freshTarget testSquare 2 1 (by decide) (by decide) (by decide)
  intro answer hmem
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  subst answer
  norm_num [testSquare, QuadraticMap.sq_apply, smul_eq_mul]
  exact (inv_eq_of_mul_eq_one_left (by decide : (4 : ZMod 5) * 4 = 1)).symm

/-! ### 4. Negative boundary 2: small salt space `Salt = Unit` makes the slack trivial (`1`) -/

/-- A `1`-sign, `1`-hash forger against `saltedScheme sys Unit`: every signing call uses the sole
salt `() : Unit`, colliding with its prior `H (0, ())` query with probability `1`. -/
private def unitSaltForger {PK Preimage Target : Type} :
    PK → ProbOracleComp
      (ROMSignature.ForgerSpec ℕ (ℕ × Unit) (Unit × Option Preimage) Target)
      (ℕ × (Unit × Option Preimage)) := fun _ => do
  let _ ← ProbOracleComp.query
    (spec := ROMSignature.ForgerSpec ℕ (ℕ × Unit) (Unit × Option Preimage) Target) (.inr (0, ()))
  let sig ← ProbOracleComp.query
    (spec := ROMSignature.ForgerSpec ℕ (ℕ × Unit) (Unit × Option Preimage) Target) (.inl 0)
  return (1, sig)

private theorem unitSaltForger_callBounded {PK Preimage Target : Type} :
    ProbForgerCallBounded (unitSaltForger (PK := PK) (Preimage := Preimage) (Target := Target))
      1 1 := by
  intro _
  refine ⟨?_, ?_⟩
  · exact (OracleComp.IsCostBounded.query
      (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost) (Sum.inr (.inr (0, ())))).bind
      fun _ => (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost) (Sum.inr (.inl 0))).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.query
      (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost) (Sum.inr (.inr (0, ())))).bind
      fun _ => (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost) (Sum.inr (.inl 0))).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- At `|Salt| = 1` (`Salt = Unit`) and `q_S = 1, q_H = 1`, the slack term equals `1`, so the
bound is trivial at `|Salt| = 1`. -/
example {PK SK Preimage Target : Type} [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Finite Preimage] (sys : TrapdoorPreimageSystem PK SK Target Preimage) :
    Game.succProbability
        (ROMSignature.worldGame (saltedScheme sys Unit) unitSaltForger eufCmaAccept) ≤
      (1 + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys Unit 1 unitSaltForger)) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys Unit unitSaltForger))
        (psExperimentSim sys (saltedPSDistinguisher sys Unit unitSaltForger)) + 1 := by
  have := saltedRomWorldEufCma_succProbability_le sys unitSaltForger unitSaltForger_callBounded
  simpa using this

/-- Increasing the salt space to `Fin 64` reduces the same `(q_S = 1, q_H = 1)` slack term to
`1 / 64`. -/
example {PK SK M Preimage Target : Type} [DecidableEq M] [DecidableEq Target] [Fintype Target]
    [Nonempty Target] [Finite Preimage] (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Fin 64) (Fin 64 × Option Preimage) Target)
      (M × (Fin 64 × Option Preimage)))
    (h : ProbForgerCallBounded forger 1 1) :
    Game.succProbability
        (ROMSignature.worldGame (saltedScheme sys (Fin 64)) forger eufCmaAccept) ≤
      (1 + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys (Fin 64) 1 forger)) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys (Fin 64) forger))
        (psExperimentSim sys (saltedPSDistinguisher sys (Fin 64) forger)) + (64 : ℝ≥0)⁻¹ := by
  have := saltedRomWorldEufCma_succProbability_le sys forger h
  simpa using this

/-! ### 5. End-to-end ROM EUF-CMA and extracted+ROM credit-conservation clients -/

example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
      ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (A : ROMSignature.Forger
      (MultivariateQuadraticMap (ZMod 5) (Fin (1 + 1)) (Fin 1))
      ℕ (Fin 64 × Option (Fin (1 + 1) → ZMod 5)) (ℕ × Fin 64) (Fin 1 → ZMod 5))
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability
        (ROMSignature.eufCmaGame (saltedScheme (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)) A) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment (idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (saltedInverter (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64) q_H
              (liftForger A coinSampler))) +
      Experiment.advantage
        (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)
            (liftForger A coinSampler)))
        (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)
            (liftForger A coinSampler))) +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 64) : ℝ≥0)⁻¹ :=
  eufCmaGame_saltedScheme_succProbability_le (idealUOVSystem (ZMod 5) 1 1 derive)
    A coinSampler hcoins hA

example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
      ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (A : ROMSignature.Forger
      (MultivariateQuadraticMap (ZMod 5) (Fin (1 + 1)) (Fin 1))
      ℕ (Option (Fin (1 + 1) → ZMod 5)) ℕ (Fin 1 → ZMod 5))
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability
        (ROMSignature.eufCmaGame (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment (idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (detInverter (idealUOVSystem (ZMod 5) 1 1 derive) q_H (liftForger A coinSampler))) +
        Experiment.advantage
          (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
            (detPSOneDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) q_H
              (liftForger A coinSampler)))
          (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
            (detPSOneDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) q_H
              (liftForger A coinSampler)))) +
      Experiment.advantage
        (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (liftForger A coinSampler)))
        (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (liftForger A coinSampler))) +
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card (Fin 1 → ZMod 5) : ℝ≥0)⁻¹ :=
  eufCmaGame_detScheme_succProbability_le (idealUOVSystem (ZMod 5) 1 1 derive)
    A coinSampler hcoins hA

/-- End-to-end extracted+ROM credit conservation instantiated on `idealUOVSystem` (deterministic
unsalted `Tag`) and keyless `testComScheme`. -/
example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
      ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (A : ROMExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ)
      (MultivariateQuadraticMap (ZMod 5) (Fin (1 + 1)) (Fin 1))
      (Option (Fin (1 + 1) → ZMod 5)) ((ℕ × ℕ × ℕ) × ℕ) (Fin 1 → ZMod 5))
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romExtractedConservationExperiment testCom
          (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment (idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (detInverter (idealUOVSystem (ZMod 5) 1 1 derive) (q_H + q_R)
              (romTargetForger testCom (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A))) +
        Experiment.advantage
          (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
            (detPSOneDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (q_H + q_R)
              (romTargetForger testCom (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A)))
          (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
            (detPSOneDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (q_H + q_R)
              (romTargetForger testCom (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A)))) +
      Experiment.advantage
        (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive)
            (romTargetForger testCom (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A)))
        (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive)
            (romTargetForger testCom (detScheme (idealUOVSystem (ZMod 5) 1 1 derive)) A))) +
      ((q_R + (q_H + q_R)).choose 2 : ℝ≥0) * (Fintype.card (Fin 1 → ZMod 5) : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (testComScheme.bindingExperiment
          (detCommitmentBindingReduction testCom (idealUOVSystem (ZMod 5) 1 1 derive) A)) :=
  romExtractedConservationExperiment_detScheme_succProbability_le testCom testComScheme
    (fun _ _ _ _ _ _ => rfl) (idealUOVSystem (ZMod 5) 1 1 derive) A hA

/-- End-to-end extracted+ROM credit conservation instantiated on `idealUOVSystem` (salted `Tag`
with `Salt = Fin 64`) and keyless `testComScheme`. -/
example (derive : IdealKeyMaterial (ZMod 5) 1 1 → (Fin 1 → ZMod 5) →
      ProbComp (Option (Fin (1 + 1) → ZMod 5)))
    (A : ROMExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ)
      (MultivariateQuadraticMap (ZMod 5) (Fin (1 + 1)) (Fin 1))
      (Fin 64 × Option (Fin (1 + 1) → ZMod 5))
      (((ℕ × ℕ × ℕ) × ℕ) × Fin 64) (Fin 1 → ZMod 5))
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romExtractedConservationExperiment testCom
          (saltedScheme (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment (idealUOVSystem (ZMod 5) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (saltedInverter (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64) (q_H + q_R)
              (romTargetForger testCom
                (saltedScheme (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)) A))) +
      Experiment.advantage
        (psExperimentReal (idealUOVSystem (ZMod 5) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)
            (romTargetForger testCom
              (saltedScheme (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)) A)))
        (psExperimentSim (idealUOVSystem (ZMod 5) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)
            (romTargetForger testCom
              (saltedScheme (idealUOVSystem (ZMod 5) 1 1 derive) (Fin 64)) A))) +
      ((q_R * (q_H + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 64) : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (testComScheme.bindingExperiment
          (saltedCommitmentBindingReduction (Salt := Fin 64) testCom
            (idealUOVSystem (ZMod 5) 1 1 derive) A)) :=
  romExtractedConservationExperiment_saltedScheme_succProbability_le testCom testComScheme
    (fun _ _ _ _ _ _ => rfl) (idealUOVSystem (ZMod 5) 1 1 derive) A hA

end CslibFrontierTests.Crypto.UOVHashAndSign

/-!
## Clients and regressions for UOV bounded vinegar retries and cap lifting

Exercises `Cslib.Crypto.UOV.VinegarRetry` through an ordinary module import:
* exact finite-field matrix singularity probability over `ZMod 2` (`1 / 2` for `1 × 1`, `5 / 8` for
  `2 × 2`) and concrete 256-retry bounds for `UOV.F256` (`< 2⁻¹ ^ 2046`) and `UOV.F16`
  (`< 2⁻¹ ^ 1000`);
* generic `retrySome` regressions including `fuel = 0` and always-failing `pure none` edge cases
  alongside biased-coin zero conditional bias and `CloseTo` cap comparison;
* concrete `(v = 2, m = 2)` `BlockKeyMaterial` over `ZMod 2` with both singular (`0`) and
  invertible (`![0, 1]`) vinegar vectors, exact uniformity over `nonsingularPreimages`,
  unconditional uniform-`mixedBlock` bounds and concrete Markov bad-key lifting over `UOV.F256`
  via `blockKeyGen` and `blockKeyTrapdoorSystem`;
* concrete `TrapdoorPreimageSystem` (`halfFailSys` over `ZMod 5`) with a `2`-query
  `PSDistinguisher` and a concrete `1`-signing-query `ROMSignature.Forger`, instantiating
  `advantage_psExperimentReal_retry_cap_le`, `advantage_psExperimentReal_retry_conditioned_le`,
  and `eufCmaGame_saltedScheme_retryTrapdoorSystem_le`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.UOVVinegarRetry

open Cslib Cslib.Crypto Cslib.Crypto.UOV Cslib.Crypto.UOV.HashAndSign
open Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability Matrix
open scoped ENNReal NNReal BigOperators

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Exact finite-field matrix singularity and 256-retry bounds -/

example : PMF.singularMatrixProb (ZMod 2) 1 = 1 / 2 := by
  rw [PMF.singularMatrixProb_eq]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard, Finset.prod_range_one]
  norm_num

example : PMF.singularMatrixProb (ZMod 2) 2 = 5 / 8 := by
  rw [PMF.singularMatrixProb_eq]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

example :
    PMF.singularMatrixProb F256 45 ^ 256 < ((2 : ℝ)⁻¹) ^ 2046 ∧
      PMF.singularMatrixProb F16 45 ^ 256 < ((2 : ℝ)⁻¹) ^ 1000 :=
  ⟨f256_singularMatrixProb_pow_256_lt 45, f16_singularMatrixProb_pow_256_lt 45⟩

/-! ### 2. Generic `retrySome` regressions (including `fuel = 0` and always-failing) -/

private noncomputable def coinAttempt : ProbComp (Option Bool) := do
  let x ← ProbComp.uniform (Fin 4)
  return if x.val < 2 then none else if x.val = 2 then some true else some false

private theorem eval_coinAttempt_none : ProbComp.eval coinAttempt none = (2 : ℝ≥0∞)⁻¹ := by
  simp only [coinAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  norm_num
  have hreal := congrArg ENNReal.ofReal (show (4⁻¹ + 4⁻¹ : ℝ) = 2⁻¹ by norm_num)
  simpa [ENNReal.ofReal_add] using hreal

private theorem eval_coinAttempt_some (b : Bool) :
    ProbComp.eval coinAttempt (some b) = (4 : ℝ≥0∞)⁻¹ := by
  simp only [coinAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  cases b <;> norm_num

private theorem coinAttempt_hasGood :
    ∃ o ∈ ({o : Option Bool | o.isSome = true} : Set (Option Bool)),
      o ∈ (ProbComp.eval coinAttempt).support := by
  refine ⟨some true, rfl, ?_⟩
  rw [PMF.mem_support_iff, eval_coinAttempt_some]
  norm_num

example :
    ProbComp.eval (retrySome coinAttempt 3) none = ((2 : ℝ≥0∞)⁻¹) ^ 3 ∧
      ProbComp.eval (retrySome coinAttempt 3) (some true) =
        ProbComp.eval (retrySome coinAttempt 3) (some false) ∧
      CloseTo (ProbComp.eval (retrySome coinAttempt 3))
        (conditionedSome coinAttempt coinAttempt_hasGood) (((2 : ℝ≥0∞)⁻¹) ^ 3) ∧
      CloseTo (ProbComp.eval (retrySome coinAttempt 2))
        (ProbComp.eval (retrySome coinAttempt 5)) (((2 : ℝ≥0∞)⁻¹) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_retrySome_none, eval_coinAttempt_none]
  · simp only [eval_retrySome_some, eval_coinAttempt_some]
  · exact closeTo_retrySome_conditioned coinAttempt coinAttempt_hasGood 3 eval_coinAttempt_none.le
  · simpa using closeTo_retrySome_retrySome coinAttempt 2 5 eval_coinAttempt_none.le

-- Edge cases: `fuel = 0` and always-failing `pure none` without any `hgood` hypothesis.
example :
    ProbComp.eval (retrySome coinAttempt 0) none = 1 ∧
      ProbComp.eval (retrySome coinAttempt 0) (some true) = 0 ∧
      ProbComp.eval (retrySome (pure none : ProbComp (Option Bool)) 5) none = 1 ∧
      CloseTo (ProbComp.eval (retrySome (pure none : ProbComp (Option Bool)) 5))
        (totalConditionedSome (pure none : ProbComp (Option Bool))) ((1 : ℝ≥0∞) ^ 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [eval_retrySome_none]
  · simp [eval_retrySome_some]
  · simp [eval_retrySome_none, ProbComp.eval_pure]
  · exact closeTo_retrySome_totalConditionedSome (pure none : ProbComp (Option Bool)) 5 (by simp)

/-! ### 3. Concrete `BlockKeyMaterial`, uniform `mixedBlock`, and Markov `blockKeyGen` -/

private def testBlockKey : BlockKeyMaterial (ZMod 2) 2 2 where
  oilMatrix := !![1, 0; 0, 1]
  vinegarBlock
    | 0 => !![1, 1; 0, 0]
    | 1 => 0
  mixedBlock
    | 0 => 0
    | 1 => !![1, 0; 0, 1]
  isUpperTriangular_vinegarBlock i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢

private theorem sampleVinegar_in_good :
    (![0, 1] : Fin 2 → ZMod 2) ∈ goodVinegars testBlockKey := by
  unfold goodVinegars
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

private theorem zeroVinegar_not_in_good :
    (0 : Fin 2 → ZMod 2) ∉ goodVinegars testBlockKey := by
  unfold goodVinegars
  rw [Finset.mem_filter]
  intro ⟨_, hdet⟩
  revert hdet
  decide

example :
    (0 : Fin 2 → ZMod 2) ∉ goodVinegars testBlockKey ∧
      (![0, 1] : Fin 2 → ZMod 2) ∈ goodVinegars testBlockKey ∧
      (nonsingularPreimages testBlockKey ![1, 1]).card = (goodVinegars testBlockKey).card := by
  refine ⟨zeroVinegar_not_in_good, sampleVinegar_in_good,
    card_nonsingularPreimages testBlockKey ![1, 1]⟩

example {s : Fin (2 + 2) → ZMod 2}
    (hs : s ∈ nonsingularPreimages testBlockKey ![1, 1]) :
    testBlockKey.publicMap s = ![1, 1] :=
  (Finset.mem_filter.mp hs).2.1

example (target : Fin 2 → ZMod 2) :
    ∃ hretry : ∃ o ∈ ({o : Option (Fin (2 + 2) → ZMod 2) | o.isSome = true} : Set _),
        o ∈ (ProbComp.eval (blockVinegarRetrySign testBlockKey target 4)).support,
      (ProbComp.eval (blockVinegarRetrySign testBlockKey target 4)).filter
          {o : Option (Fin (2 + 2) → ZMod 2) | o.isSome = true} hretry =
        (PMF.uniformOfFinset (nonsingularPreimages testBlockKey target)
          ⟨(equivGoodVinegarsNonsingularPreimages testBlockKey target
            ⟨![0, 1], sampleVinegar_in_good⟩).val,
            (equivGoodVinegarsNonsingularPreimages testBlockKey target
              ⟨![0, 1], sampleVinegar_in_good⟩).property⟩).map some :=
  filter_blockVinegarRetrySign_eq_uniform testBlockKey target (by decide) _

example {v m : ℕ} (O : Matrix (Fin v) (Fin m) F256) (P₁ : Fin m → Matrix (Fin v) (Fin v) F256)
    (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) (u : Fin v → F256) (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) F256)).map
        (fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) F256) ∧
      ((PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) F256)).toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det}) ≤
        (255 : ℝ≥0∞)⁻¹ := by
  refine ⟨map_uniform_mixedBlock_signingSystemMatrix O P₁ hP₁ hu, ?_⟩
  have h := uniform_mixedBlock_singularity_le_of_ne_zero O P₁ hP₁ hu
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  exact h.trans_eq (by norm_num)

example {m : ℕ} (O : Matrix (Fin 2) (Fin m) F256)
    (P₁ : Fin m → Matrix (Fin 2) (Fin 2) F256) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin 2) (Fin m) F256)).toOuterMeasure
        {P₂ | (16 : ℝ≥0∞)⁻¹ ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁)} ≤
      ((256 : ℝ≥0∞)⁻¹ ^ 2 + (255 : ℝ≥0∞)⁻¹) / (16 : ℝ≥0∞)⁻¹ ∧
      ((256 : ℝ≥0∞)⁻¹ ^ 2 + (255 : ℝ≥0∞)⁻¹) / (16 : ℝ≥0∞)⁻¹ < 1 := by
  have h := uniform_mixedBlock_markov_vinegarSingularity_le O P₁ hP₁
    (t := (16 : ℝ≥0∞)⁻¹) (by norm_num) (by norm_num)
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq ?_, ?_⟩
  · norm_num
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul,
      ← ENNReal.toReal_lt_toReal
        (ENNReal.add_ne_top.mpr
          ⟨ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)),
            ENNReal.inv_ne_top.mpr (by norm_num)⟩)
        (ENNReal.inv_ne_top.mpr (by norm_num))]
    rw [ENNReal.toReal_add (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
        (ENNReal.inv_ne_top.mpr (by norm_num)),
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num

private def twoQueryBlockDist :
    PSDistinguisher (MultivariateQuadraticMap F256 (Fin (2 + 2)) (Fin 2))
      (Fin 2 → F256) (Fin (2 + 2) → F256) := fun _ => do
  let p₁ ← ProbOracleComp.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()
  let p₂ ← ProbOracleComp.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()
  return p₁.2.isSome && p₂.2.isSome

private theorem twoQueryBlockDist_bounded
    (pk : MultivariateQuadraticMap F256 (Fin (2 + 2)) (Fin 2)) :
    (twoQueryBlockDist pk).IsQueryBounded 2 := by
  dsimp only [twoQueryBlockDist]
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()).bind
      (m := 1) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => (Fin 2 → F256) × Option (Fin (2 + 2) → F256)) ()).bind
      (m := 0) fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

example :
    Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 4)
          twoQueryBlockDist)
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 8)
          twoQueryBlockDist) ≤
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 4 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ ∧
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 4 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ < 1 := by
  have h := advantage_psExperimentReal_blockKeyRetry_cap_le (𝔽 := F256) (v := 2) (m := 2)
    twoQueryBlockDist twoQueryBlockDist_bounded (τ := (16 : ℝ≥0)⁻¹) (by positivity) 4 8
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq (by norm_num), ?_⟩
  exact_mod_cast (by norm_num :
    (2 : ℝ) * ((16 : ℝ)⁻¹) ^ 4 + (((256 : ℝ)⁻¹) ^ 2 + (255 : ℝ)⁻¹) / (16 : ℝ)⁻¹ < 1)

example :
    Game.advantage
        (ProbComp.eval (psExperimentReal
          (retryTrapdoorSystem (blockKeyTrapdoorSystem F256 2 2) 8) twoQueryBlockDist))
        ((ProbComp.eval (blockKeyGen F256 2 2)).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype (Fin 2 → F256)).bind fun y =>
              (totalConditionedSome (blockVinegarAttempt keys.2 y)).map (y, ·))
            (twoQueryBlockDist keys.1)) ≤
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 8 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ ∧
      (2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 8 +
        (((256 : ℝ≥0)⁻¹) ^ 2 + (255 : ℝ≥0)⁻¹) / (16 : ℝ≥0)⁻¹ < 1 := by
  have h := advantage_psExperimentReal_blockKeyRetry_conditioned_le (𝔽 := F256) (v := 2) (m := 2)
    twoQueryBlockDist twoQueryBlockDist_bounded (τ := (16 : ℝ≥0)⁻¹) (by positivity) 8
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  refine ⟨h.trans_eq (by norm_num), ?_⟩
  exact_mod_cast (by norm_num :
    (2 : ℝ) * ((16 : ℝ)⁻¹) ^ 8 + (((256 : ℝ)⁻¹) ^ 2 + (255 : ℝ)⁻¹) / (16 : ℝ)⁻¹ < 1)

/-! ### 4. Concrete `TrapdoorPreimageSystem` retry-cap lifting and worked composition -/

private noncomputable def halfFailSys :
    TrapdoorPreimageSystem Unit Unit (ZMod 5) (ZMod 5) where
  keyGen := pure ((), ())
  eval _ x := x
  invert _ y := do
    let ok ← ProbComp.uniform Bool
    return if ok then some y else none
  samplePreimage _ := ProbComp.uniform (ZMod 5)

private theorem halfFailSys_failProb (y : ZMod 5) :
    ProbComp.eval (halfFailSys.invert () y) none ≤ (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  simp only [halfFailSys, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, reduceCtorEq, mul_one, mul_zero, zero_add]
  rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, Nat.cast_two]

private def twoQueryDist : PSDistinguisher Unit (ZMod 5) (ZMod 5) := fun _ => do
  let p₁ ← ProbOracleComp.query (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()
  let p₂ ← ProbOracleComp.query (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()
  return p₁.2.isSome && p₂.2.isSome

private theorem twoQueryDist_bounded (pk : Unit) : (twoQueryDist pk).IsQueryBounded 2 := by
  dsimp only [twoQueryDist]
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()).bind (m := 1) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : Unit => ZMod 5 × Option (ZMod 5)) ()).bind (m := 0) fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

example :
    Experiment.advantage (psExperimentReal (retryTrapdoorSystem halfFailSys 2) twoQueryDist)
        (psExperimentReal (retryTrapdoorSystem halfFailSys 8) twoQueryDist) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 2 := by
  have h := advantage_psExperimentReal_retry_cap_le halfFailSys twoQueryDist twoQueryDist_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 2 8
  simpa using h

example :
    Game.advantage
        (ProbComp.eval (psExperimentReal (retryTrapdoorSystem halfFailSys 8) twoQueryDist))
        ((ProbComp.eval halfFailSys.keyGen).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype (ZMod 5)).bind fun y =>
              (totalConditionedSome (halfFailSys.invert keys.2 y)).map (y, ·))
            (twoQueryDist keys.1)) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 8 :=
  advantage_psExperimentReal_retry_conditioned_le halfFailSys twoQueryDist twoQueryDist_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 8

private noncomputable def oneSignQueryForger :
    ROMSignature.Forger Unit ℕ (Fin 16 × Option (ZMod 5)) (ℕ × Fin 16) (ZMod 5) where
  Coins := Unit
  coins := pure ()
  forge _ _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec ℕ (ℕ × Fin 16) (Fin 16 × Option (ZMod 5)) (ZMod 5))
      (Sum.inl 0)
    return (1, (0, none))

private theorem oneSignQueryForger_bounded : oneSignQueryForger.CallBounded 1 0 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩

example :
    Game.succProbability
        (ROMSignature.eufCmaGame
          (saltedScheme (retryTrapdoorSystem halfFailSys 8) (Fin 16)) oneSignQueryForger) ≤
      (0 + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment (retryTrapdoorSystem halfFailSys 8).toRawScheme
            (fun _ => ProbComp.uniform (ZMod 5))
            (saltedInverter (retryTrapdoorSystem halfFailSys 8) (Fin 16) 0
              (liftForger oneSignQueryForger (pure ())))) +
      Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem halfFailSys 16)
          (saltedPSDistinguisher (retryTrapdoorSystem halfFailSys 16) (Fin 16)
            (liftForger oneSignQueryForger (pure ()))))
        (psExperimentSim (retryTrapdoorSystem halfFailSys 16)
          (saltedPSDistinguisher (retryTrapdoorSystem halfFailSys 16) (Fin 16)
            (liftForger oneSignQueryForger (pure ())))) +
      (1 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ 8 +
      ((1 * 0 + Nat.choose 1 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 16) : ℝ≥0)⁻¹ := by
  simpa using eufCmaGame_saltedScheme_retryTrapdoorSystem_le halfFailSys oneSignQueryForger
    (pure ()) (by simp [oneSignQueryForger, ProbComp.eval_pure]) oneSignQueryForger_bounded
    (q := (2 : ℝ≥0)⁻¹) (fun _ _ => halfFailSys_failProb) 16 8

end CslibFrontierTests.Crypto.UOVVinegarRetry
