/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK

import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Tests for Language-Membership UC Zero-Knowledge from Sigma Protocols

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

public section

namespace CslibFrontierTests.Crypto.UCSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. End-to-end `fzkMembership` and `fcomVal` execution tests -/

/-- Concrete test relation on `Bool × Fin 3`: only statement `1` has a valid witness (`true`). -/
def testRel (w : Bool) (x : Fin 3) : Prop := w = true ∧ x = 1

instance : DecidableRel testRel := fun w x => inferInstanceAs (Decidable (w = true ∧ x = 1))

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

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Generator `(1, 0)` spanning a proper 1-dimensional subspace of `ZMod 7 × ZMod 7`. -/
abbrev schnorr7ProdGen : ZMod 7 × ZMod 7 := (1, 0)

/-- Linear Schnorr Sigma protocol in `ZMod 7 × ZMod 7` with generator `(1, 0)`. -/
noncomputable abbrev schnorr7Prod :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7ProdGen

/-- Non-surjective relation proved by `schnorr7Prod`: `w • (1, 0) = x`. -/
def schnorr7ProdRel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop := w • schnorr7ProdGen = x

instance : DecidableRel schnorr7ProdRel := fun w x =>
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

private theorem isQueryBounded_uniform_zmod7 : (ProbComp.uniform (ZMod 7)).IsQueryBounded 1 := by
  simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using ProbComp.isQueryBounded_unifFin _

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
    isQueryBounded_uniform_zmod7.bind fun r =>
      OracleComp.IsCostBounded.pure (r • schnorr7ProdGen, r) 0

private theorem schnorr7ProdSim_bounded (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    (schnorr7ProdSim x e).IsQueryBounded 1 := by
  simpa [schnorr7ProdSim] using
    isQueryBounded_uniform_zmod7.bind fun z =>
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
          isQueryBounded_replicate_one isQueryBounded_uniform_zmod7 (κ + 1)))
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
