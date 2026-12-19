/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS
public import CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind

/-!
# Zero-Knowledge Blinded Spartan Core Interactive Reduction (`spartanZKCore`)

This module composes the zero-knowledge blinded outer and inner Spartan sumchecks of
`CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding` with a hiding multilinear witness commitment
(`CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS`) into a multi-round plain-model
interactive reduction (`spartanZKCore`) and establishes exact completeness, exact `PerfectHVZK`,
and additive-error statistical `HVZK` (motivated by Setty ([Setty2020], CRYPTO 2020); original
formalization, no locally audited PDF theorem/section locators are claimed — see
`https://github.com/cslib-community/cslib-frontier/issues/13571`).

* `spartanZKCore`, `spartanZKCoreSim`: composes a hiding witness commitment (`PCS_w`), outer
  zero-check point `τ`, degree-3 `spartanOuterZKSumcheck`, inner linear-fold weights `r` emitting
  the claimed inner-fold sum `vClaim`, and degree-2 `spartanInnerZKSumcheck` on `spartanInnerRelIn`.
* `spartanZKCore_complete`: exact `0`-error completeness on satisfying sparse affine R1CS witnesses
  whenever `2 ≠ 0` and all inner masking polynomials are valid for `ComIn`.
* `spartanZKCore_perfectHVZK`, `spartanZKCore_hvzk_of_statHiding`: exact `PerfectHVZK` and
  statistical `(δ_w + δ_out + δ_in)`-HVZK against the witness-free simulator `spartanZKCoreSim`.

## Scope and model boundary

* `spartanZKCore` is a plain-model interactive reduction proving completeness and honest-verifier
  zero knowledge (`spartanZKCore_perfectHVZK`, `spartanZKCore_hvzk_of_statHiding`) for the
  sequentially composed witness commitment, degree-3 outer blinded sumcheck, inner fold challenge,
  and degree-2 inner blinded sumcheck.
* Stage 0 (`spartanZKCommitStage`, private) omits `comm_w` from its verifier output `(x, τ)`, and
  Stage 2 (`spartanZKFoldStage`, private) forwards `(x, claim.challenges, r)` and `(w, vClaim)`
  (computing `vClaim` directly from `w`) into `spartanInnerZKSumcheck`, dropping the outer
  `ZKSumcheckEnd` claim (`maskCommit`, `maskSum`, `foldChallenge`, `claim.value`) without
  outer-to-inner claim consistency or final PCS/Spark opening checks. Consequently, `spartanZKCore`
  proves completeness and transcript-level HVZK only, `spartanZKCore_complete` does not require
  `ComOut.ValidPoly` (required only for `ComOut.PerfectHiding` / `StatHiding` in
  `spartanZKCore_perfectHVZK` and `spartanZKCore_hvzk_of_statHiding`), soundness of the individual
  outer and inner blinded sumchecks is proved in
  `CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding`, and a future sound ZK Spartan core on
  `#13571` will need to retain both `comm_w` and outer-to-inner claim consistency.
* Two-channel BCS ROM straight-line knowledge soundness and language soundness for PCS-compiled
  Spartan+Spark live in `CslibFrontier.Crypto.Protocols.Spartan.NIZK`. Multi-round
  transcript-chained programmable-ROM zero knowledge, full multi-round BCS salt-based zero
  knowledge (`#6042`), combining computational hiding with computational extractability and
  succinct hiding PCS evaluation openings, and asymptotic PPT runtime certificates (`#5293`) remain
  follow-up work on `#13571`.

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.spartanZKCommitSpec`, `.spartanZKFoldSpec`,
  `.spartanZKCoreSpec`, `.spartanZKCore`, `.spartanZKCoreSim`.

## Main results

* `Cslib.Crypto.Protocols.Spartan.spartanZKCore_complete`, `.spartanZKCore_perfectHVZK`,
  `.spartanZKCore_hvzk_of_statHiding`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal

private def simAppendConst {s₁ s₂ : Spec} {S₁ : Type}
    (Sim₁ : S₁ → ProbComp (Transcript s₁)) (sim₂ : ProbComp (Transcript s₂)) (x : S₁) :
    ProbComp (Transcript (s₁ ++ s₂)) := do
  let τ₁ ← Sim₁ x
  let τ₂ ← sim₂
  return Transcript.append s₁ s₂ τ₁ τ₂

private lemma honestTranscript_append_eq {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂)
    (R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃)
    (x : S₁) (w : W₁) :
    (R₁.append R₂).honestTranscript x w =
      (plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
        (R₂.honestTranscript res.2.1 res.2.2).map (Transcript.append s₁ s₂ res.1) := by
  rw [Reduction.honestTranscript_eq_plainLaw, Reduction.plainLaw_run_append, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨τ₁, y, w'⟩ => ?_)
  rw [PMF.map_comp, Reduction.honestTranscript_eq_plainLaw, PMF.map_comp]
  rfl

private lemma relOut_of_mem_support_complete_zero {s : Spec} {S₁ W₁ S₂ W₂ : Type}
    {R : Reduction OracleSpec.empty OracleSpec.empty s S₁ W₁ S₂ W₂}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    (hComp : R.Complete World.plain rel₁ rel₂ 0) {x : S₁} {w : W₁} (hxw : rel₁ x w)
    {res : Transcript s × S₂ × W₂}
    (hmem : res ∈ (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).support) :
    rel₂ res.2.1 res.2.2 := by
  have h0 := hComp x w hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    nonpos_iff_eq_zero] at h0
  by_contra hnot
  have hzero : (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)) res = 0 :=
    nonpos_iff_eq_zero.mp <| h0 ▸ (PMF.toOuterMeasure_apply_singleton _ res ▸
      MeasureTheory.measure_mono fun y hy => by subst hy; exact fun h => hnot h.2)
  exact (PMF.mem_support_iff _ _).mp hmem hzero

private lemma bind_honest_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ : Type}
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂)
    (sim₂ : ProbComp (Transcript s₂)) (x : S₁) (w : W₁) :
    ((plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ res.1)) =
      (R₁.honestTranscript x w).bind fun τ₁ =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁) := by
  rw [Reduction.honestTranscript_eq_plainLaw, PMF.bind_map]
  rfl

private lemma eval_simAppendConst {s₁ s₂ : Spec} {S₁ : Type}
    (Sim₁ : S₁ → ProbComp (Transcript s₁)) (sim₂ : ProbComp (Transcript s₂)) (x : S₁) :
    ProbComp.eval (simAppendConst Sim₁ sim₂ x) =
      (ProbComp.eval (Sim₁ x)).bind fun τ₁ =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁) := by
  simp only [simAppendConst, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  rfl

private theorem hvzk_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {sim₂ : ProbComp (Transcript s₂)} {ε₁ ε₂ : ℝ≥0∞}
    (hComp₁ : R₁.Complete World.plain rel₁ rel₂ 0)
    (hZK₁ : R₁.HVZK rel₁ Sim₁ ε₁)
    (hZK₂ : R₂.HVZK rel₂ (fun _ => sim₂) ε₂) :
    (R₁.append R₂).HVZK rel₁ (simAppendConst Sim₁ sim₂) (ε₁ + ε₂) := by
  intro x w hxw
  change CloseTo ((R₁.append R₂).honestTranscript x w)
    (ProbComp.eval (simAppendConst Sim₁ sim₂ x)) (ε₁ + ε₂)
  rw [honestTranscript_append_eq, eval_simAppendConst, add_comm]
  have hmid :
      CloseTo
        ((plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
          (R₂.honestTranscript res.2.1 res.2.2).map (Transcript.append s₁ s₂ res.1))
        ((R₁.honestTranscript x w).bind fun τ₁ =>
          (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁))
        ε₂ := by
    rw [← bind_honest_append_constSim]
    refine CloseTo.bind_right _ fun res hmem =>
      (hZK₂ res.2.1 res.2.2 (relOut_of_mem_support_complete_zero hComp₁ hxw hmem)).map _
  exact hmid.trans ((hZK₁ x w hxw).bind_left _)

private theorem perfectHVZK_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {sim₂ : ProbComp (Transcript s₂)}
    (hComp₁ : R₁.Complete World.plain rel₁ rel₂ 0)
    (hZK₁ : R₁.PerfectHVZK rel₁ Sim₁)
    (hZK₂ : R₂.PerfectHVZK rel₂ (fun _ => sim₂)) :
    (R₁.append R₂).PerfectHVZK rel₁ (simAppendConst Sim₁ sim₂) := by
  intro x w hxw
  rw [honestTranscript_append_eq, eval_simAppendConst, ← hZK₁ x w hxw,
    ← bind_honest_append_constSim]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun res hmem => by
    rw [hZK₂ res.2.1 res.2.2 (relOut_of_mem_support_complete_zero hComp₁ hxw hmem)]

variable {F RandW CommitW ProofW RandO CommitO ProofO RandI CommitI ProofI : Type}
  [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Round specification for Stage 0 of `spartanZKCore`: witness commitment `CommitW` followed by
the outer zero-check challenge `τ : Fin (s + 1) → F`. -/
abbrev spartanZKCommitSpec (F CommitW : Type) (s : ℕ) : Spec :=
  [.prover CommitW (OracleInterface.full CommitW), .verifier (Fin (s + 1) → F)]

/-- Stage 0 of `spartanZKCore`: prover commits to `multilinearExtension w` using `PCS_w` and
`randW`; verifier samples `τ ← F^(s+1)` and emits `(x, τ)`. -/
private noncomputable def spartanZKCommitStage
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKCommitSpec F CommitW s)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (SparseAffineInstance F s k × (Fin (s + 1) → F)) ((Fin s → Bool) → F) where
  prover x w :=
    pure (show ProbOracleComp OracleSpec.empty
        (CommitW × ((Fin (s + 1) → F) → ProbOracleComp OracleSpec.empty _)) from do
      let rw ← ProbOracleComp.sample randW
      return (PCS_w.commit (multilinearExtension w) rw, fun τ => pure ((x, τ), w)))
  verifier :=
    { samplers := (ProbComp.uniform (Fin (s + 1) → F), ())
      decide := fun x c => pure (some (x, c.1)) }

private noncomputable def spartanZKCommitSim
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) : ProbComp (Transcript (spartanZKCommitSpec F CommitW s)) := do
  let rw ← randW
  let τ ← ProbComp.uniform (Fin (s + 1) → F)
  return (PCS_w.commit 0 rw, (τ, ()))

omit [DecidableEq F] in
private theorem spartanZKCommitStage_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    (spartanZKCommitStage (k := k) PCS_w randW).Complete World.plain
      SparseAffineInstance.Sat (fun p w => p.1.Sat w) 0 := by
  intro x w hsat
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [spartanZKCommitStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rw =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun τ => ?_
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, hsat⟩

omit [DecidableEq F] in
private lemma spartanZKCommitStage_honestTranscript
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) :
    (spartanZKCommitStage PCS_w randW).honestTranscript x w =
      ((ProbComp.eval randW).map (PCS_w.commit (multilinearExtension w))).bind fun comm =>
        (PMF.uniformOfFintype (Fin (s + 1) → F)).map fun τ => (comm, (τ, ())) := by
  rw [Reduction.honestTranscript_eq_plainLaw]
  simp only [spartanZKCommitStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

omit [DecidableEq F] in
private lemma spartanZKCommitSim_eval
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    ProbComp.eval (spartanZKCommitSim (F := F) (s := s) PCS_w randW) =
      ((ProbComp.eval randW).map (PCS_w.commit 0)).bind fun comm =>
        (PMF.uniformOfFintype (Fin (s + 1) → F)).map fun τ => (comm, (τ, ())) := by
  simp only [spartanZKCommitSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Round specification for Stage 2 of `spartanZKCore`: inner linear-fold weights `r : Fin 3 → F`.
-/
abbrev spartanZKFoldSpec (F : Type) : Spec :=
  [.verifier (Fin 3 → F)]

/-- Stage 2 of `spartanZKCore`: verifier samples `r ← F^3` and passes `(x, rx, r)` together with
the witness pair `(w, vClaim)` (where `vClaim` is computed directly from `w`) to the inner
ZK-blinded sumcheck, dropping the outer `ZKSumcheckEnd` claim fields without checking
outer-to-inner claim consistency. -/
private noncomputable def spartanZKFoldStage (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKFoldSpec F)
      (ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1))
      ((Fin s → Bool) → F)
      (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F))
      (((Fin s → Bool) → F) × F) where
  prover st w :=
    let ⟨hdr, claim⟩ := st
    pure (fun r =>
      pure ((hdr.stmt.1, claim.challenges, r),
        (w, Sumcheck.partialSum (affineInnerPoly hdr.stmt.1 w claim.challenges r) Fin.elim0)))
  verifier :=
    { samplers := (ProbComp.uniform (Fin 3 → F), ())
      decide := fun st c =>
        let ⟨hdr, claim⟩ := st
        pure (some (hdr.stmt.1, claim.challenges, c.1)) }

private noncomputable def spartanZKFoldSim (F : Type) [Fintype F] [Nonempty F] :
    ProbComp (Transcript (spartanZKFoldSpec F)) := do
  let r ← ProbComp.uniform (Fin 3 → F)
  return (r, ())

private theorem spartanZKFoldStage_complete (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ)
    (relIn : ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1) →
      ((Fin s → Bool) → F) → Prop) :
    (spartanZKFoldStage F CommitO s k).Complete World.plain relIn spartanInnerRelIn 0 := by
  rintro ⟨hdr, claim⟩ w _
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [spartanZKFoldStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, rfl⟩

private theorem spartanZKFoldStage_perfectHVZK (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ)
    (relIn : ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1) →
      ((Fin s → Bool) → F) → Prop) :
    (spartanZKFoldStage F CommitO s k).PerfectHVZK relIn (fun _ => spartanZKFoldSim F) := by
  rintro ⟨hdr, claim⟩ w _
  rw [Reduction.honestTranscript_eq_plainLaw]
  simp only [spartanZKFoldStage, spartanZKFoldSim, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

/-- Complete round specification of `spartanZKCore` (`CommitW`, `τ`, degree-3 outer ZK sumcheck,
fold `r`, degree-2 inner ZK sumcheck). -/
abbrev spartanZKCoreSpec (F CommitW CommitO CommitI : Type) [Semiring F] (s : ℕ) : Spec :=
  (spartanZKCommitSpec F CommitW s ++ zkSumcheckSpec F CommitO (s + 1)) ++
    (spartanZKFoldSpec F ++ zkSumcheckSpec F CommitI (s + 1))

/-- **Composed ZK-blinded Spartan core interactive reduction**: sequentially composes the hiding
witness commitment stage (omitting `comm_w` from `(x, τ)`), the degree-3 outer ZK-blinded sumcheck
(`spartanOuterZKSumcheck`), inner linear-fold challenge sampling (dropping the outer
`ZKSumcheckEnd` claim fields without checking outer-to-inner claim consistency), and the degree-2
inner ZK-blinded sumcheck (`spartanInnerZKSumcheck`). -/
noncomputable def spartanZKCore
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKCoreSpec F CommitW CommitO CommitI s)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (ZKSumcheckEnd F CommitI
        (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) (s + 1))
      (((Fin s → Bool) → F) × F) :=
  ((spartanZKCommitStage PCS_w randW).append (spartanOuterZKSumcheck ComOut randO)).append
    ((spartanZKFoldStage F CommitO s k).append (spartanInnerZKSumcheck ComIn randI))

/-- Witness-free HVZK simulator for `spartanZKCore`. -/
noncomputable def spartanZKCoreSim
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (x : SparseAffineInstance F s k) :
    ProbComp (Transcript (spartanZKCoreSpec F CommitW CommitO CommitI s)) :=
  simAppendConst
    (simAppendConst
      (fun _ : SparseAffineInstance F s k => spartanZKCommitSim (F := F) (s := s) PCS_w randW)
      (zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()))
    (simAppendConst
      (fun _ : Unit => spartanZKFoldSim F)
      (zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) ())
    x

private lemma spartanZKCommitOuter_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO) :
    ((spartanZKCommitStage (k := k) PCS_w randW).append
        (spartanOuterZKSumcheck ComOut randO)).Complete World.plain SparseAffineInstance.Sat
      (zkSumcheckRelOut { ComOut with ValidPoly := fun _ => True } 3
        (fun p w => affineOuterPoly p.1 w p.2)) 0 := by
  have h1 := spartanOuterZKSumcheck_complete (k := k) { ComOut with ValidPoly := fun _ => True }
    randO (fun _ => trivial)
  rw [spartanOuterZKSumcheck_with_validPoly] at h1
  simpa only [add_zero] using (spartanZKCommitStage_complete (k := k) PCS_w randW).append h1

/-- **Perfect completeness (`0` error) of `spartanZKCore`** on satisfying sparse affine R1CS
witnesses whenever `2 ≠ 0` and all inner masking polynomials are valid for `ComIn`. -/
theorem spartanZKCore_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (h2 : (2 : F) ≠ 0)
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).Complete World.plain
      SparseAffineInstance.Sat
      (zkSumcheckRelOut ComIn 2
        (fun (x, rx, r) (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim)) 0 := by
  have h01 := spartanZKCommitOuter_complete (k := k) PCS_w randW ComOut randO
  have h2s := spartanZKFoldStage_complete F CommitO s k
    (zkSumcheckRelOut { ComOut with ValidPoly := fun _ => True } 3
      (fun p w => affineOuterPoly p.1 w p.2))
  have h3 := spartanInnerZKSumcheck_complete (k := k) ComIn randI h2 hMaskIn
  unfold spartanZKCore
  simpa only [add_zero] using h01.append (h2s.append h3)

omit [Fintype F] [DecidableEq F] in
private lemma validPoly_zero_of_mle
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w)) :
    PCS_w.ValidPoly 0 := by
  have h0mle : (0 : MvPolynomial (Fin s) F) = multilinearExtension (fun _ => (0 : F)) := by
    simp [multilinearExtension]
  rw [h0mle]
  exact hWValid (fun _ => 0)

/-- **Exact `0`-error `PerfectHVZK` of `spartanZKCore`**: over any finite field with `2 ≠ 0`, when
`PCS_w`, `ComOut`, and `ComIn` are `PerfectHiding`, the full honest transcript of `spartanZKCore`
matches `spartanZKCoreSim` identically. -/
theorem spartanZKCore_perfectHVZK
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.PerfectHiding randW)
    (hHideOut : ComOut.PerfectHiding randO)
    (hHideIn : ComIn.PerfectHiding randI)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).PerfectHVZK
      SparseAffineInstance.Sat
      (spartanZKCoreSim PCS_w randW ComOut randO ComIn randI) := by
  have hZK0 : (spartanZKCommitStage (k := k) PCS_w randW).PerfectHVZK SparseAffineInstance.Sat
      (fun _ => spartanZKCommitSim PCS_w randW) := fun x w _ => by
    rw [spartanZKCommitStage_honestTranscript, spartanZKCommitSim_eval,
      hHideW (multilinearExtension w) 0 (hWValid w) (validPoly_zero_of_mle PCS_w hWValid)]
  have hZKOut : (spartanOuterZKSumcheck (k := k) ComOut randO).PerfectHVZK
      (fun p w => p.1.Sat w) (fun _ => zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()) :=
    fun p w hsat =>
      (spartanOuterZKSumcheck_perfectHVZK (k := k) ComOut randO h2 hHideOut hMaskOut p w hsat).trans
        (congrArg ProbComp.eval (zkSumcheckSim_congr ComOut randO 3 _ _ rfl))
  have hZKIn : (spartanInnerZKSumcheck (k := k) ComIn randI).PerfectHVZK
      spartanInnerRelIn (fun _ => zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) :=
    fun p w hrel =>
      (spartanInnerZKSumcheck_perfectHVZK (k := k) ComIn randI h2 hHideIn hMaskIn p w hrel).trans
        (congrArg ProbComp.eval (zkSumcheckSim_congr ComIn randI 2 _ _ rfl))
  exact perfectHVZK_append_constSim
    (spartanZKCommitOuter_complete PCS_w randW ComOut randO)
    (perfectHVZK_append_constSim (spartanZKCommitStage_complete PCS_w randW) hZK0 hZKOut)
    (perfectHVZK_append_constSim (spartanZKFoldStage_complete F CommitO s k _)
      (spartanZKFoldStage_perfectHVZK F CommitO s k _) hZKIn)

/-- **Statistical `(δ_w + δ_out + δ_in)`-HVZK of `spartanZKCore`**: under statistical hiding on
`PCS_w`, `ComOut`, and `ComIn`, the honest transcript of `spartanZKCore` is within statistical
distance `δ_w + δ_out + δ_in` of `spartanZKCoreSim`. -/
theorem spartanZKCore_hvzk_of_statHiding
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    {δ_w δ_out δ_in : ℝ≥0∞} (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.StatHiding randW δ_w)
    (hHideOut : ComOut.StatHiding randO δ_out)
    (hHideIn : ComIn.StatHiding randI δ_in)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).HVZK
      SparseAffineInstance.Sat
      (spartanZKCoreSim PCS_w randW ComOut randO ComIn randI) (δ_w + δ_out + δ_in) := by
  have hZK0 : (spartanZKCommitStage (k := k) PCS_w randW).HVZK SparseAffineInstance.Sat
      (fun _ => spartanZKCommitSim PCS_w randW) δ_w := fun x w _ => by
    change CloseTo ((spartanZKCommitStage PCS_w randW).honestTranscript x w)
      (ProbComp.eval (spartanZKCommitSim PCS_w randW)) δ_w
    rw [spartanZKCommitStage_honestTranscript, spartanZKCommitSim_eval]
    exact (hHideW (multilinearExtension w) 0 (hWValid w)
      (validPoly_zero_of_mle PCS_w hWValid)).bind_left _
  have hZKOut : (spartanOuterZKSumcheck (k := k) ComOut randO).HVZK
      (fun p w => p.1.Sat w)
      (fun _ => zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()) δ_out := by
    intro p w hsat
    rw [← zkSumcheckSim_congr ComOut randO 3 (fun _ => (0 : F)) (fun _ : Unit => (0 : F))
      (x₁ := p) (x₂ := ()) rfl]
    exact spartanOuterZKSumcheck_hvzk_of_statHiding (k := k) ComOut randO h2 hHideOut hMaskOut p w
      hsat
  have hZKIn : (spartanInnerZKSumcheck (k := k) ComIn randI).HVZK
      spartanInnerRelIn
      (fun _ => zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) δ_in := by
    intro p w hrel
    rw [← zkSumcheckSim_congr ComIn randI 2 (fun _ => (0 : F)) (fun _ : Unit => (0 : F))
      (x₁ := p) (x₂ := ()) rfl]
    exact spartanInnerZKSumcheck_hvzk_of_statHiding (k := k) ComIn randI h2 hHideIn hMaskIn p w hrel
  have hAll := hvzk_append_constSim
    (spartanZKCommitOuter_complete PCS_w randW ComOut randO)
    (hvzk_append_constSim (spartanZKCommitStage_complete PCS_w randW) hZK0 hZKOut)
    (hvzk_append_constSim (spartanZKFoldStage_complete F CommitO s k _)
      (spartanZKFoldStage_perfectHVZK F CommitO s k _).hvzk hZKIn)
  rw [zero_add] at hAll
  exact hAll

end Cslib.Crypto.Protocols.Spartan
