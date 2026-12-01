/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck
public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Arbitrary-degree batched QuickSilver soundness over FAEST bit-matrix VOLE

Lifts `Cslib.Crypto.FAEST.convertExpandedRows` and `Cslib.Crypto.FAEST.verifierRows` into any
characteristic-`2` finite field `F` via bit projections over a leaf-challenge basis
`beta : Fin d → F` and block basis `betaW : Fin wBits → F`, proving honest completeness and
unconditional `VOLEITHSoundnessError` (`t / |F| + d_zk / |C_qs|`) for scalar-power batched
degree-`≤ d_zk` polynomial circuit checks (`qsScalarBatchCheckRel`).

## Scope and model boundaries

* **Single repetition over a flat `2^d`-leaf commitment (`VOLE.ROExtractor` model)**:
  `qsScalarBatchCheckRel_voleithSoundnessError` inherits `ROExtractor`'s single-repetition flat
  `2^d`-leaf tree model (`VOLEITHSoundnessError`) rather than `τ`-fold parallel repetitions. In
  addition, injectivity of `fun c => faestChallengeF beta (idxOfC c)` bounds `|C_qs| ≤ 2^d`, so
  the univariate Schwartz–Zippel term satisfies `d_zk / |C_qs| ≥ d_zk / 2^d` for a single
  repetition.
* **Single Fiat–Shamir round without zero-knowledge masking**: the prover's pre-challenge message
  `preMsg : Fin t → Fin d_zk → F` supplies the unbatched degree-`0..d_zk - 1` coefficient vectors
  for all `t` constraints up front, and the batching scalar `χ : F` and leaf challenge `c : C_qs`
  are drawn together in a single challenge `delta : C_qs × F`. This differs from two-round
  QuickSilver/FAEST batching, where the verifier first sends `χ`, receives one masked batched
  polynomial, and then opens `Δ` (which provides zero-knowledge masking and a smaller proof).
* **Parameterized arithmetization and concrete ROM scope**: soundness holds for an arbitrary
  caller-supplied multivariate constraint map `constraints : Stmt → Fin t → MvPolynomial (Fin n) F`
  satisfying `totalDegree ≤ d_zk` (`hdeg`) and detecting every witness mismatch (`hEncode`); it does
  not construct any circuit arithmetization, PPT/`TimeM` certificate, or QROM reduction.

## Main definitions

* `liftBitBlocks`, `faestMaskVec`, `faestAdjustedTags`, `faestChallengeF`: `FAEST.Conversion`
  bit-block embedding into `[CommSemiring F]` and `F`-linear tag adjustment.
* `honestQSPreMsg`, `qsScalarBatchCheckRel`: honest pre-challenge coefficient matrix and
  scalar-power batched QuickSilver verifier check.

## Main results

* `faestChallengeF_injective_of_linearIndependent`: injectivity of `faestChallengeF beta` from
  `ZMod 2`-linear independence of `beta : Fin d → F`.
* `qsScalarBatchCheckRel_complete`: honest completeness on every challenge `delta : C_qs × F` when
  all `t` constraints vanish on the lifted witness vector.
* `qsScalarBatchCheckRel_voleithSoundnessError`: unconditional `VOLEITHSoundnessError` bound
  `t / |F| + d_zk / |C_qs|` from `HigherDegreeCheck.toOuterMeasure_qsHomogScalarBatch_le`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20; the inherited `VOLEITHSoundnessError` model) and Appendix B.1 (p. 46; degree-`d`
  batched QuickSilver constraint checks).
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], Section 5.4,
  Figure 5.6 and Proposition 5.2 (`convertExpandedRows_correlation`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Probability Cslib.Crypto.FAEST
open scoped BigOperators ENNReal NNReal

/-- Lift a binary bit-string `bs : BitString rowLen` via `wBits`-bit blocks and field basis
`betaW : Fin wBits → F` into `Fin n → F`. -/
@[expose] def liftBitBlocks {F : Type} [CommSemiring F] {rowLen n wBits : ℕ}
    (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (bs : BitString rowLen) : Fin n → F :=
  fun i => ∑ b : Fin wBits, BitString.bitVal F (bs (wirePos i b)) * betaW b

/-- Reconstruct a prover's mask vector `v : Fin n → F` from expanded FAEST rows via bit-basis
`beta : Fin d → F` and block-basis `betaW : Fin wBits → F`. -/
@[expose] def faestMaskVec {F : Type} [CommSemiring F] {d rowLen n wBits : ℕ}
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (rows : Fin (2 ^ d) → BitString rowLen) : Fin n → F :=
  fun i => ∑ b : Fin wBits,
    (∑ j : Fin d,
      BitString.bitVal F ((convertExpandedRows d rows).columns j (wirePos i b)) * beta j) *
      betaW b

/-- Receiver-adjusted field tags computed strictly from verifier columns `cols`, correction
bits `dCorr`, basis `beta`, and challenge field element `deltaF`. -/
@[expose] def faestAdjustedTags {F : Type} [CommSemiring F] {d rowLen n wBits : ℕ}
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (cols : Fin d → BitString rowLen) (dCorr : BitString rowLen) (deltaF : F) : Fin n → F :=
  fun i => ∑ b : Fin wBits,
    ((∑ j : Fin d, BitString.bitVal F (cols j (wirePos i b)) * beta j) +
      BitString.bitVal F (dCorr (wirePos i b)) * deltaF) * betaW b

/-- Challenge field element encoded from `idx : Fin (2 ^ d)` and basis `beta : Fin d → F`. -/
@[expose] def faestChallengeF {F : Type} [CommSemiring F] {d : ℕ}
    (beta : Fin d → F) (idx : Fin (2 ^ d)) : F :=
  ∑ j : Fin d, BitString.bitVal F ((BitString.equivFin d).symm idx j) * beta j

/-- When `beta : Fin d → F` is `ZMod 2`-linearly independent in a `ZMod 2`-module semiring `F`,
the challenge map `faestChallengeF beta : Fin (2 ^ d) → F` is injective. -/
theorem faestChallengeF_injective_of_linearIndependent {F : Type}
    [CommSemiring F] [Module (ZMod 2) F] {d : ℕ} {beta : Fin d → F}
    (hlin : LinearIndependent (ZMod 2) beta) :
    Function.Injective (faestChallengeF beta) := by
  intro idx₁ idx₂ heq
  let c₁ : Fin d → ZMod 2 :=
    fun j => BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm idx₁ j)
  let c₂ : Fin d → ZMod 2 :=
    fun j => BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm idx₂ j)
  have hsum : ∑ j : Fin d, c₁ j • beta j = ∑ j : Fin d, c₂ j • beta j := by
    have hcoeff (x : Fin (2 ^ d)) :
        faestChallengeF beta x =
          ∑ j : Fin d,
            BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm x j) • beta j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases (BitString.equivFin d).symm x j <;> simp
    simpa only [hcoeff] using heq
  have hcomb :
      Finsupp.linearCombination (ZMod 2) beta (Finsupp.equivFunOnFinite.symm c₁) =
        Finsupp.linearCombination (ZMod 2) beta (Finsupp.equivFunOnFinite.symm c₂) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hsum
  have hfg : Finsupp.equivFunOnFinite.symm c₁ = Finsupp.equivFunOnFinite.symm c₂ := hlin hcomb
  have hc : c₁ = c₂ := Finsupp.equivFunOnFinite.symm.injective hfg
  apply (BitString.equivFin d).symm.injective
  funext j
  exact BitString.bitVal_zmod_two_injective (congrFun hc j)

private theorem faestAdjustedTags_eq_wire_mul_add_mask {F : Type} [CommRing F] [CharP F 2]
    {d rowLen n wBits : ℕ} (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen) (idx : Fin (2 ^ d)) :
    faestAdjustedTags beta betaW wirePos
        (convertExpandedRows d (verifierRows rows idx)).columns dCorr
        (faestChallengeF beta idx) =
      fun i => liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u) i *
          faestChallengeF beta idx +
        faestMaskVec beta betaW wirePos rows i := by
  funext i
  simp only [faestAdjustedTags, liftBitBlocks, faestMaskVec, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hbit_u :
      BitString.bitVal F ((dCorr + (convertExpandedRows d rows).u) (wirePos i b)) =
        BitString.bitVal F (dCorr (wirePos i b)) +
          BitString.bitVal F ((convertExpandedRows d rows).u (wirePos i b)) := by
    rw [Pi.add_apply, Bool.add_eq_xor]
    exact BitString.bitVal_xor_of_char_two _ _
  have hmul (a b : Bool) : BitString.bitVal F (a * b) =
      BitString.bitVal F a * BitString.bitVal F b := by
    cases a <;> cases b <;> simp [Bool.mul_eq_and]
  have hcol_sum :
      (∑ j : Fin d, BitString.bitVal F
          ((convertExpandedRows d (verifierRows rows idx)).columns j (wirePos i b)) * beta j) =
        BitString.bitVal F ((convertExpandedRows d rows).u (wirePos i b)) *
            faestChallengeF beta idx +
          ∑ j : Fin d,
            BitString.bitVal F ((convertExpandedRows d rows).columns j (wirePos i b)) *
              beta j := by
    simp only [faestChallengeF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcorr := congrFun (convertExpandedRows_correlation rows idx j) (wirePos i b)
    change BitString.bitVal F
        ((convertExpandedRows d (verifierRows rows idx)).columns j (wirePos i b)) *
        beta j = _
    rw [hcorr, Pi.add_apply, Bool.add_eq_xor, BitString.bitVal_xor_of_char_two, hmul]
    ring
  rw [hcol_sum, hbit_u]
  simp only [add_mul, Finset.sum_mul]
  ring

/-- Honest QuickSilver lower-degree coefficient matrix `PreMsg : Fin t → Fin d_zk → F` computed
from expanded prover rows and correction vector `dCorr`. -/
@[expose] noncomputable def honestQSPreMsg {F Stmt : Type} [CommRing F]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen) :
    Fin t → Fin d_zk → F :=
  fun j k =>
    (qsHomogPoly d_zk (constraints stmt j)
      (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
      (faestMaskVec beta betaW wirePos rows)).coeff k

/-- Single-round scalar-power batched QuickSilver VOLEitH verifier predicate over `[CharP F 2]`
and challenge space `C_qs × F`.

This models a simplified single-round batch check in which the unbatched per-constraint
coefficient matrix `preMsg : Fin t → Fin d_zk → F` is committed prior to sampling the combined
challenge `delta = (c, χ) : C_qs × F` (with `Δ = faestChallengeF beta (idxOfC c)` and no
zero-knowledge mask), rather than a two-round batching flow in which `χ` is drawn before the
batched polynomial response and before revealing `Δ`. -/
@[expose] noncomputable def qsScalarBatchCheckRel {F C_qs Stmt : Type} [Field F] [DecidableEq F]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (stmt : Stmt) (cols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : Fin t → Fin d_zk → F) (delta : C_qs × F) : Bool :=
  let deltaF := faestChallengeF beta (idxOfC delta.1)
  let q' := faestAdjustedTags beta betaW wirePos cols dCorr deltaF
  let lhs : F := ∑ j : Fin t,
    quickSilverWeight delta.2 j * qsHomogVerifierValue d_zk (constraints stmt j) deltaF q'
  let aBatch : Fin d_zk → F := fun k => ∑ j : Fin t, quickSilverWeight delta.2 j * preMsg j k
  decide (lhs = qsPolySum d_zk aBatch deltaF)

private theorem qsWeightedCheck_eq_qsHomogPoly_eval {F : Type} [Field F] [CharP F 2]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Fin t → MvPolynomial (Fin n) F)
    (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (idx : Fin (2 ^ d)) (weights : Fin t → F) :
    (∑ j : Fin t, weights j * qsHomogVerifierValue d_zk (constraints j)
        (faestChallengeF beta idx)
        (faestAdjustedTags beta betaW wirePos
          (convertExpandedRows d (verifierRows rows idx)).columns dCorr
          (faestChallengeF beta idx))) =
      (∑ j : Fin t, Polynomial.C (weights j) * qsHomogPoly d_zk (constraints j)
        (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
        (faestMaskVec beta betaW wirePos rows)).eval (faestChallengeF beta idx) := by
  rw [faestAdjustedTags_eq_wire_mul_add_mask]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_qsHomogPoly]

private theorem qsPolySum_linearComb {F : Type} [CommRing F] {t d_zk : ℕ}
    (weights : Fin t → F) (preMsg : Fin t → Fin d_zk → F) (deltaF : F) :
    qsPolySum d_zk (fun k => ∑ j : Fin t, weights j * preMsg j k) deltaF =
      ∑ j : Fin t, weights j * qsPolySum d_zk (preMsg j) deltaF := by
  simp only [qsPolySum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Honest QuickSilver completeness for `qsScalarBatchCheckRel`: when every constraint in
`constraints stmt` vanishes on the lifted witness vector, `honestQSPreMsg` passes on every
challenge `delta : C_qs × F`. -/
theorem qsScalarBatchCheckRel_complete {F C_qs Stmt : Type} [Field F] [DecidableEq F] [CharP F 2]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (hdeg : ∀ stmt j, (constraints stmt j).totalDegree ≤ d_zk)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (hvanish : ∀ j : Fin t,
      MvPolynomial.eval (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
        (constraints stmt j) = 0)
    (delta : C_qs × F) :
    qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
        (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr
        (honestQSPreMsg d_zk beta betaW wirePos constraints stmt rows dCorr) delta = true := by
  dsimp only [qsScalarBatchCheckRel]
  refine decide_eq_true ?_
  let w := liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u)
  let v := faestMaskVec beta betaW wirePos rows
  let deltaF := faestChallengeF beta (idxOfC delta.1)
  let c : VOLECorrelation F n := { u := 0, v := v, delta := deltaF, w := v }
  have hc : c.Valid := fun i => by simp [c]
  have hadj :
      faestAdjustedTags beta betaW wirePos
          (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr deltaF =
        voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta := by
    rw [faestAdjustedTags_eq_wire_mul_add_mask]
    funext i
    simp [c, voleAdjustReceiver, voleCommitWitness, w, v, deltaF, add_comm]
  rw [hadj, qsPolySum_linearComb]
  refine Finset.sum_congr rfl fun j _ => congrArg (quickSilverWeight delta.2 j * ·) ?_
  exact show
      qsHomogVerifierValue d_zk (constraints stmt j) deltaF
          (voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta) =
        qsPolySum d_zk
          (fun k => (qsHomogPoly d_zk (constraints stmt j) w v).coeff k)
          deltaF by
    simpa [c] using qsHomogVerifierValue_complete (hdeg stmt j) w c hc (hvanish j)

/-- Proves `VOLEITHSoundnessError` for `qsScalarBatchCheckRel` from
`HigherDegreeCheck.toOuterMeasure_qsHomogScalarBatch_le` over any finite `[CharP F 2]` field `F`,
injective leaf-challenge embedding `faestChallengeF beta ∘ idxOfC` (which requires `|C_qs| ≤ 2^d`),
and arbitrary caller-supplied degree-`≤ d_zk` constraint system encoding `Rel` (`hEncode`). -/
theorem qsScalarBatchCheckRel_voleithSoundnessError {F C_qs Stmt Wit : Type}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Fintype C_qs] [Nonempty C_qs]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (idxOfC : C_qs → Fin (2 ^ d))
    (beta : Fin d → F)
    (hinj : Function.Injective (fun c : C_qs => faestChallengeF beta (idxOfC c)))
    (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (hdeg : ∀ stmt j, (constraints stmt j).totalDegree ≤ d_zk)
    (hEncode : ∀ stmt raw, Rel stmt (decWit raw) = false →
      ∃ j : Fin t, MvPolynomial.eval (liftBitBlocks betaW wirePos raw) (constraints stmt j) ≠ 0) :
    VOLEITHSoundnessError decWit (fun delta : C_qs × F => idxOfC delta.1) Rel
      (qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints)
      ((t : ℝ≥0) / (Fintype.card F : ℝ≥0) + (d_zk : ℝ≥0) / (Fintype.card C_qs : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hRelFalse
  let ι : C_qs ↪ F := ⟨fun c => faestChallengeF beta (idxOfC c), hinj⟩
  let w := liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u)
  let v := faestMaskVec beta betaW wirePos rows
  have hfalse : ∃ j : Fin t, MvPolynomial.eval w (constraints stmt j) ≠ 0 :=
    hEncode stmt _ hRelFalse
  have hqs := toOuterMeasure_qsHomogScalarBatch_le ι (constraints stmt) (hdeg stmt) w v hfalse
    fun chi => PMF.pure fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k
  have hpred (c : C_qs) (chi : F) :
      qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
          (convertExpandedRows d (verifierRows rows (idxOfC c))).columns dCorr preMsg (c, chi) =
        decide ((∑ j : Fin t, Polynomial.C (quickSilverWeight chi j) *
            qsHomogPoly d_zk (constraints stmt j) w v).eval (ι c) =
          qsPolySum d_zk (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k) (ι c)) := by
    simp only [qsScalarBatchCheckRel, ι, Function.Embedding.coeFn_mk]
    rw [qsWeightedCheck_eq_qsHomogPoly_eval]
  have hmeas_eq :
      (PMF.uniformOfFintype (C_qs × F)).toOuterMeasure
          {delta : C_qs × F | qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
            (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr preMsg
            delta = true} =
        (do
          let chi ← PMF.uniformOfFintype F
          let reply ← PMF.pure (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k)
          let c ← PMF.uniformOfFintype C_qs
          let P_batch := ∑ j : Fin t,
            Polynomial.C (quickSilverWeight chi j) * qsHomogPoly d_zk (constraints stmt j) w v
          return decide (P_batch.eval (ι c) = qsPolySum d_zk reply (ι c))).toOuterMeasure
          {true} := by
    let pred : F → C_qs → Bool := fun chi c =>
      decide ((∑ j : Fin t, Polynomial.C (quickSilverWeight chi j) *
          qsHomogPoly d_zk (constraints stmt j) w v).eval (ι c) =
        qsPolySum d_zk (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k) (ι c))
    have hrhs :
        (do
          let chi ← PMF.uniformOfFintype F
          let reply ← PMF.pure (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k)
          let c ← PMF.uniformOfFintype C_qs
          let P_batch := ∑ j : Fin t,
            Polynomial.C (quickSilverWeight chi j) * qsHomogPoly d_zk (constraints stmt j) w v
          return decide (P_batch.eval (ι c) = qsPolySum d_zk reply (ι c))) =
          (PMF.uniformOfFintype (F × C_qs)).map (fun p => pred p.1 p.2) := by
      simpa only [pred, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def] using PMF.uniformOfFintype_bind_map pred
    rw [hrhs, ← PMF.uniformOfFintype_map_equiv (Equiv.prodComm C_qs F), PMF.map_comp,
      PMF.toOuterMeasure_map_apply]
    congr 1
    ext ⟨c, chi⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Function.comp_def,
      Equiv.prodComm_apply, Prod.swap_prod_mk, pred]
    rw [hpred c chi]
  have hcast :
      ((t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (d_zk : ℝ≥0∞) / (Fintype.card C_qs : ℝ≥0∞)) =
        (((t : ℝ≥0) / (Fintype.card F : ℝ≥0) +
          (d_zk : ℝ≥0) / (Fintype.card C_qs : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact hcast ▸ (hmeas_eq.trans_le hqs)

end Cslib.Crypto.Protocols.VOLE
