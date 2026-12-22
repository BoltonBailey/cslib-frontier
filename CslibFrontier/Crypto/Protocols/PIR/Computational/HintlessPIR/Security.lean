/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# HintlessPIR Query Privacy (Two-Hybrid Reduction to `DecisionLWE` and Rank-1 `DecisionModuleLWE`)

Formalizes concrete and asymptotic uniform strict-PPT fixed-index query privacy for HintlessPIR
with **zero circular-security assumption**:

1. **Typed query laws, protocol bridge & concrete two-hybrid bound** (`moduleLWEPairToRLWECtVec`,
   `hintlessQueryLaw`, `hintlessQueryLaw_eq_hintlessQuery`, `hintlessHybridQueryLaw`,
   `hintlessUniformQueryLaw`, `hintlessPIR_query_advantage_le`): ties `hintlessQueryLaw` directly to
   the server view of `Basic.hintlessQuery` and bounds the distinguishing advantage against the
   index-independent uniform law by `ModuleLWE.advantage` (hiding the LWE secret `s` inside `ctS`)
   plus `LWE.advantage` (hiding the queried column `j` inside `qMat`).
2. **Asymptotic uniform strict-PPT query privacy** (`encodeRLWECtVec`, `encodeRLWECtVec_injective`,
   `encodeHintlessQueryWord`, `hintlessQueryEnsemble`, `hintlessHybridQueryEnsemble`,
   `hintlessUniformQueryEnsemble`, `hintlessQuery_indistinguishable_hybrid`,
   `hintlessHybrid_indistinguishable_uniform`, `hintlessPIR_query_indistinguishable_uniform`,
   `hintlessPIR_query_private`, `hintlessPIR_query_private_of_decisionModuleLWE`): proves
   computational indistinguishability for arbitrary nonzero odd/binary RLWE modulus families `Q κ`
   (using `ProbComp.sampleModNat` with statistical error `2 * n * d / 2 ^ κ`) under `DecisionLWE`
   and rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

Proves fixed-index query privacy for poly-time computable column index families `j κ : Fin (c κ)`
under standard `DecisionLWE` and rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE` (without
circular-security assumptions). These theorems cover only the direct-RLWE query `hintlessQuery`
(SimplePIR matrix plus `n` RLWE ciphertexts, no key-switching keys); fixed-index, single-query
uniform strict-PPT privacy of the InspiRING-packed variant of `HintlessPIR.Pack` (whose client also
sends an InspiRING `KeyBundle`) is proved in `HintlessPIR.PackSecurity`
(`hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure`,
`hintlessPackedPIR_query_private_of_automorphCircularSecure`) under `DecisionLWE`, rank-1
`DecisionModuleLWEWith`, and the novel assumption `InspiRING.AutomorphCircularSecure`. The
asymptotic ensembles use canonical prefix-free `encProd` / `encList` encodings matching
`ModuleLWE.encodeSample` and `LWE.realEnsemble`. For the direct-RLWE variant, adaptive multi-query
privacy in the `OfflineOnlineCPIR` model is proved by
`isMultiQueryCompPrivate_hintlessPIROfflineOnline` in `OfflineOnline.HintlessPIR.Privacy`. For the
packed variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model and a fair-coin
strict-PPT client sampler—together with sampled-noise failure probabilities and runtime
certificates—remain open under #12909; no primary-source internal theorem/section locators or
`register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.moduleLWEPairToRLWECtVec`: lifts a rank-1
  `n × 1` Module-LWE sample into `n` RLWE ciphertexts encrypting `(Q / 2^w) · s_k`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessQueryLaw`,
  `hintlessHybridQueryLaw`, `hintlessUniformQueryLaw`: real, hybrid, and ideal uniform server
  query distributions.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.encodeRLWECtVec`,
  `encodeHintlessQueryWord`, `sampleApproxRLWECtVecWith`, `hintlessQueryEnsemble`,
  `hintlessHybridQueryEnsemble`, `hintlessUniformQueryEnsemble`: canonical encodings, approximate
  RLWE vector sampler, and asymptotic query ensembles.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessQueryLaw_eq_hintlessQuery`,
  `hintlessPIR_query_advantage_le`: protocol bridge to `Basic.hintlessQuery` and concrete
  two-hybrid distinguishing advantage bound.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.closeTo_exact_approxRLWECtVecWith`,
  `isPPTOn_sampleApproxRLWECtVecWith`: statistical-closeness and uniform strict-PPT certificates
  for approximate RLWE vector sampling.
* `simplePIRQueryWithSide_indistinguishable_uniform` (same namespace): `DecisionLWE` hop for the
  shifted SimplePIR query paired with independent side information that a uniform strict-PPT
  sampler approximates statistically; `hintlessHybrid_indistinguishable_uniform` is its instance
  with the uniform RLWE ciphertext vector as side information.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessQuery_indistinguishable_hybrid`,
  `hintlessHybrid_indistinguishable_uniform`, `hintlessPIR_query_indistinguishable_uniform`,
  `hintlessPIR_query_private`, `hintlessPIR_query_private_of_decisionModuleLWE`: asymptotic
  uniform strict-PPT query privacy under `DecisionLWE` and rank-1 `DecisionModuleLWEWith` /
  `DecisionModuleLWE`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  J. ACM 2009.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix ENNReal NNReal

/-! ### 1. Typed Query Distributions and Concrete Two-Hybrid Bound -/

/-- Generalized rank-1 `n × 1` Module-LWE pair `(A_rlwe, b_rlwe)` lift into `n` RLWE ciphertexts
encrypting `(Q / 2^w) · s_int k` in the constant coefficient of slot `k`. -/
@[expose] def moduleLWEPairToRLWECtVecOf {n d Q : ℕ} (w : ℕ) (s_int : Fin n → ℤ)
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    Fin n → Ciphertext d Q :=
  fun k =>
    { mask := Negacyclic.ofCoeffs (p.1 k 0)
      body := Negacyclic.ofCoeffs fun t : Fin d =>
        p.2 k t + if t.val = 0 then ((Q / 2 ^ w : ℕ) : ZMod Q) * (s_int k : ZMod Q) else 0 }

/-- Lift a rank-1 `n × 1` Module-LWE pair `(A_rlwe, b_rlwe)` into `n` RLWE ciphertexts encrypting
the scaled LWE secret `(Q / 2^w) · (s k).val` in the constant coefficient of slot `k`. -/
@[expose] def moduleLWEPairToRLWECtVec {n d w Q : ℕ} (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    Fin n → Ciphertext d Q :=
  moduleLWEPairToRLWECtVecOf w (fun k => ((s k).val : ℤ)) p

/-- View a pair of `n × d` coefficient arrays over `ZMod Q` as `n` RLWE ciphertexts. -/
@[expose] def rlweCtVecOfCoeffs {n d Q : ℕ}
    (p : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) : Fin n → Ciphertext d Q :=
  fun k => ⟨Negacyclic.ofCoeffs (p.1 k), Negacyclic.ofCoeffs (p.2 k)⟩

/-- Uniform distribution over `n` RLWE ciphertexts over `Negacyclic (ZMod Q) d`. -/
@[expose] noncomputable def uniformRLWECtVecLaw (n d Q : ℕ) [NeZero Q] :
    PMF (Fin n → Ciphertext d Q) :=
  (PMF.uniformOfFintype ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map
    rlweCtVecOfCoeffs

/-- Uniformity of `moduleLWEPairToRLWECtVecOf w s_int` under uniform `(A_rlwe, b_rlwe)`. -/
theorem moduleLWEPairToRLWECtVecOf_uniform_eq {n d Q : ℕ} [NeZero Q]
    (w : ℕ) (s_int : Fin n → ℤ) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map
        (moduleLWEPairToRLWECtVecOf w s_int) =
      uniformRLWECtVecLaw n d Q := by
  let col0 : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) ≃ (Fin n → Fin d → ZMod Q) :=
    { toFun := fun A k => A k 0
      invFun := fun a => _root_.Matrix.of fun k _ => a k
      left_inv := fun A => by
        ext k j t
        rw [Fin.eq_zero j]
        rfl
      right_inv := fun _ => rfl }
  let e := Equiv.prodCongr col0 (Equiv.addRight fun (k : Fin n) (t : Fin d) =>
    if t.val = 0 then ((Q / 2 ^ w : ℕ) : ZMod Q) * (s_int k : ZMod Q) else 0)
  rw [uniformRLWECtVecLaw]
  relabel_uniform e

/-- Algebraic identity equating the RLWE component `q.ctS` of `hintlessQuery` (for any integer
lift `s_int`) with `moduleLWEPairToRLWECtVecOf P.w s_int` on `ModuleLWE.sample`. -/
theorem hintlessQuery_ctS_eq_moduleLWEPairOf (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_r : Fin 1 → Fin P.d → ZMod P.Q)
    (A_r : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
    (e_r : Fin P.n → Fin P.d → ℤ) :
    (hintlessQuery P A s s_int e j
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))).ctS =
      moduleLWEPairToRLWECtVecOf P.w s_int
        (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod P.Q)) := by
  funext k
  refine Ciphertext.ext rfl (Negacyclic.ext (funext fun t => ?_))
  have hmul : (Negacyclic.ofCoeffs (A_r k 0) * Negacyclic.ofCoeffs (s_r 0)).coeffs t =
      moduleSISMap A_r s_r k t := by
    have h := congrFun (congrArg Negacyclic.coeffs
      (congrFun (ofCoeffs_comp_moduleSISMap A_r s_r) k)) t
    simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, _root_.Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, _root_.Matrix.map_apply] at h
    exact h.symm
  simp only [hintlessQuery, moduleLWEPairToRLWECtVecOf, ModuleLWE.sample, Negacyclic.coeffs_add,
    Pi.add_apply, Negacyclic.coeffs_ofCoeffs, hmul, Algebra.algebraMap_eq_smul_one,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one, castPoly,
    coeffs_mapPoly, Int.coe_castRingHom, HintlessPIRParams.rlweScale, mul_ite, mul_one, mul_zero]
  exact add_right_comm _ _ _

/-- Real typed HintlessPIR server query distribution for target column `j : Fin c`: pairs the
SimplePIR augmented LWE matrix `[A *ᵥ s + e + Δ · e_j | A]` with `n` RLWE encryptions of
`(Q / 2^w) · (s k).val` under an independent RLWE secret drawn from `rlweSecretLaw`. -/
@[expose] noncomputable def hintlessQueryLaw {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin d → ZMod Q))
    (rlweErrorLaw : PMF (Fin n → Fin d → ZMod Q)) (j : Fin c) :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → Ciphertext d Q)) := do
  let keys ← ProbComp.eval (LWE.keyGen n c w η)
  let rlwePair ← ModuleLWE.sampleLaw rlweSecretLaw rlweErrorLaw
  return (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 rlwePair)

/-- **Protocol bridge**: sampling LWE key inputs `(A, s, e)` via `LWE.sampleKeyInputs` and rank-1
Module-LWE inputs `(s_r, A_r, e_r)`, running `Basic.hintlessQuery` with canonical unsigned secret
lift `s_int k = (s k).val`, and returning the server view `(LWE.augmentedMatrix A q.qVec, q.ctS)`
induces exactly `hintlessQueryLaw`. -/
theorem hintlessQueryLaw_eq_hintlessQuery (P : HintlessPIRParams) [NeZero P.Q] (η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin P.d → ZMod P.Q))
    (rlweErrorLaw : PMF (Fin P.n → Fin P.d → ZMod P.Q)) (j : Fin P.c) :
    (do
      let inputs ← ProbComp.eval (LWE.sampleKeyInputs P.n P.c P.w η)
      let s_r ← rlweSecretLaw
      let A_r ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
      let e_r ← rlweErrorLaw
      let q := hintlessQuery P inputs.publicPart inputs.secret
        (fun k => ((inputs.secret k).val : ℤ)) inputs.error j
        (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
        (fun k => Negacyclic.ofCoeffs fun t => (e_r k t).valMinAbs)
      return (LWE.augmentedMatrix inputs.publicPart q.qVec, q.ctS)) =
      hintlessQueryLaw P.w P.B η rlweSecretLaw rlweErrorLaw j := by
  have hct (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod (2 ^ P.w)))
      (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ)
      (s_r : Fin 1 → Fin P.d → ZMod P.Q)
      (A_r : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
      (e_r : Fin P.n → Fin P.d → ZMod P.Q) :
      (fun k : Fin P.n =>
        { mask := Negacyclic.ofCoeffs (A_r k 0)
          body := Negacyclic.ofCoeffs (A_r k 0) * Negacyclic.ofCoeffs (s_r 0) +
            algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
              ((P.rlweScale : ZMod P.Q) * (((s k).val : ℤ) : ZMod P.Q)) +
            castPoly (Negacyclic.ofCoeffs fun t => (e_r k t).valMinAbs) : Ciphertext P.d P.Q }) =
        moduleLWEPairToRLWECtVec s (A_r, ModuleLWE.sample A_r s_r e_r) := by
    simpa only [hintlessQuery, ZMod.coe_valMinAbs, moduleLWEPairToRLWECtVec] using
      (hintlessQuery_ctS_eq_moduleLWEPairOf P A s (fun k => ((s k).val : ℤ)) e j s_r A_r
        (fun k t => (e_r k t).valMinAbs))
  unfold hintlessQueryLaw ModuleLWE.sampleLaw LWE.keyGen
  simp only [pmf_norm, hintlessQuery, simplePIROnlineQuery, LWE.publicMatrixInt,
    LWE.publicMatrix_eq_augmentedMatrix, shiftCol0Matrix_augmentedMatrix]
  refine congrArg (PMF.bind _) (funext fun inputs => ?_)
  simp only [hct inputs.publicPart inputs.secret inputs.error]

/-- Hybrid typed query distribution: real SimplePIR query `[A *ᵥ s + e + Δ · e_j | A]` paired
with an independent uniform vector of `n` RLWE ciphertexts. -/
@[expose] noncomputable def hintlessHybridQueryLaw {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (j : Fin c) :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → Ciphertext d Q)) := do
  let qMat ← (LWE.publicMatrixLaw n c (LWE.noiseLaw w η)).map (shiftCol0Matrix B j.val)
  let ctS ← uniformRLWECtVecLaw n d Q
  return (qMat, ctS)

/-- Ideal uniform typed query distribution (completely independent of `j`): uniform LWE matrix
paired with uniform RLWE ciphertexts. -/
@[expose] noncomputable def hintlessUniformQueryLaw (c n w d Q : ℕ) [NeZero Q] :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → Ciphertext d Q)) := do
  let qMat ← PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)))
  let ctS ← uniformRLWECtVecLaw n d Q
  return (qMat, ctS)

/-- **Concrete two-hybrid query-privacy advantage bound**: for any distinguisher `D`, the
distinguishing advantage between `hintlessQueryLaw` for column `j` and the index-independent
`hintlessUniformQueryLaw` is bounded by the sum of a rank-1 `ModuleLWE.advantage` (hiding `s` in
`ctS`) and an `LWE.advantage` (hiding `j` in `qMat`). -/
theorem hintlessPIR_query_advantage_le {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin d → ZMod Q))
    (rlweErrorLaw : PMF (Fin n → Fin d → ZMod Q)) (j : Fin c)
    (D : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → Ciphertext d Q) →
      ProbComp Bool) :
    Game.advantage
        ((hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j).bind fun v => ProbComp.eval (D v))
        ((hintlessUniformQueryLaw c n w d Q).bind fun v => ProbComp.eval (D v)) ≤
      ModuleLWE.advantage rlweSecretLaw rlweErrorLaw (fun A_r b_r => do
        let keys ← LWE.keyGen n c w η
        D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) +
      LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (fun A_l b_l => do
          let p ← ProbComp.uniform ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))
          D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), rlweCtVecOfCoeffs p)) := by
  have hReal :
      (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.realGame rlweSecretLaw rlweErrorLaw (fun A_r b_r => do
          let keys ← LWE.keyGen n c w η
          D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) := by
    unfold hintlessQueryLaw ModuleLWE.realGame ModuleLWE.sampleLaw
    simp only [ModuleLWE.eval_realExperiment, pmf_norm]
    pmf_swap
  have hHyb1 :
      (hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.randomGame (fun A_r b_r => do
          let keys ← LWE.keyGen n c w η
          D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) := by
    rw [ModuleLWE.randomGame_eq]
    simp only [hintlessHybridQueryLaw, pmf_norm, ← LWE.eval_keyGen_publicMatrix n c w η,
      PMF.bind_map, Function.comp_def]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    rw [← moduleLWEPairToRLWECtVecOf_uniform_eq w (fun k => ((keys.2 k).val : ℤ)), PMF.bind_map]
    rfl
  have hHyb2 :
      (hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind (fun v => ProbComp.eval (D v)) =
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (fun A_l b_l => do
            let p ← ProbComp.uniform ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))
            D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), rlweCtVecOfCoeffs p)) := by
    unfold hintlessHybridQueryLaw uniformRLWECtVecLaw LWE.realGame LWE.publicMatrixLaw
    simp only [LWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform,
      LWE.publicMatrix_eq_augmentedMatrix]
    pmf_swap
  have hUnif :
      (hintlessUniformQueryLaw c n w d Q).bind (fun v => ProbComp.eval (D v)) =
        LWE.randomGame (fun A_l b_l => do
          let p ← ProbComp.uniform ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))
          D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), rlweCtVecOfCoeffs p)) := by
    unfold hintlessUniformQueryLaw uniformRLWECtVecLaw LWE.randomGame
    rw [← map_shiftCol0Matrix_uniform c n w B j.val, ← LWE.uniformOfFintype_augmentedMatrix]
    simp only [LWE.eval_randomExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [hReal, hUnif]
  game_trans [(hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind fun v => ProbComp.eval (D v)]
    using [by rw [hHyb1], by rw [hHyb2]]
  exact le_rfl

/-! ### 2. Asymptotic Uniform Strict-PPT Query Privacy -/

/-- Canonical prefix-free encoding of `n` RLWE ciphertexts over `Negacyclic (ZMod Q) d`. -/
@[expose] def encodeRLWECtVec {n d Q : ℕ} (ct : Fin n → Ciphertext d Q) : List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))
    (List.ofFn fun k : Fin n => List.ofFn fun t : Fin d => ((ct k).mask.coeffs t).val,
     List.ofFn fun k : Fin n => List.ofFn fun t : Fin d => ((ct k).body.coeffs t).val)

theorem encodeRLWECtVec_injective {n d Q : ℕ} [NeZero Q] :
    Function.Injective (encodeRLWECtVec (n := n) (d := d) (Q := Q)) := by
  intro ct₁ ct₂ h
  simp only [encodeRLWECtVec, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  funext k
  cases hct1 : ct₁ k
  cases hct2 : ct₂ k
  congr <;> ext t
  · have h1' := ZMod.val_injective Q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h1) k)) t)
    simpa [hct1, hct2] using h1'
  · have h2' := ZMod.val_injective Q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h2) k)) t)
    simpa [hct1, hct2] using h2'

/-- Canonical encoding of a HintlessPIR server query `(qMat, ctS)`. -/
@[expose] def encodeHintlessQueryWord {c n w d Q : ℕ}
    (v : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → Ciphertext d Q)) :
    List Bool :=
  encProd encBits encBits (Cslib.Matrix.toBinary v.1, encodeRLWECtVec v.2)

/-- Encoded real HintlessPIR server query ensemble for column family `j κ : Fin (c κ)`. -/
@[expose] noncomputable def hintlessQueryEnsemble (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ) : PMF (List Bool) :=
  (hintlessQueryLaw (w κ) (B κ) (η κ)
    (rlweSecret κ) (rlweError κ) (j κ)).map encodeHintlessQueryWord

/-- Encoded hybrid HintlessPIR server query ensemble: real SimplePIR query paired with independent
uniform RLWE ciphertexts. -/
@[expose] noncomputable def hintlessHybridQueryEnsemble (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ) : PMF (List Bool) :=
  (hintlessHybridQueryLaw (n := n κ) (d := 2 ^ m κ) (Q := Q κ) (w κ) (B κ) (η κ) (j κ)).map
    encodeHintlessQueryWord

/-- Encoded ideal uniform HintlessPIR server query ensemble (independent of the queried index). -/
@[expose] noncomputable def hintlessUniformQueryEnsemble (c n w m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (hintlessUniformQueryLaw (c κ) (n κ) (w κ) (2 ^ m κ) (Q κ)).map encodeHintlessQueryWord

private def extractShiftedRLWECtVecWord (n d w Q : ℕ) (sWord rlweWord : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode rlweWord
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let delta := Q / 2 ^ w
  let aList := (List.range n).map fun k =>
    (List.range d).map fun t => (mat.getD (k * d + t) []).getD 0 0
  let bList := (List.range n).map fun k =>
    let sk := Cslib.Matrix.binaryEntry n w sWord 0 k
    (List.range d).map fun t =>
      let cur := p.2.getD (k * d + t) 0
      if decide (t = 0) then (cur + delta * sk) % Q else cur
  encProd (encList (encList encNat)) (encList (encList encNat)) (aList, bList)

private theorem extractShiftedRLWECtVecWord_encodeSample {n d w Q : ℕ} [NeZero Q] (hd : d ≠ 0)
    (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    extractShiftedRLWECtVecWord n d w Q (LWE.serializeSecret s) (ModuleLWE.encodeSample p) =
      encodeRLWECtVec (moduleLWEPairToRLWECtVec s p) := by
  rcases p with ⟨A, b⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  have hfinIdx (k t : ℕ) (hk : k < n) (ht : t < d) :
      ∃ hidx : k * d + t < n * d,
        (⟨k * d + t, hidx⟩ : Fin (n * d)) = finProdFinEquiv (⟨k, hk⟩, ⟨t, ht⟩) :=
    ⟨by
        have hlt : (k + 1) * d ≤ n * d := Nat.mul_le_mul_right d hk
        nlinarith,
      by
        ext
        simp [finProdFinEquiv]
        ring⟩
  unfold extractShiftedRLWECtVecWord ModuleLWE.encodeSample encodeRLWECtVec
    ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine congrArg (encProd (encList (encList encNat)) (encList (encList encNat))) (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkn : k < n := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    obtain ⟨hidx, hp⟩ := hfinIdx k t hkn htd
    have h0 : 0 < 1 * d := by omega
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, hpos⟩) := by
      ext
      simp [finProdFinEquiv]
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left h0,
      Option.getD_some]
    change (expandModuleMatrix A ⟨k * d + t, hidx⟩ ⟨0, h0⟩).val = _
    rw [hp, hc, expandModuleMatrix_apply]
    simp [rotMatrix, moduleLWEPairToRLWECtVec, moduleLWEPairToRLWECtVecOf]
  · refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkn : k < n := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    obtain ⟨hidx, hp⟩ := hfinIdx k t hkn htd
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
    rw [hp, flattenPolyVec_apply]
    have hsk : Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k = (s ⟨k, hkn⟩).val :=
      LWE.binaryEntry_serializeSecret s ⟨k, hkn⟩
    by_cases ht0 : t = 0
    · simp only [ht0, decide_true, ↓reduceIte, hsk, moduleLWEPairToRLWECtVec,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs, Int.cast_natCast]
      simpa only [ZMod.val_natCast] using congrArg ZMod.val
        (show (((b ⟨k, hkn⟩ ⟨0, hpos⟩).val + (Q / 2 ^ w) * (s ⟨k, hkn⟩).val : ℕ) : ZMod Q) =
            b ⟨k, hkn⟩ ⟨0, hpos⟩ + ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s ⟨k, hkn⟩).val : ZMod Q) by
          simp [Nat.cast_add, Nat.cast_mul])
    · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, moduleLWEPairToRLWECtVec,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs, add_zero]

@[fun_prop]
private theorem computableInPolyTime_extractShiftedRLWECtVecWord
    {α : Type} {encIn : α ↪ List Bool}
    {n d w Q : α → ℕ} {sWord rlweWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encNat)
    (hsWord : ComputableInPolyTime sWord encIn encBits)
    (hrlwe : ComputableInPolyTime rlweWord encIn encBits) :
    ComputableInPolyTime
      (fun a => extractShiftedRLWECtVecWord (n a) (d a) (w a) (Q a) (sWord a) (rlweWord a))
      encIn encBits := by
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hdecMat := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have haList : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun k => (List.range (d a)).map fun t =>
        ((Decoder.list (Decoder.list Decoder.nat)).decode
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (rlweWord a)).1).getD
            (k * d a + t) [] |>.getD 0 0) encIn (encList (encList encNat)) := by
    polytime
  have hbListOut : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun k => (List.range (d a)).map fun t =>
        if decide (t = 0) then
          (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (rlweWord a)).2.getD
            (k * d a + t) 0 +
            (Q a / 2 ^ w a) * Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 k) % Q a
        else
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (rlweWord a)).2.getD
            (k * d a + t) 0)
      encIn (encList (encList encNat)) := by
    polytime
  exact (haList.prod hbListOut).of_enc_eq fun _ => rfl

/-- Approximate uniform sampler of `n` RLWE ciphertext coefficient pairs `(aList, bList)` over
`ZMod Q` using `ProbComp.sampleModNat (Q.size + prec) Q`, serialized via `encPair`. -/
@[expose] noncomputable def sampleApproxRLWECtVecWith
    (encPair : List (List ℕ) × List (List ℕ) → List Bool)
    (n d Q prec : ℕ) : ProbComp (List Bool) :=
  let row := OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q)
  do
    let aList ← OracleComp.replicate n row
    let bList ← OracleComp.replicate n row
    return encPair (aList, bList)

/-- `sampleApproxRLWECtVecWith` is `(2 * n * d / 2 ^ prec)`-close to `uniformRLWECtVecLaw`
mapped through `encTyped` whenever `encPair` agrees with `encTyped ∘ rlweCtVecOfCoeffs`. -/
theorem closeTo_exact_approxRLWECtVecWith (n d Q prec : ℕ) [NeZero Q]
    (encPair : List (List ℕ) × List (List ℕ) → List Bool)
    (encTyped : (Fin n → Ciphertext d Q) → List Bool)
    (henc : ∀ p : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q),
      encPair
        (List.ofFn fun k => List.ofFn fun t => (p.1 k t).val,
         List.ofFn fun k => List.ofFn fun t => (p.2 k t).val) =
        encTyped (rlweCtVecOfCoeffs p)) :
    CloseTo
      ((uniformRLWECtVecLaw n d Q).map encTyped)
      (ProbComp.eval (sampleApproxRLWECtVecWith encPair n d Q prec))
      ((((2 * n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let coeffLaw : PMF (ZMod Q) :=
    (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)
  have hmat := ((closeTo_uniform_sampleModNat_residue Q prec).iid d).iid n
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] at hmat
  have hrep := ProbComp.eval_replicateFin_map
    (ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (Q.size + prec) Q) d) n
  simp only [ProbComp.eval_replicateFin, ProbComp.eval_map] at hrep
  let encArr : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q) → List Bool := fun p =>
    encPair
      (List.ofFn fun k => List.ofFn fun t => (p.1 k t).val,
       List.ofFn fun k => List.ofFn fun t => (p.2 k t).val)
  have hUniform : (uniformRLWECtVecLaw n d Q).map encTyped =
      (PMF.uniformOfFintype ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map encArr := by
    rw [uniformRLWECtVecLaw, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext henc).symm
  have hSample : ProbComp.eval (sampleApproxRLWECtVecWith encPair n d Q prec) =
      ((PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).bind fun a =>
        (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).map fun b => (a, b)).map
        encArr := by
    unfold sampleApproxRLWECtVecWith
    simp only [pmf_norm, PMF.map, hrep, coeffLaw, encArr]
  rw [hUniform, hSample, ← PMF.uniformOfFintype_prod]
  refine ((hmat.bind fun _ _ => hmat.map _).map encArr).mono ?_
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  simp only [div_eq_mul_inv, one_mul]
  ring_nf
  rfl

/-- Uniform strict-PPT realization of `sampleApproxRLWECtVecWith` from a polynomial-time
coefficient-pair serializer `encPair` and schedules `(n, d, Q, prec)`. -/
theorem isPPTOn_sampleApproxRLWECtVecWith {α : Type} {input : α ↪ List Bool}
    {encPair : α → List (List ℕ) × List (List ℕ) → List Bool}
    {n d Q prec : α → ℕ}
    (henc : ComputableInPolyTime
      (fun x : α × List (List ℕ) × List (List ℕ) => encPair x.1 x.2)
      (encProd input (encProd (encList (encList encNat)) (encList (encList encNat))))
      encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input encBits
      (fun a => sampleApproxRLWECtVecWith (encPair a) (n a) (d a) (Q a) (prec a)) := by
  have hsample : IsPPTOn input encNat
      (fun a => ProbComp.sampleModNat ((Q a).size + prec a) (Q a)) :=
    isPPTOn_sampleModNat (by
      have _ := ComputableInPolyTime.binary_size.comp hQ
      realize_ppt) hQ
  realize_ppt [sampleApproxRLWECtVecWith]

private noncomputable def sampleApproxRLWECtVecWord (n d Q prec : ℕ) : ProbComp (List Bool) :=
  sampleApproxRLWECtVecWith (encProd (encList (encList encNat)) (encList (encList encNat)))
    n d Q prec

private theorem closeTo_exact_approxRLWECtVecWord (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((uniformRLWECtVecLaw n d Q).map encodeRLWECtVec)
      (ProbComp.eval (sampleApproxRLWECtVecWord n d Q prec))
      ((((2 * n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) :=
  closeTo_exact_approxRLWECtVecWith n d Q prec
    (encProd (encList (encList encNat)) (encList (encList encNat))) encodeRLWECtVec
    fun _ => rfl

private theorem isPPTOn_sampleApproxRLWECtVecWord {n d Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxRLWECtVecWord (n κ) (d κ) (Q κ) κ) :=
  isPPTOn_sampleApproxRLWECtVecWith
    ((ComputableInPolyTime.snd _ _).encoding_comp) hn hd hQ (by realize_ppt)

/-- **Hop 1 (RLWE secrecy)**: under rank-1 `DecisionModuleLWEWith`, the real HintlessPIR server
query ensemble `hintlessQueryEnsemble` is `ComputationallyIndistinguishable` from
`hintlessHybridQueryEnsemble` (where the `n` RLWE secret encryptions are replaced by uniform). -/
theorem hintlessQuery_indistinguishable_hybrid (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret rlweError) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j)
      (hintlessHybridQueryEnsemble c n w η B m Q j) := by
  let procRLWE : ℕ → List Bool → ProbComp (List Bool) := fun κ sw => do
    let keys ← LWE.keyGenSerialized (n κ) (c κ) (w κ) (η κ)
    return encProd encBits encBits
      (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val keys.1,
        extractShiftedRLWECtVecWord (n κ) (2 ^ m κ) (w κ) (Q κ) keys.2 sw)
  have hproc : IsPPT encBits procRLWE := by
    realize_ppt [procRLWE]
  have hbind := hMLWE.encoded.bind hproc
  have hL : (fun κ =>
      (ModuleLWE.realEnsemble n (fun _ => 1) (fun k => 2 ^ m k) Q rlweSecret rlweError κ).bind
        (fun sw => ProbComp.eval (procRLWE κ sw))) =
      hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j := by
    funext κ
    simp only [procRLWE, hintlessQueryEnsemble, hintlessQueryLaw, ModuleLWE.realEnsemble,
      LWE.eval_keyGenSerialized, LWE.serializePublicMatrix, encodeHintlessQueryWord, pmf_norm,
      addScaleToCol0_toBinary,
      extractShiftedRLWECtVecWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
    pmf_swap
  have hR : (fun κ =>
      (ModuleLWE.uniformEnsemble n (fun _ => 1) (fun k => 2 ^ m k) Q κ).bind
        (fun sw => ProbComp.eval (procRLWE κ sw))) =
      hintlessHybridQueryEnsemble c n w η B m Q j := by
    funext κ
    simp only [procRLWE, hintlessHybridQueryEnsemble, hintlessHybridQueryLaw,
      ModuleLWE.uniformEnsemble, LWE.eval_keyGenSerialized, LWE.serializePublicMatrix,
      ← LWE.eval_keyGen_publicMatrix, encodeHintlessQueryWord, pmf_norm, PMF.map,
      addScaleToCol0_toBinary,
      extractShiftedRLWECtVecWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
    pmf_swap
    rename_i keys
    have hct := congrArg (PMF.map fun ct => encProd encBits encBits
      (Cslib.Matrix.toBinary (shiftCol0Matrix (B κ) (j κ).val keys.1), encodeRLWECtVec ct))
      (moduleLWEPairToRLWECtVecOf_uniform_eq (w κ) (d := 2 ^ m κ) (Q := Q κ)
        (fun k => ((keys.2 k).val : ℤ)))
    simpa only [moduleLWEPairToRLWECtVec, pmf_norm, PMF.map] using hct
  rwa [hL, hR] at hbind

/-- **DecisionLWE hop with independent side information**: let `side` be any ensemble of side words
that is statistically indistinguishable from the output of a uniform strict-PPT sampler
`sideSamp`. Under `DecisionLWE`, pairing the column-`j`-shifted SimplePIR query word with an
independent side word is `ComputationallyIndistinguishable` whether the query matrix word is drawn
from `LWE.realEnsemble` or from `LWE.uniformEnsemble`. The reduction samples the side word with
`sideSamp`, so no assumption on the side information itself is needed. -/
theorem simplePIRQueryWithSide_indistinguishable_uniform (c n w η B : ℕ → ℕ)
    (j : (κ : ℕ) → Fin (c κ))
    (side : ℕ → PMF (List Bool)) (sideSamp : ℕ → ProbComp (List Bool))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hside : StatisticallyIndistinguishable side fun κ => ProbComp.eval (sideSamp κ))
    (hsamp : IsPPTOn encUnary encBits sideSamp)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ComputationallyIndistinguishable
      (fun κ => (side κ).bind fun sW =>
        (LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k)) κ).map fun qW =>
          encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, sW))
      (fun κ => (side κ).bind fun sW =>
        (LWE.uniformEnsemble n c w κ).map fun qW =>
          encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, sW)) := by
  let mkView (qL sL : ℕ → PMF (List Bool)) (κ : ℕ) :=
    (sL κ).bind fun sW => (qL κ).map fun qW =>
      encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, sW)
  let approx κ := ProbComp.eval (sideSamp κ)
  let procLWE : ℕ → List Bool → ProbComp (List Bool) := fun κ matW => do
    let sW ← sideSamp κ
    return encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val matW, sW)
  have hproc : IsPPT encBits procLWE := by
    realize_ppt [procLWE]
  have hmap_eq (qL : ℕ → PMF (List Bool)) :
      (fun κ => (qL κ).bind fun matW => ProbComp.eval (procLWE κ matW)) = mkView qL approx :=
    funext fun κ => by
      simp only [procLWE, mkView, approx, pmf_norm, PMF.map]
      pmf_swap
  have hHop := hLWE.encoded.bind hproc
  rw [hmap_eq, hmap_eq] at hHop
  exact ((hside.bind _).computationallyIndistinguishable.trans hHop).trans
    (hside.symm.bind _).computationallyIndistinguishable

/-- **Hop 2 (LWE secrecy)**: under `DecisionLWE`, `hintlessHybridQueryEnsemble` is
`ComputationallyIndistinguishable` from `hintlessUniformQueryEnsemble` (replacing the SimplePIR
LWE query with uniform while sampling the independent uniform RLWE ciphertexts to `2 * n * d / 2^κ`
statistical accuracy via `ProbComp.sampleModNat`). -/
theorem hintlessHybrid_indistinguishable_uniform (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (j : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ComputationallyIndistinguishable
      (hintlessHybridQueryEnsemble c n w η B m Q j)
      (hintlessUniformQueryEnsemble c n w m Q) := by
  let exactCT κ := (uniformRLWECtVecLaw (n κ) (2 ^ m κ) (Q κ)).map encodeRLWECtVec
  let approxCT κ := ProbComp.eval (sampleApproxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ)
  let mkView (qL ctL : ℕ → PMF (List Bool)) (κ : ℕ) :=
    (ctL κ).bind fun ctW => (qL κ).map fun qW =>
      encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, ctW)
  let realQ := LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k))
  let unifQ := LWE.uniformEnsemble n c w
  have hHyb : hintlessHybridQueryEnsemble c n w η B m Q j = mkView realQ exactCT :=
    funext fun κ => by
      simp only [hintlessHybridQueryEnsemble, hintlessHybridQueryLaw, mkView, realQ, exactCT,
        LWE.realEnsemble, encodeHintlessQueryWord, pmf_norm, PMF.map, addScaleToCol0_toBinary]
      pmf_swap
  have hUnif : hintlessUniformQueryEnsemble c n w m Q = mkView unifQ exactCT :=
    funext fun κ => by
      simp only [mkView, unifQ, hintlessUniformQueryEnsemble, hintlessUniformQueryLaw, exactCT,
        encodeHintlessQueryWord, pmf_norm, PMF.map]
      pmf_swap
      rename_i ct
      have hsh := congrArg (PMF.map fun qW => encProd encBits encBits (qW, encodeRLWECtVec ct))
        (map_addScaleToCol0_uniformEnsemble n c w B κ (j κ).val)
      simpa only [LWE.uniformEnsemble, pmf_norm, PMF.map] using hsh.symm
  have hCT : StatisticallyIndistinguishable exactCT approxCT :=
    ⟨_, by negligible, fun κ => closeTo_exact_approxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ⟩
  rw [hHyb, hUnif]
  exact simplePIRQueryWithSide_indistinguishable_uniform c n w η B j exactCT _ hc hn hw hB hj hCT
    (isPPTOn_sampleApproxRLWECtVecWord hn hd hQ) hLWE

/-- **Asymptotic uniform strict-PPT indistinguishability of HintlessPIR queries from uniform**:
under `DecisionLWE` and rank-1 `DecisionModuleLWEWith`, the real HintlessPIR query ensemble for any
poly-time column family `j κ : Fin (c κ)` is computationally indistinguishable from the
index-independent uniform ensemble `hintlessUniformQueryEnsemble`. -/
theorem hintlessPIR_query_indistinguishable_uniform (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret rlweError) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j)
      (hintlessUniformQueryEnsemble c n w m Q) :=
  (hintlessQuery_indistinguishable_hybrid c n w η B m Q rlweSecret rlweError j
      hc hn hw hη hB hd hQ hj hMLWE).trans
    (hintlessHybrid_indistinguishable_uniform c n w η B m Q j hc hn hw hB hd hQ hj hLWE)

/-- **HintlessPIR single-server fixed-index query privacy**: under `DecisionLWE` and rank-1
`DecisionModuleLWEWith`, any two poly-time computable target column families `j₀, j₁` induce
computationally indistinguishable HintlessPIR server query ensembles. -/
theorem hintlessPIR_query_private (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j₀ j₁ : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj₀ : ComputableInPolyTime (fun κ => (j₀ κ).val) encUnary encNat)
    (hj₁ : ComputableInPolyTime (fun κ => (j₁ κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret rlweError) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j₀)
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j₁) :=
  (hintlessPIR_query_indistinguishable_uniform c n w η B m Q rlweSecret rlweError j₀
      hc hn hw hη hB hd hQ hj₀ hLWE hMLWE).trans
    (hintlessPIR_query_indistinguishable_uniform c n w η B m Q rlweSecret rlweError j₁
      hc hn hw hη hB hd hQ hj₁ hLWE hMLWE).symm

/-- Specialization of `hintlessPIR_query_private` to standard rank-1 `DecisionModuleLWE` (uniform
RLWE secret and i.i.d. polynomial error law `rlweNoise`). -/
theorem hintlessPIR_query_private_of_decisionModuleLWE (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweNoise : (κ : ℕ) → PMF (Fin (2 ^ m κ) → ZMod (Q κ)))
    (j₀ j₁ : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj₀ : ComputableInPolyTime (fun κ => (j₀ κ).val) encUnary encNat)
    (hj₁ : ComputableInPolyTime (fun κ => (j₁ κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweNoise) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin (n κ) => rlweNoise κ) j₀)
      (hintlessQueryEnsemble c n w η B m Q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin (n κ) => rlweNoise κ) j₁) :=
  hintlessPIR_query_private c n w η B m Q _ _ j₀ j₁ hc hn hw hη hB hd hQ hj₀ hj₁ hLWE
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hMLWE)

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
