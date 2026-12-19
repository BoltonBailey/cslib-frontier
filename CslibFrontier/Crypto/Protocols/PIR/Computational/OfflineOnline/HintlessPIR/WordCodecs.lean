/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal Word-Level Codecs and Approximate Samplers for Offline-Online HintlessPIR

Internal scaffolding (privately imported by `OfflineOnline.HintlessPIR.Privacy`) providing
executable fixed-width RLWE/HintlessPIR word codecs, `ProbComp.sampleModNat`-based approximate
uniform samplers, exact distributional equivalences, `CloseTo` statistical closeness bounds, and
uniform strict-PPT / polynomial-time certificates.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.gridColVal`: column coordinate
  projection on `Fin r × Fin c`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.sampleApproxRLWECtVecFixed`,
  `hintlessApproxSimQueryWord`, `hintlessSimQueryWordSamp`, `hintlessQueryWordSamp`,
  `hintlessApproxQueryWordLaw`: approximate RLWE ciphertext, simulator, and query samplers.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.extractCenteredRLWECtVecFixed`:
  word-level fixed-width extractor from serialized `ModuleLWE` samples and centered LWE secrets.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.isPPTOn_sampleApproxRLWECtVecFixed`,
  `isPPT_hintlessSimQueryWordSamp`, `computableInPolyTime_extractCenteredRLWECtVecFixed`,
  `isPPT_hintlessQueryWordSamp`, `computableInPolyTime_gridColVal`: uniform strict-PPT and
  polynomial-time realizability certificates.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.closeTo_exact_approxRLWECtVecFixed`,
  `closeTo_hintlessQueryWordLaw_approx`: statistical closeness bounds for approximate
  `sampleModNat` RLWE sampling.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Shared Fixed-Width RLWE Serializer & Centered Lift Helpers -/

private theorem flatMap_rlweCtVecFixed_eq {n d Q : ℕ} (f g : ℕ → ℕ → ℕ)
    (ct : Fin n → Ciphertext d Q)
    (hf : ∀ (k : Fin n) (t : Fin d), f k.val t.val = ((ct k).mask.coeffs t).val)
    (hg : ∀ (k : Fin n) (t : Fin d), g k.val t.val = ((ct k).body.coeffs t).val) :
    ((List.range n).flatMap fun k =>
      ((List.range d).flatMap fun t => Cslib.BitString.lowBits Q.size (f k t)) ++
      ((List.range d).flatMap fun t => Cslib.BitString.lowBits Q.size (g k t))) =
      serializeRLWECtVecFixed ct := by
  simp only [serializeRLWECtVecFixed, List.flatMap_def, List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => congrArg₂ (· ++ ·) ?_ ?_)) <;>
    exact congrArg List.flatten (congrArg List.ofFn (funext fun t =>
      congrArg (Cslib.BitString.lowBits Q.size) (by first | exact hf k t | exact hg k t)))

private def centeredSecretLift (w sk : ℕ) : ℤ :=
  if decide (2 * sk ≤ 2 ^ w) then (sk : ℤ) else (sk : ℤ) - (2 ^ w : ℤ)

private theorem centeredSecretLift_binaryEntry {n w : ℕ} (sWord : List Bool) (k : Fin n) :
    centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k.val) =
      (LWE.decodeSecret n w sWord k).valMinAbs := by
  have : NeZero (2 ^ w) := ⟨(Nat.two_pow_pos w).ne'⟩
  have hsk : Cslib.Matrix.binaryEntry n w sWord 0 k.val = (LWE.decodeSecret n w sWord k).val := by
    simp only [LWE.decodeSecret, Cslib.Matrix.ofBinary_apply, ZMod.val_natCast]
    exact (Nat.mod_eq_of_lt (Cslib.Matrix.binaryEntry_lt n w sWord 0 k.val)).symm
  rw [hsk, centeredSecretLift, ZMod.valMinAbs_def_pos]
  have hle : (2 * (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w) ↔
      (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w / 2 := by omega
  simp only [hle, decide_eq_true_eq]
  split_ifs <;> rfl

@[local fun_prop] private theorem computableInPolyTime_centeredSecretLift {α : Type}
    {input : α ↪ List Bool} {w sk : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hsk : ComputableInPolyTime sk input encNat) :
    ComputableInPolyTime (fun a => centeredSecretLift (w a) (sk a)) input encIntBin := by
  unfold centeredSecretLift
  have _ := hw
  have _ := hsk
  polytime

/-- Column coordinate of a grid index `Fin r × Fin c`. -/
@[expose] def gridColVal {r c : ℕ} (idx : Fin r × Fin c) : ℕ := idx.2.val

/-- `gridColVal` is polynomial-time computable on any encoding of `Fin r × Fin c`. -/
@[fun_prop] theorem computableInPolyTime_gridColVal {α : Type} {input : α ↪ List Bool}
    {r c : ℕ} {encIdx : Fin r × Fin c ↪ List Bool} {f : α → Fin r × Fin c}
    (hf : ComputableInPolyTime f input encIdx) :
    ComputableInPolyTime (fun a => gridColVal (f a)) input encUnary :=
  (ComputableInPolyTime.of_finite gridColVal).comp hf

/-! ### 2. Approximate Uniform RLWE Ciphertext-Vector Sampler & Simulator -/

private def encodeRLWEPairList (n Q : ℕ) (aList bList : List (List ℕ)) : List Bool :=
  (List.range n).flatMap fun k =>
    ((aList.getD k []).flatMap (Cslib.BitString.lowBits Q.size)) ++
      ((bList.getD k []).flatMap (Cslib.BitString.lowBits Q.size))

/-- Uniform strict-PPT sampler producing `2 * n * d` approximate uniform residues modulo `Q` via
`ProbComp.sampleModNat (Q.size + prec) Q` in `serializeRLWECtVecFixed` wire format. -/
noncomputable def sampleApproxRLWECtVecFixed (n d Q prec : ℕ) : ProbComp (List Bool) :=
  HintlessPIR.sampleApproxRLWECtVecWith (fun p => encodeRLWEPairList n Q p.1 p.2) n d Q prec

/-- Statistical closeness between exact `uniformRLWECtVecLaw` and `sampleApproxRLWECtVecFixed`. -/
theorem closeTo_exact_approxRLWECtVecFixed (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((uniformRLWECtVecLaw n d Q).map serializeRLWECtVecFixed)
      (ProbComp.eval (sampleApproxRLWECtVecFixed n d Q prec))
      ((((2 * n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  refine HintlessPIR.closeTo_exact_approxRLWECtVecWith n d Q prec
    (fun p => encodeRLWEPairList n Q p.1 p.2) serializeRLWECtVecFixed fun p => ?_
  simp only [encodeRLWEPairList, serializeRLWECtVecFixed, rlweCtVecOfCoeffs, List.flatMap_def,
    List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some,
    List.map_ofFn, Function.comp_def]

/-- `sampleApproxRLWECtVecFixed` is uniform strict-PPT. -/
theorem isPPTOn_sampleApproxRLWECtVecFixed {n d Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxRLWECtVecFixed (n κ) (d κ) (Q κ) κ) :=
  HintlessPIR.isPPTOn_sampleApproxRLWECtVecWith (by realize_ppt [encodeRLWEPairList])
    hn hd hQ (by realize_ppt)

/-- Approximate index-independent query-wire simulator replacing exact RLWE uniform sampling with
`sampleApproxRLWECtVecFixed`. -/
@[expose] noncomputable def hintlessApproxSimQueryWord (n w m Q c κ : ℕ) : ProbComp (List Bool) :=
  hintlessSimOf c w (sampleApproxRLWECtVecFixed n (2 ^ m) Q κ)

/-- Uniform strict-PPT simulator matching `hintlessApproxSimQueryWord`. -/
noncomputable def hintlessSimQueryWordSamp (n w m Q c κ : ℕ) : ProbComp (List Bool) := do
  let uWord ← BitString.sampleList (c * w)
  let ctWord ← sampleApproxRLWECtVecFixed n (2 ^ m) Q κ
  return uWord ++ ctWord

/-- `hintlessSimQueryWordSamp` has the exact law of `hintlessApproxSimQueryWord`. -/
theorem eval_hintlessSimQueryWordSamp_eq (n w m Q c κ : ℕ) :
    ProbComp.eval (hintlessSimQueryWordSamp n w m Q c κ) =
      ProbComp.eval (hintlessApproxSimQueryWord n w m Q c κ) := by
  simp only [hintlessSimQueryWordSamp, hintlessApproxSimQueryWord, hintlessSimOf,
    BitString.eval_sampleList, LWE.eval_sampleVector, ← LWE.map_toBinary_rowVec_uniform c w,
    pmf_norm]

/-- `hintlessSimQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessSimQueryWordSamp {n w m Q : ℕ → ℕ} (c : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ) := by
  have hct := isPPTOn_sampleApproxRLWECtVecFixed hn hd hQ
  realize_ppt [hintlessSimQueryWordSamp]

/-! ### 3. Module-LWE Fixed-Width Sample Extraction Codec -/

private def rlweCtEntryShift (n w Q : ℕ) (sWord : List Bool) (k t cur : ℕ) : ℕ :=
  if decide (t = 0) then
    let sInt := centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k)
    (((cur : ℤ) + ((Q / 2 ^ w : ℕ) : ℤ) * sInt) % (Q : ℤ)).toNat
  else cur

/-- Extract `serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs) p)`
from `LWE.serializeSecret s` and `ModuleLWE.encodeSample p`. -/
def extractCenteredRLWECtVecFixed (n d w Q : ℕ) (sWord rlweWord : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode rlweWord
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  (List.range n).flatMap fun k =>
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((mat.getD (k * d + t) []).getD 0 0)) ++
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size
        (rlweCtEntryShift n w Q sWord k t (p.2.getD (k * d + t) 0)))

/-- `extractCenteredRLWECtVecFixed` matches `serializeRLWECtVecFixed ∘ moduleLWEPairToRLWECtVecOf`
under centered `valMinAbs` lifting. -/
theorem extractCenteredRLWECtVecFixed_encodeSample {n d w Q : ℕ} [NeZero Q]
    (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    extractCenteredRLWECtVecFixed n d w Q (LWE.serializeSecret s) (ModuleLWE.encodeSample p) =
      serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs) p) := by
  rcases p with ⟨A, b⟩
  have hfinIdx (k : Fin n) (t : Fin d) :
      ∃ hidx : k.val * d + t.val < n * d,
        (⟨k.val * d + t.val, hidx⟩ : Fin (n * d)) = finProdFinEquiv (k, t) := by
    have hval : (finProdFinEquiv (k, t)).val = k.val * d + t.val := by
      simp [finProdFinEquiv_apply_val]
      ring
    exact ⟨hval ▸ (finProdFinEquiv (k, t)).isLt, Fin.ext hval.symm⟩
  unfold extractCenteredRLWECtVecFixed ModuleLWE.encodeSample ModuleSIS.encodeMatrix
    SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine flatMap_rlweCtVecFixed_eq _ _ _ (fun k t => ?_) (fun k t => ?_)
  · obtain ⟨hidx, hp⟩ := hfinIdx k t
    have h0 : 0 < 1 * d := by simpa using t.pos
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, t.pos⟩) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left h0,
      Option.getD_some, moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs]
    change (expandModuleMatrix A ⟨k.val * d + t.val, hidx⟩ ⟨0, h0⟩).val = _
    rw [hp, hc, expandModuleMatrix_apply]
    simp [rotMatrix, show (⟨0, t.pos⟩ : Fin d) ≤ t from Nat.zero_le t.val]
  · obtain ⟨hidx, hp⟩ := hfinIdx k t
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some,
      flattenPolyVec_apply, hp]
    have hsLift : centeredSecretLift w (Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k) =
        (s k).valMinAbs := by
      simpa [LWE.decode_serializeSecret] using
        centeredSecretLift_binaryEntry (w := w) (LWE.serializeSecret s) k
    rcases t with ⟨_ | t', htlt⟩
    · simp only [rlweCtEntryShift, decide_true, ↓reduceIte, hsLift, moduleLWEPairToRLWECtVecOf,
        Negacyclic.coeffs_ofCoeffs]
      rw [← ZMod.val_intCast, Int.toNat_natCast]
      congr 1
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp only [rlweCtEntryShift, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs, add_zero]

@[local fun_prop] private theorem computableInPolyTime_rlweCtEntryShift {α : Type}
    {input : α ↪ List Bool} {n w Q k t cur : α → ℕ} {sWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hcur : ComputableInPolyTime cur input encNat) :
    ComputableInPolyTime
      (fun a => rlweCtEntryShift (n a) (w a) (Q a) (sWord a) (k a) (t a) (cur a))
      input encNat := by
  realize_ppt [rlweCtEntryShift]

/-- `extractCenteredRLWECtVecFixed` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractCenteredRLWECtVecFixed {α : Type}
    {input : α ↪ List Bool} {n d w Q : α → ℕ} {sWord rlweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hrlwe : ComputableInPolyTime rlweWord input encBits) :
    ComputableInPolyTime
      (fun a => extractCenteredRLWECtVecFixed (n a) (d a) (w a) (Q a) (sWord a) (rlweWord a))
      input encBits := by
  realize_ppt [extractCenteredRLWECtVecFixed]

/-! ### 4. Executable Query Word Builder & Approximate Query Sampler -/

private def negacyclicMulBodyEntry (d w Q : ℕ) (aList sList : List ℕ) (erList : List ℤ)
    (sInt : ℤ) (t : ℕ) : ℕ :=
  let conv : ℤ := ((List.range d).map fun j =>
    let bj : ℤ := (sList.getD j 0 : ℤ)
    if decide (j ≤ t) then (aList.getD (t - j) 0 : ℤ) * bj
    else -((aList.getD (d + t - j) 0 : ℤ) * bj)).sum
  ((conv + erList.getD t 0 +
    if decide (t = 0) then ((Q / 2 ^ w : ℕ) : ℤ) * sInt else 0) % (Q : ℤ)).toNat

@[local fun_prop] private theorem computableInPolyTime_negacyclicMulBodyEntry {α : Type}
    {input : α ↪ List Bool} {d w Q t : α → ℕ}
    {aList sList : α → List ℕ} {erList : α → List ℤ} {sInt : α → ℤ}
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (ha : ComputableInPolyTime aList input (encList encNat))
    (hs : ComputableInPolyTime sList input (encList encNat))
    (her : ComputableInPolyTime erList input (encList encIntBin))
    (hsInt : ComputableInPolyTime sInt input encIntBin)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime
      (fun a => negacyclicMulBodyEntry (d a) (w a) (Q a) (aList a) (sList a) (erList a)
        (sInt a) (t a))
      input encNat := by
  unfold negacyclicMulBodyEntry
  polytime

private def computeHintlessQueryWord (n w m Q c B j : ℕ) (crsWord sWord : List Bool)
    (eList : List ℤ) (srList : List ℕ) (ArList : List (List ℕ)) (erList : List (List ℤ)) :
    List Bool :=
  computeSimplePIRQueryWord n w c B j crsWord sWord eList ++
    (List.range n).flatMap fun k =>
      let sInt := centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k)
      let ak := ArList.getD k []
      let ek := erList.getD k []
      ((List.range (2 ^ m)).flatMap fun t => Cslib.BitString.lowBits Q.size (ak.getD t 0 % Q)) ++
      ((List.range (2 ^ m)).flatMap fun t =>
        Cslib.BitString.lowBits Q.size (negacyclicMulBodyEntry (2 ^ m) w Q ak srList ek sInt t))

private theorem computeHintlessQueryWord_eq {r c B n w m Q : ℕ} [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (sWord : List Bool)
    (e : Fin c → ℤ) (j : Fin c) (s_r : Fin (2 ^ m) → ℕ) (A_r : Fin n → Fin (2 ^ m) → ℕ)
    (e_r : Fin n → Fin (2 ^ m) → ℤ) :
    computeHintlessQueryWord n w m Q c B j.val (Cslib.Matrix.toBinary A) sWord (List.ofFn e)
        (List.ofFn s_r) (List.ofFn fun k => List.ofFn (A_r k))
        (List.ofFn fun k => List.ofFn (e_r k)) =
      serializeHintlessQueryFixed
        (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
          A (LWE.decodeSecret n w sWord) (fun k => ((LWE.decodeSecret n w sWord) k).valMinAbs)
          e j (Negacyclic.ofCoeffs fun t => (s_r t : ZMod Q))
          (fun k => Negacyclic.ofCoeffs fun t => (A_r k t : ZMod Q))
          (fun k => Negacyclic.ofCoeffs (e_r k))) := by
  simp only [computeHintlessQueryWord, serializeHintlessQueryFixed, computeSimplePIRQueryWord_eq]
  refine congrArg₂ (· ++ ·) rfl (flatMap_rlweCtVecFixed_eq _ _ _ (fun k t => ?_) (fun k t => ?_))
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, t.isLt, ↓reduceDIte,
      Option.getD_some, hintlessQuery, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, t.isLt, ↓reduceDIte,
      Option.getD_some, centeredSecretLift_binaryEntry, negacyclicMulBodyEntry,
      List.map_range_eq_ofFn, List.sum_ofFn]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    simp only [hintlessQuery, HintlessPIRParams.rlweScale, HintlessPIRParams.q,
      Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_mul, negacyclicMul,
      _root_.Matrix.mulVec, dotProduct, castPoly, coeffs_mapPoly, Algebra.algebraMap_eq_smul_one,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one,
      Int.coe_castRingHom, Int.cast_add, Int.cast_sum, Fin.eta]
    rw [add_right_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_) ?_) rfl
    · by_cases hle : u ≤ t
      · have hle' : u.val ≤ t.val := hle
        simp [hle, hle', u.isLt, show t.val - u.val < 2 ^ m by omega, rotMatrix]
      · have hle' : ¬ u.val ≤ t.val := hle
        simp [hle, hle', u.isLt, show 2 ^ m + t.val - u.val < 2 ^ m by omega, rotMatrix, neg_mul]
    · rcases t with ⟨_ | t', htlt⟩ <;> simp [-Int.natCast_ediv]

@[local fun_prop] private theorem computableInPolyTime_computeHintlessQueryWord {α : Type}
    {input : α ↪ List Bool} {n w m Q j : α → ℕ} {crsWord sWord : α → List Bool}
    {eList : α → List ℤ} {srList : α → List ℕ}
    {ArList : α → List (List ℕ)} {erList : α → List (List ℤ)} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hd : ComputableInPolyTime (fun a => 2 ^ m a) input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hj : ComputableInPolyTime j input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (he : ComputableInPolyTime eList input (encList encIntBin))
    (hsr : ComputableInPolyTime srList input (encList encNat))
    (hAr : ComputableInPolyTime ArList input (encList (encList encNat)))
    (her : ComputableInPolyTime erList input (encList (encList encIntBin))) :
    ComputableInPolyTime
      (fun a => computeHintlessQueryWord (n a) (w a) (m a) (Q a) c B (j a)
        (crsWord a) (sWord a) (eList a) (srList a) (ArList a) (erList a))
      input encBits := by
  realize_ppt [computeHintlessQueryWord]

/-- Uniform strict-PPT word-level query sampler for `hintlessApproxQueryWordLaw`. -/
noncomputable def hintlessQueryWordSamp (n w η m Q η_rlwe : ℕ → ℕ)
    (r c B : ℕ) (κ : ℕ) (crsWord : List Bool) (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← BitString.sampleList (n κ * w κ)
  let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
  let polyMod := OracleComp.replicate (2 ^ m κ) (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ))
  let s_rList ← polyMod
  let A_rList ← OracleComp.replicate (n κ) polyMod
  let e_rList ← OracleComp.replicate (n κ)
    (OracleComp.replicate (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
  return computeHintlessQueryWord (n κ) (w κ) (m κ) (Q κ) c B (gridColVal idx) crsWord sWord eList
    s_rList A_rList e_rList

/-- Approximate per-query wire distribution replacing exact uniform `ZMod (Q κ)` sampling in
`hintlessQueryWordLaw` with `ProbComp.sampleModNat ((Q κ).size + prec) (Q κ)`. -/
noncomputable def hintlessApproxQueryWordLaw {r : ℕ} (n w η m Q η_rlwe : ℕ)
    (c B prec : ℕ) (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
    (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_r ← OracleComp.replicateFin (2 ^ m)
    ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q)
  let A_r ← OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
    ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs s_r) (fun k => Negacyclic.ofCoeffs (A_r k))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- `hintlessQueryWordSamp` has the exact law of `hintlessApproxQueryWordLaw`. -/
theorem eval_hintlessQueryWordSamp_eq {n w η m Q η_rlwe : ℕ → ℕ} {r c B κ : ℕ}
    [NeZero (Q κ)] (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (idx : Fin r × Fin c) :
    ProbComp.eval (hintlessQueryWordSamp n w η m Q η_rlwe r c B κ (Cslib.Matrix.toBinary A) idx) =
      ProbComp.eval (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ)
        c B κ A idx) := by
  have hAr_law : ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      ((Nat.cast : ℕ → ZMod (Q κ)) <$> ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)))) =
    (ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ))))).map
      (fun M k t => (M k t : ZMod (Q κ))) := by
    rw [ProbComp.eval_replicateFin, ProbComp.eval_replicateFin_map_coords (2 ^ m κ) _ Nat.cast,
      ← ProbComp.eval_map, ← ProbComp.eval_replicateFin, ProbComp.eval_replicateFin_map_coords]
  simp only [hintlessQueryWordSamp, hintlessApproxQueryWordLaw, gridColVal,
    BitString.eval_sampleList, ← OracleComp.map_ofFn_replicateFin, LWE.eval_sampleVector,
    ← LWE.map_ofRowWord_uniformList (n κ) (w κ),
    ProbComp.eval_replicateFin_map_coords (2 ^ m κ) _ Nat.cast, hAr_law,
    ProbComp.eval_replicateFin_map_coords (n κ) _ List.ofFn, pmf_norm]
  exact congrArg (PMF.bind _) (funext fun sWord => congrArg (PMF.bind _) (funext fun e =>
    congrArg (PMF.bind _) (funext fun s_r => congrArg (PMF.bind _) (funext fun A_r =>
      congrArg (PMF.bind _) (funext fun e_r =>
        congrArg PMF.pure (computeHintlessQueryWord_eq A sWord e idx.2 s_r A_r e_r))))))

/-- `hintlessQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessQueryWordSamp {n w η m Q η_rlwe : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => hintlessQueryWordSamp n w η m Q η_rlwe r c B p.1 p.2.1 p.2.2) := by
  have hcb : IsPPTOn encUnary encIntBin (fun κ => ProbComp.sampleCenteredBinomial (η κ)) :=
    ComputableInPolyTime.sampleCenteredBinomial hη
  have hcbR : IsPPTOn encUnary encIntBin (fun κ => ProbComp.sampleCenteredBinomial (η_rlwe κ)) :=
    ComputableInPolyTime.sampleCenteredBinomial hη_rlwe
  have hmod : IsPPTOn encUnary encNat (fun κ => ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)) :=
    isPPTOn_sampleModNat (by
      have _ := ComputableInPolyTime.binary_size.comp hQ
      realize_ppt) hQ
  realize_ppt [hintlessQueryWordSamp]

/-! ### 5. Statistical Closeness Bounds -/

/-- Statistical closeness between exact `hintlessQueryWordLaw` and `hintlessApproxQueryWordLaw`. -/
theorem closeTo_hintlessQueryWordLaw_approx {r : ℕ} (n w η m Q η_rlwe c B prec : ℕ)
    [NeZero Q] (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    CloseTo
      (ProbComp.eval (hintlessQueryWordLaw n w η m Q η_rlwe c B A idx))
      (ProbComp.eval (hintlessApproxQueryWordLaw n w η m Q η_rlwe c B prec A idx))
      ((((1 + n) * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) := by
  let coeffLaw : PMF (ZMod Q) :=
    (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)
  have hcoeff := closeTo_uniform_sampleModNat_residue Q prec
  have hsr : CloseTo (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
      ((PMF.pi fun _ : Fin (2 ^ m) => coeffLaw).map (fun v (_ : Fin 1) => v))
      (((2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) := by
    have hs := (hcoeff.iid (2 ^ m)).map (Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm
    simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv] at hs
    exact (show (⇑(Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm) =
      (fun v (_ : Fin 1) => v) from rfl) ▸ by simpa only [mul_one_div, coeffLaw] using hs
  let eM : (Fin n → Fin (2 ^ m) → ZMod Q) ≃ _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm
  have hAr : CloseTo (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q)))
      ((PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin (2 ^ m) => coeffLaw).map eM)
      (((n * 2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) := by
    have hA := ((hcoeff.iid (2 ^ m)).iid n).map eM
    simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv] at hA
    refine hA.mono ?_
    rw [mul_one_div, ← mul_div_assoc, ← Nat.cast_mul]
  simp only [hintlessQueryWordLaw, hintlessApproxQueryWordLaw, pmf_norm, ProbComp.eval_uniform,
    ProbComp.eval_replicateFin, ProbComp.eval_map]
  peel_binds s e
  have hstep := hsr.bind fun a _ =>
    show CloseTo _ _ (((n * 2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) by
      simpa only [PMF.bind_map, add_zero] using hAr.bind fun a_1 _ => CloseTo.refl
        ((ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
          (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun a_2 =>
          PMF.pure (serializeHintlessQueryFixed
            (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q } A s
              (fun k => (s k).valMinAbs) e idx.2 { coeffs := a 0 }
              (fun k => { coeffs := a_1 k 0 }) fun k => { coeffs := a_2 k })))
  rw [PMF.bind_map] at hstep
  refine hstep.mono ?_
  simp only [← ENNReal.add_div, ← Nat.cast_add,
    show (2 ^ m + n * 2 ^ m : ℕ) = (1 + n) * 2 ^ m by ring]
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  exact le_rfl

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal
