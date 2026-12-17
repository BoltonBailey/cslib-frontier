/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
public import CslibFrontier.Computability.Probabilistic.Sampling.SubsetUnranking
public import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.NonsingularMatrix
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Samplers for `GL_k(𝔽₂)`, `Sₙ`, and Weight-`t` Error Words

Executable strict polynomial-time (`IsPPTOn`) samplers and exponential total-variation closeness
bounds (`Cslib.Probability.CloseTo`) for the distributions required by word-level McEliece and
Niederreiter PKE: `sampleGLBits` for invertible `k × k` matrices, `samplePermList` for
permutations in `Equiv.Perm (Fin n)`, and `Cslib.Probability.sampleSubsetProgram` for uniform
weight-`t` error words of length `n`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.sampleGLBits`: strict-PPT uniform `GL_k(𝔽₂)` sampler (`k × k`
  row-major bits) via `OracleComp.retry` on `isFullRankBits k k`.
* `Cslib.Crypto.Protocols.McEliece.permFromList`: decoder from `List ℕ` to `Equiv.Perm (Fin n)`.
* `Cslib.Crypto.Protocols.McEliece.samplePermList`: strict-PPT permutation-list sampler via
  iterating `fyBatch` for `fuel` batches.
* `Cslib.Crypto.Protocols.McEliece.uniformWeightVecPMF`: uniform distribution over
  Hamming-weight-`t` vectors in `Fin n → ZMod 2`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.mem_support_sampleGLBits`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_sampleGLBits_uniform`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_sampleGLBits`: support, `(3 / 4) ^ fuel` TV-distance
  bound, and `IsPPTOn` certificate for `sampleGLBits`.
* `Cslib.Crypto.Protocols.McEliece.mem_support_samplePermList`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_samplePermList_uniform`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_samplePermList`: support, `(2⁻¹) ^ fuel` TV-distance
  bound, and `IsPPTOn` certificate for `samplePermList`.
* `Cslib.Crypto.Protocols.McEliece.mem_support_sampleSubsetProgram_bits`,
  `Cslib.Crypto.Protocols.McEliece.closeTo_sampleSubsetProgram_uniform`: support and
  `(n.choose t) / 2 ^ width` TV-distance bound for `Cslib.Probability.sampleSubsetProgram`.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.OracleComp Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal BigOperators

/-! ### 1. Matrix invertibility and uniform `GL_k(𝔽₂)` sampling -/

section GLBits

private theorem isFullRankBits_square_iff_isUnit_det (k : ℕ) (Mbits : List Bool) :
    isFullRankBits k k Mbits = true ↔ IsUnit (matFromBits k k Mbits).det := by
  have hcard : (matFromBits k k Mbits).rank = k ↔ (matFromBits k k Mbits).mulVec.Surjective := by
    simpa using (Matrix.mulVec_surjective_iff_rank_eq_card (M := matFromBits k k Mbits)).symm
  rw [isFullRankBits_eq_true_iff, hcard, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]

private def equivBitMatrix (k : ℕ) :
    Cslib.BitString (k * k) ≃ Matrix (Fin k) (Fin k) (ZMod 2) where
  toFun f := matFromBits k k (List.ofFn f)
  invFun A := Cslib.BitString.ofList (k * k) (matToBits A)
  left_inv f := by dsimp; rw [matToBits_matFromBits (by simp), Cslib.BitString.ofList_ofFn]
  right_inv A := by dsimp; rw [Cslib.BitString.ofFn_ofList (by simp), matFromBits_matToBits]

private theorem eval_sampleList_map_matFromBits (k : ℕ) :
    (ProbComp.eval (Cslib.BitString.sampleList (k * k))).map (matFromBits k k) =
      PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2)) := by
  rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList, PMF.map_comp]
  exact PMF.uniformOfFintype_map_equiv (equivBitMatrix k)

private noncomputable def sampleGLAttempt (k : ℕ) : ProbComp (ℕ × List Bool) := do
  let Mbits ← Cslib.BitString.sampleList (k * k)
  return (k, Mbits)

private noncomputable def sampleGLRaw (k fuel : ℕ) : ProbComp (Option (ℕ × List Bool)) :=
  OracleComp.retry (fun p => isFullRankBits p.1 p.1 p.2) (sampleGLAttempt k) fuel

/-- Strict-PPT uniform `GL_k(𝔽₂)` sampler: runs `fuel` independent full-rank attempts and falls
back to the identity matrix bits `permMatBits k (List.range k)` if all attempts fail. -/
noncomputable def sampleGLBits (k fuel : ℕ) : ProbComp (List Bool) :=
  (fun o => o.elim (permMatBits k (List.range k)) Prod.snd) <$> sampleGLRaw k fuel

private noncomputable def sampleGLOpt (k : ℕ) : ProbComp (Option (List Bool)) := do
  let Mbits ← Cslib.BitString.sampleList (k * k)
  return if isFullRankBits k k Mbits then some Mbits else none

private theorem eval_sampleGLRaw_eq (k fuel : ℕ) :
    ProbComp.eval ((Option.map Prod.snd) <$> sampleGLRaw k fuel) =
      ProbComp.eval (Option.join <$>
        OracleComp.retry (fun o : Option (List Bool) => o.isSome = true) (sampleGLOpt k) fuel) := by
  rw [sampleGLRaw, sampleGLAttempt]
  induction fuel with
  | zero => simp [OracleComp.retry]
  | succ fuel ih =>
    simp only [OracleComp.retry_succ, sampleGLOpt, map_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, bind_assoc]
    congr 1; funext Mbits
    by_cases hfull : isFullRankBits k k Mbits = true
    · simp [hfull]
    · simp only [hfull, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
      simpa [sampleGLOpt, ProbComp.eval_map] using ih

private theorem sampleGLBits_eval_eq (k fuel : ℕ) :
    ProbComp.eval (sampleGLBits k fuel) =
      (ProbComp.eval (retrySome (sampleGLOpt k) fuel)).map
        (Option.elim · (permMatBits k (List.range k)) id) := by
  have hfun : (fun o : Option (ℕ × List Bool) => o.elim (permMatBits k (List.range k)) Prod.snd) =
      (fun o : Option (List Bool) => o.elim (permMatBits k (List.range k)) id) ∘
        Option.map Prod.snd := by
    funext o; cases o <;> rfl
  rw [sampleGLBits, ProbComp.eval_map, hfun, ← PMF.map_comp, ← ProbComp.eval_map,
    eval_sampleGLRaw_eq]
  rfl

/-- Every output of `sampleGLBits k fuel` has length `k * k` and is full rank (`IsUnit det`). -/
theorem mem_support_sampleGLBits {k fuel : ℕ} {Mbits : List Bool}
    (hM : Mbits ∈ (ProbComp.eval (sampleGLBits k fuel)).support) :
    Mbits.length = k * k ∧ isFullRankBits k k Mbits = true ∧
      IsUnit (matFromBits k k Mbits).det := by
  rw [sampleGLBits_eval_eq, PMF.mem_support_map_iff] at hM
  obtain ⟨o, ho, rfl⟩ := hM
  cases o with
  | none =>
    simp only [Option.elim_none]
    have hperm : matFromBits k k (permMatBits k (List.range k)) = 1 := by
      rw [← permOfEquiv_one k, matFromBits_permMatBits]; simp
    have hdet : IsUnit (matFromBits k k (permMatBits k (List.range k))).det := by
      rw [hperm, Matrix.det_one]; exact isUnit_one
    exact ⟨by simp, (isFullRankBits_square_iff_isUnit_det k _).mpr hdet, hdet⟩
  | some b =>
    simp only [Option.elim_some, id_eq]
    have hatt := mem_support_eval_retrySome ho
    dsimp only [sampleGLOpt] at hatt
    supp_cases hatt with ⟨bits, hsupp, hite⟩
    split_ifs at hite with hfull
    · cases hite
      rw [Cslib.BitString.eval_sampleList] at hsupp
      have hlen : b.length = k * k := by
        rw [Cslib.BitString.uniformList, PMF.mem_support_map_iff] at hsupp
        obtain ⟨f, _, hfeq⟩ := hsupp
        rw [← hfeq, List.length_ofFn]
      exact ⟨hlen, hfull, (isFullRankBits_square_iff_isUnit_det k b).mp hfull⟩

private theorem map_sampleGLOpt_eq (k : ℕ) :
    (ProbComp.eval (sampleGLOpt k)).map (Option.map (matFromBits k k)) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).map
        (fun A => if A.det = 1 then some A else none) := by
  rw [← eval_sampleList_map_matFromBits k, PMF.map_comp]
  simp only [sampleGLOpt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  congr 1
  funext Mbits
  dsimp only [Function.comp_apply]
  by_cases hfull : isFullRankBits k k Mbits = true
  · have hdet : (matFromBits k k Mbits).det = 1 := by
      simpa using (isFullRankBits_square_iff_isUnit_det k Mbits).mp hfull
    simp [hfull, hdet]
  · have hdet : (matFromBits k k Mbits).det ≠ 1 := by
      simpa using mt (isFullRankBits_square_iff_isUnit_det k Mbits).mpr hfull
    simp [hfull, hdet]

private theorem eval_sampleGLOpt_none_le (k : ℕ) :
    ProbComp.eval (sampleGLOpt k) none ≤ (3 / 4 : ℝ≥0∞) := by
  have hnone : ProbComp.eval (sampleGLOpt k) none =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).toOuterMeasure
        {A | ¬ IsUnit A.det} := by
    have hmap := congrFun (congrArg DFunLike.coe (map_sampleGLOpt_eq k)) none
    rw [PMF.map_apply, PMF.map_apply,
      tsum_eq_single none (fun o ho => by cases o <;> simp at ho ⊢)] at hmap
    simp only [Option.map_none, ↓reduceIte] at hmap
    rw [hmap, PMF.toOuterMeasure_apply]
    refine tsum_congr fun A => ?_
    by_cases hA : A.det = 1 <;> simp [hA]
  have hreal : Cslib.Probability.PMF.singularMatrixProb (ZMod 2) k ≤ 3 / 4 := by
    linarith [Cslib.Probability.PMF.quarter_le_one_sub_singularMatrixProb (ZMod 2) k]
  rw [hnone, ← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq <| by
    rw [show (3 / 4 : ℝ) = ((3 / 4 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    norm_num

private theorem totalConditionedSome_sampleGLOpt (k : ℕ) :
    (totalConditionedSome (sampleGLOpt k)).map
        (fun o => matFromBits k k (o.elim (permMatBits k (List.range k)) id)) =
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map Units.val := by
  let s : Set (Option (Matrix (Fin k) (Fin k) (ZMod 2))) := {o | o.isSome = true}
  let g : Matrix (Fin k) (Fin k) (ZMod 2) → Option (Matrix (Fin k) (Fin k) (ZMod 2)) :=
    fun A => if A.det = 1 then some A else none
  have h1 : some (1 : Matrix (Fin k) (Fin k) (ZMod 2)) ∈
      ((ProbComp.eval (sampleGLOpt k)).map (Option.map (matFromBits k k))).support :=
    (map_sampleGLOpt_eq k) ▸ (PMF.mem_support_map_iff ..).mpr
      ⟨1, Probability.PMF.mem_support_uniformOfFintype _, by simp⟩
  have hset1 : ({o : Option (List Bool) | o.isSome = true} : Set _) =
      Option.map (matFromBits k k) ⁻¹' s := Set.ext fun o => by cases o <;> simp [s]
  have hset2 : g ⁻¹' s = {A | A.det = 1} :=
    Set.ext fun A => by by_cases h : A.det = 1 <;> simp [s, g, h]
  have hgood' : ∃ o ∈ Option.map (matFromBits k k) ⁻¹' s,
      o ∈ (ProbComp.eval (sampleGLOpt k)).support := by
    obtain ⟨o₀, ho₀, h1o⟩ := (PMF.mem_support_map_iff ..).mp h1
    exact ⟨o₀, by cases o₀ <;> simp [s] at h1o ⊢, ho₀⟩
  have hfb : matFromBits k k (permMatBits k (List.range k)) = 1 := by
    rw [← permOfEquiv_one k, matFromBits_permMatBits]; simp
  have hfn : (fun o => matFromBits k k (o.elim (permMatBits k (List.range k)) id)) =
      (fun o => o.elim 1 id) ∘ Option.map (matFromBits k k) := funext fun o => by
    cases o <;> simp [hfb]
  rw [totalConditionedSome_of_exists _ (hset1.symm ▸ hgood'), conditionedSome, hfn, ← PMF.map_comp,
    show (ProbComp.eval (sampleGLOpt k)).filter {o | o.isSome = true} (hset1.symm ▸ hgood') =
      (ProbComp.eval (sampleGLOpt k)).filter (Option.map (matFromBits k k) ⁻¹' s) hgood' from by
      ext o; simp [PMF.filter_apply, hset1],
    ← Probability.PMF.filter_map _ (Option.map (matFromBits k k)) s ⟨some 1, by simp [s], h1⟩
      hgood']
  simp only [map_sampleGLOpt_eq k]
  rw [Probability.PMF.filter_map _ g s (h' := ⟨1, by simp [s, g],
    Probability.PMF.mem_support_uniformOfFintype _⟩)]
  have hden : (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).toOuterMeasure
      {A | A.det = 1} = (Fintype.card (GL (Fin k) (ZMod 2)) : ℝ≥0∞) *
        (Fintype.card (Matrix (Fin k) (Fin k) (ZMod 2)) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_uniformOfFintype, ← Finset.card_univ (α := GL (Fin k) (ZMod 2)),
      ← Finset.card_image_of_injective Finset.univ
        (fun (_ _ : GL (Fin k) (ZMod 2)) h => Units.ext h),
      show Finset.univ.image (Units.val : GL (Fin k) (ZMod 2) → _) =
          ({x | x ∈ ({A | A.det = 1} : Set _)} : Finset _) from Finset.ext fun A => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Set.mem_ofPred_eq, ← isUnit_iff_eq_one, ← Matrix.isUnit_iff_isUnit_det]; rfl]
  ext A
  rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_eq_single A fun B hBA => by
    by_cases hB : B.det = 1 <;> simp [g, hB, Ne.symm hBA, PMF.filter_apply, hset2]]
  by_cases hA : A.det = 1
  · let g₀ : GL (Fin k) (ZMod 2) :=
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_eq_one.mpr hA)).unit
    rw [tsum_eq_single g₀ fun u hu => by simp [show A ≠ u.val from fun h => hu (Units.ext h.symm)]]
    simp only [show g₀.val = A from rfl, ↓reduceIte, PMF.uniformOfFintype_apply,
      PMF.filter_apply, hset2, ← PMF.toOuterMeasure_apply, hden, Function.comp_apply, g, hA,
      Option.elim_some, id_eq, Set.indicator_of_mem (show A ∈ ({A | A.det = 1} : Set _) from hA)]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))), inv_inv, mul_left_comm,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  · have hne (u : GL (Fin k) (ZMod 2)) : A ≠ u.val := fun h =>
      hA (isUnit_iff_eq_one.mp (h ▸ (Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit))
    simp [PMF.filter_apply, hset2, hA, hne]

/-- **Exponential closeness of `sampleGLBits` to uniform `GL_k(𝔽₂)`:** for every `k` and `fuel`,
`sampleGLBits k fuel` is within statistical distance `(3 / 4) ^ fuel` of `GL (Fin k) (ZMod 2)`. -/
theorem closeTo_sampleGLBits_uniform (k fuel : ℕ) :
    CloseTo ((ProbComp.eval (sampleGLBits k fuel)).map (matFromBits k k))
      ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map Units.val)
      ((3 / 4 : ℝ≥0∞) ^ fuel) := by
  have hclose := (closeTo_retrySome_totalConditionedSome (sampleGLOpt k) fuel
    (eval_sampleGLOpt_none_le k)).map
    (fun o => matFromBits k k (o.elim (permMatBits k (List.range k)) id))
  rw [totalConditionedSome_sampleGLOpt] at hclose
  simpa only [sampleGLBits_eval_eq, PMF.map_comp, Function.comp_def] using hclose

/-- Four retries per bit of security reduce the failure error below `2⁻κ`:
`(3 / 4) ^ (4 * κ) ≤ (2⁻¹) ^ κ`. -/
theorem three_quarters_pow_four_mul_le_inv_two_pow (κ : ℕ) :
    ((3 / 4 : ℝ≥0∞) ^ (4 * κ)) ≤ (2⁻¹ : ℝ≥0∞) ^ κ := by
  rw [pow_mul]
  have hbase : (3 / 4 : ℝ≥0∞) ^ 4 ≤ 2⁻¹ := by
    rw [show (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_pow, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by norm_num]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  exact pow_le_pow_left hbase κ

/-- **Strict-PPT certificate for `sampleGLBits`:** for polynomial-time unary `(k, fuel)`,
`sampleGLBits (k a) (fuel a)` is uniformly `IsPPTOn`. -/
@[fun_prop]
theorem isPPTOn_sampleGLBits {α : Type} {input : α ↪ List Bool} {k fuel : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input encBits (fun a => sampleGLBits (k a) (fuel a)) := by
  have hatt : IsPPTOn input (encProd encUnary encBits) (fun a => sampleGLAttempt (k a)) := by
    unfold sampleGLAttempt
    realize_ppt
  have hgood : ComputableInPolyTime (fun p : ℕ × List Bool => isFullRankBits p.1 p.1 p.2)
      (encProd encUnary encBits) encBool := by fun_prop
  have hraw : IsPPTOn input (encSilentOption (encProd encUnary encBits))
      (fun a => sampleGLRaw (k a) (fuel a)) :=
    hatt.retry hgood hfuel
  let dec : α → Option (ℕ × List Bool) → List Bool := fun a o =>
    (o.getD (k a, permMatBits (k a) (List.range (k a)))).2
  have hget : ComputableInPolyTime
      (fun pair : α × Option (ℕ × List Bool) => dec pair.1 pair.2)
      (encProd input (encSilentOption (encProd encUnary encBits))) encBits := by
    dsimp only [dec]
    realize_ppt
  refine (hraw.map_with (f := dec) hget).congr fun a => ?_
  simp only [sampleGLBits, dec]
  congr 2; funext o; cases o <;> rfl

end GLBits

/-! ### 2. Uniform `Sₙ` permutation list sampling (`samplePermList`) -/

section PermBits

/-- Decode a list of natural numbers as a permutation in `Equiv.Perm (Fin n)` via
`permOfEquiv`, falling back to `1` if `l` is not a valid `permOfEquiv` image. -/
noncomputable def permFromList (n : ℕ) (l : List ℕ) : Equiv.Perm (Fin n) :=
  letI := Classical.propDecidable
  Function.extend (permOfEquiv (n := n)) id (fun _ => 1) l

@[simp] theorem permFromList_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permFromList n (permOfEquiv π) = π := by
  classical
  exact (permOfEquiv_injective n).extend_apply id (fun _ => 1) π

private noncomputable def fyLoopStep (n : ℕ) (st : ℕ × List ℕ) : ProbComp (ℕ × List ℕ) :=
  if st.1 < n then fyBatch n st.1 st.2 else pure st

private noncomputable def samplePermState (n fuel : ℕ) : ProbComp (ℕ × List ℕ) :=
  OracleComp.iterate fuel (fyLoopStep n) (0, List.range n)

/-- Strict-PPT uniform permutation-list sampler in `List ℕ`. -/
noncomputable def samplePermList (n fuel : ℕ) : ProbComp (List ℕ) :=
  Prod.snd <$> samplePermState n fuel

private theorem fyLoopStep_support {n : ℕ} {i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  intro st' hst'
  unfold fyLoopStep at hst'
  split_ifs at hst'
  · exact fyBatch_support hi π st' hst'
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst'
    exact ⟨i, π, hi, hst'⟩

private theorem samplePermState_support (n fuel : ℕ) :
    ∀ st' ∈ (ProbComp.eval (samplePermState n fuel)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  have hgen : ∀ (k i : ℕ) (π : Equiv.Perm (Fin n)), i ≤ n →
      ∀ st' ∈ (ProbComp.eval (OracleComp.iterate k (fyLoopStep n) (i, permOfEquiv π))).support,
        ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
    intro k
    induction k with
    | zero =>
      intro i π hi st' hst'
      simp only [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst'
      exact ⟨i, π, hi, hst'⟩
    | succ k ih =>
      intro i π hi st' hst'
      rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst'
      rcases hst' with ⟨mid, hmid, hst'⟩
      obtain ⟨j, σ, hj, rfl⟩ := fyLoopStep_support hi π mid hmid
      exact ih j σ hj st' hst'
  rw [samplePermState, ← permOfEquiv_one n]
  exact hgen fuel 0 1 (Nat.zero_le n)

/-- Every supported output list of `samplePermList n fuel` represents an `Equiv.Perm (Fin n)`. -/
theorem mem_support_samplePermList {n fuel : ℕ} {perm : List ℕ}
    (hp : perm ∈ (ProbComp.eval (samplePermList n fuel)).support) :
    ∃ π : Equiv.Perm (Fin n), perm = permOfEquiv π := by
  rw [samplePermList, ProbComp.eval_map, PMF.mem_support_map_iff] at hp
  obtain ⟨st, hst, rfl⟩ := hp
  obtain ⟨_, π, _, rfl⟩ := samplePermState_support n fuel st hst
  exact ⟨π, rfl⟩

private theorem eval_fyLoopStep_bind_harmonic {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n))
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).bind target = fisherYatesTarget n i π := by
  unfold fyLoopStep
  dsimp only
  split_ifs with hlt
  · exact fyBatch_harmonic hi π target htarget
  · have heq : i = n := by omega
    subst heq
    simpa [ProbComp.eval_pure, PMF.pure_bind] using htarget i π hi

private theorem eval_samplePermState_bind_harmonic (n fuel : ℕ)
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (ProbComp.eval (samplePermState n fuel)).bind target =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  have hgen : ∀ (k i : ℕ) (π : Equiv.Perm (Fin n)), i ≤ n →
      (ProbComp.eval (OracleComp.iterate k (fyLoopStep n) (i, permOfEquiv π))).bind target =
        fisherYatesTarget n i π := by
    intro k
    induction k with
    | zero =>
      intro i π hi
      simpa [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.pure_bind] using htarget i π hi
    | succ k ih =>
      intro i π hi
      rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.bind_bind]
      have hsub : (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).bind
          (fun mid => (ProbComp.eval (OracleComp.iterate k (fyLoopStep n) mid)).bind target) =
          (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).bind target := by
        ext x
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun mid => ?_
        by_cases hmid : mid ∈ (ProbComp.eval (fyLoopStep n (i, permOfEquiv π))).support
        · obtain ⟨j, σ, hj, rfl⟩ := fyLoopStep_support hi π mid hmid
          rw [ih j σ hj, htarget j σ hj]
        · have hz := (PMF.apply_eq_zero_iff _ mid).mpr hmid
          simp [hz]
      rw [hsub, eval_fyLoopStep_bind_harmonic hi π target htarget]
  rw [samplePermState, ← permOfEquiv_one n]
  exact (hgen fuel 0 1 (Nat.zero_le n)).trans (fisherYatesTarget_zero n)

private theorem toOuterMeasure_samplePermState_lt_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n} ≤
      (2⁻¹ : ℝ≥0∞) ^ fuel := by
  have hgen : ∀ (k : ℕ) (st : ℕ × List ℕ),
      (ProbComp.eval (OracleComp.iterate k (fyLoopStep n) st)).toOuterMeasure {p | p.1 < n} ≤
        if st.1 < n then (2⁻¹ : ℝ≥0∞) ^ k else 0 := by
    intro k
    induction k with
    | zero =>
      intro st
      simp only [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
        Set.mem_ofPred_eq, pow_zero]
      split_ifs <;> simp
    | succ k ih =>
      intro st
      rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind]
      by_cases hlt : st.1 < n
      · have hs : fyLoopStep n st = fyBatch n st.1 st.2 := by simp [fyLoopStep, hlt]
        rw [hs]
        simp only [hlt, ↓reduceIte, PMF.toOuterMeasure_bind_apply]
        calc
          ∑' mid, ProbComp.eval (fyBatch n st.1 st.2) mid *
              (ProbComp.eval (OracleComp.iterate k (fyLoopStep n) mid)).toOuterMeasure
                {p | p.1 < n}
            ≤ ∑' mid, ProbComp.eval (fyBatch n st.1 st.2) mid *
                (if mid.1 < n then (2⁻¹ : ℝ≥0∞) ^ k else 0) := by
              refine tsum_le_tsum fun mid => ?_
              exact mul_le_mul_of_nonneg_left (ih mid) zero_le
          _ = (ProbComp.eval (fyBatch n st.1 st.2)).toOuterMeasure {p | p.1 < n} *
                (2⁻¹ : ℝ≥0∞) ^ k := by
              rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
              refine tsum_congr fun mid => ?_
              by_cases hm : mid.1 < n <;> simp [hm]
          _ ≤ 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ k :=
              mul_le_mul_of_nonneg_right (fyBatch_retry_le_half n st.1 st.2) zero_le
          _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by rw [pow_succ']
      · have hs : fyLoopStep n st = pure st := by simp [fyLoopStep, hlt]
        rw [hs, ProbComp.eval_pure, PMF.pure_bind]
        simpa [hlt] using ih st
  exact (hgen fuel (0, List.range n)).trans (by split_ifs <;> simp)

/-- **Exponential closeness of `samplePermList` to uniform `Sₙ`:** for every `n` and `fuel`,
`(samplePermList n fuel).map (permFromList n)` is within statistical distance `(2⁻¹) ^ fuel` of
`PMF.uniformOfFintype (Equiv.Perm (Fin n))`. -/
theorem closeTo_samplePermList_uniform (n fuel : ℕ) :
    CloseTo ((ProbComp.eval (samplePermList n fuel)).map (permFromList n))
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ((2⁻¹ : ℝ≥0∞) ^ fuel) := by
  let target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)) := fun st =>
    if st.1 ≤ n then fisherYatesTarget n st.1 (permFromList n st.2) else PMF.pure 1
  have htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ := by
    intro j σ hj
    simp [target, hj, permFromList_permOfEquiv]
  have huni := eval_samplePermState_bind_harmonic n fuel target htarget
  rw [← huni, samplePermList, ProbComp.eval_map, PMF.map_comp, ← PMF.bind_pure_comp]
  have hclose : CloseTo
      ((ProbComp.eval (samplePermState n fuel)).bind fun st => PMF.pure (permFromList n st.2))
      ((ProbComp.eval (samplePermState n fuel)).bind target)
      ((ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n}) := by
    intro event
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    calc
      ∑' st, ProbComp.eval (samplePermState n fuel) st *
          (PMF.pure (permFromList n st.2)).toOuterMeasure event
        ≤ ∑' st, (ProbComp.eval (samplePermState n fuel) st * (target st).toOuterMeasure event +
            {p : ℕ × List ℕ | p.1 < n}.indicator (ProbComp.eval (samplePermState n fuel)) st) := by
          refine tsum_le_tsum fun st => ?_
          by_cases hst : st ∈ (ProbComp.eval (samplePermState n fuel)).support
          · obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
            by_cases hlt : i < n
            · simp only [Set.indicator_of_mem (show (i, permOfEquiv π) ∈ {p : ℕ × List ℕ | p.1 < n}
                from hlt)]
              exact le_add_of_nonneg_of_le (mul_nonneg zero_le zero_le)
                (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one _ _))
            · have hi_eq : i = n := Nat.le_antisymm hi (Nat.le_of_not_lt hlt)
              subst hi_eq
              rw [htarget i π le_rfl, fisherYatesTarget_of_ge le_rfl π, permFromList_permOfEquiv]
              exact le_self_add
          · have hzero : ProbComp.eval (samplePermState n fuel) st = 0 :=
              (PMF.apply_eq_zero_iff _ st).mpr hst
            simp [hzero]
      _ ≤ ∑' st, ProbComp.eval (samplePermState n fuel) st * (target st).toOuterMeasure event +
            (ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n} := by
          rw [tsum_add, PMF.toOuterMeasure_apply]
  exact hclose.mono (toOuterMeasure_samplePermState_lt_le n fuel)

private theorem isPPTOn_fyLoopStep :
    IsPPTOn (encProd encUnary (encProd encUnary encPermList)) (encProd encUnary encPermList)
      (fun q : ℕ × (ℕ × List ℕ) => fyLoopStep q.1 q.2) := by
  have hbatch : IsPPTOn (encProd encUnary (encProd encUnary encPermList))
      (encProd encUnary encPermList) (fun q : ℕ × (ℕ × List ℕ) => fyBatch q.1 q.2.1 q.2.2) :=
    isPPTOn_fyBatch
  unfold fyLoopStep
  realize_ppt

/-- **Strict-PPT certificate for `samplePermList`:** for polynomial-time unary `(n, fuel)`,
`samplePermList (n a) (fuel a)` is uniformly `IsPPTOn`. -/
@[fun_prop]
theorem isPPTOn_samplePermList {α : Type} {input : α ↪ List Bool} {n fuel : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input encPermList (fun a => samplePermList (n a) (fuel a)) := by
  obtain ⟨c, d, hc⟩ := hn.isPPTOn.length_le
  have hn_le : ∀ a, n a ≤ c * ((input a).length + 1) ^ d := fun a => by
    have hmem : n a ∈ (ProbComp.eval (pure (n a))).support := by simp
    simpa [encUnary_apply] using hc a (n a) hmem
  have hinit : ComputableInPolyTime (fun a => (0, List.range (n a))) input
      (encProd encUnary encPermList) := by
    realize_ppt
  have harg : ComputableInPolyTime (fun pair : α × (ℕ × List ℕ) => (n pair.1, pair.2))
      (encProd input (encProd encUnary encPermList))
      (encProd encUnary (encProd encUnary encPermList)) := by
    realize_ppt
  have hstep : IsPPTOn (encProd input (encProd encUnary encPermList))
      (encProd encUnary encPermList)
      (fun pair : α × (ℕ × List ℕ) => fyLoopStep (n pair.1) pair.2) :=
    isPPTOn_fyLoopStep.preprocess harg
  let inv : α → ℕ → ℕ × List ℕ → Prop := fun a _ st =>
    ∃ i ≤ n a, ∃ π : Equiv.Perm (Fin (n a)), st = (i, permOfEquiv π)
  let bound : α → ℕ := fun a =>
    let m := c * ((input a).length + 1) ^ d
    2 * m + 2 + m * (2 * m + 1)
  have hpoly : PolyBounded (fun a => (input a).length) bound := by
    dsimp only [bound]
    growth_poly
  have hloop := IsPPTOn.iterateWith_spec (input := input)
    (stateEncoding := encProd encUnary encPermList)
    (step := fun a => fyLoopStep (n a)) hfuel hinit hstep inv
    (fun a => ⟨0, Nat.zero_le _, 1, by simp [permOfEquiv_one]⟩)
    (fun a _ st _ ⟨i, hi, π, hst⟩ next hnext => by
      subst hst
      simpa [inv] using fyLoopStep_support hi π next hnext)
    hpoly
    (fun a _ st _ ⟨i, hi, π, hst⟩ => by
      subst hst
      have hm := hn_le a
      have hlist : (encPermList (permOfEquiv π)).length ≤
          n a * (2 * n a + 1) := by
        rw [length_encList]
        have hsum : ((permOfEquiv π).map fun x => 2 * (encUnary x).length + 1).sum ≤
            ((permOfEquiv π).map fun _ => 2 * n a + 1).sum := by
          refine List.sum_le_sum fun x hx => ?_
          rcases List.mem_ofFn.mp hx with ⟨u, rfl⟩
          enc_len
        refine hsum.trans_eq ?_
        simp
      have hprod : (encProd encUnary encPermList (i, permOfEquiv π)).length =
          2 * i + 1 + (encPermList (permOfEquiv π)).length := by
        simp [encProd_apply, length_delimit, encUnary_apply]
      have hmul : n a * (2 * n a + 1) ≤
          (c * ((input a).length + 1) ^ d) * (2 * (c * ((input a).length + 1) ^ d) + 1) :=
        Nat.mul_le_mul hm (by omega)
      calc
        (encProd encUnary encPermList (i, permOfEquiv π)).length
          = 2 * i + 1 + (encPermList (permOfEquiv π)).length := hprod
        _ ≤ 2 * (c * ((input a).length + 1) ^ d) + 2 + n a * (2 * n a + 1) :=
            Nat.add_le_add (by have := hi.trans hm; omega) hlist
        _ ≤ bound a := by
            dsimp only [bound]
            exact Nat.add_le_add_left hmul _)
  exact hloop.1.map (ComputableInPolyTime.snd encUnary encPermList)

end PermBits

/-! ### 3. Weight-`t` error vector sampling (`sampleSubsetProgram`) -/

section WeightBits

/-- Convert a subset `S : Finset (Fin n)` to its indicator vector in `Fin n → ZMod 2`. -/
private def vecOfSupport (n : ℕ) (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem hammingNorm_vecOfSupport {n : ℕ} (S : Finset (Fin n)) :
    hammingNorm (vecOfSupport n S) = S.card := by
  simp only [hammingNorm, vecOfSupport, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not]
  rw [Finset.card_filter]
  simp

private theorem vecOfSupport_supportOfList (n : ℕ) (w : List Bool) :
    vecOfSupport n (Cslib.BitString.supportOfList n w) = Cslib.BitString.bitsToZMod n w := by
  ext i
  simp only [vecOfSupport, Cslib.BitString.mem_supportOfList, Cslib.BitString.bitsToZMod]
  cases w.getD i.val false <;>
    simp [Cslib.BitString.bitEquiv_symm_false, Cslib.BitString.bitEquiv_symm_true]

/-- Every output of `sampleSubsetProgram n t width` (for `t ≤ n`) has length `n`, bit weight
`t`, and decodes to a vector of Hamming weight `t`. -/
theorem mem_support_sampleSubsetProgram_bits {n t width : ℕ} (ht : t ≤ n) {w : List Bool}
    (hw : w ∈ (ProbComp.eval (sampleSubsetProgram n t width)).support) :
    w.length = n ∧ w.count true = t ∧ hammingNorm (Cslib.BitString.bitsToZMod n w) = t := by
  obtain ⟨hlen, hcnt⟩ := mem_support_sampleSubsetProgram ht hw
  refine ⟨hlen, hcnt, ?_⟩
  rw [← vecOfSupport_supportOfList, hammingNorm_vecOfSupport,
    Cslib.BitString.card_supportOfList_of_length hlen, hcnt]

/-- Exact uniform distribution on weight-`t` vectors in `Fin n → ZMod 2`. -/
noncomputable def uniformWeightVecPMF (n t : ℕ) (ht : t ≤ n) : PMF (Fin n → ZMod 2) :=
  (@PMF.uniformOfFintype {S : Finset (Fin n) // S.card = t} _
    ⟨(Cslib.BitString.subsetEquiv n t).symm ⟨0, Nat.choose_pos ht⟩⟩).map
    (fun S => vecOfSupport n S.val)

theorem hammingNorm_eq_of_mem_uniformWeightVecPMF {n t : ℕ} (ht : t ≤ n) {e : Fin n → ZMod 2}
    (he : e ∈ (uniformWeightVecPMF n t ht).support) : hammingNorm e = t := by
  rw [uniformWeightVecPMF, PMF.mem_support_map_iff] at he
  obtain ⟨S, _, rfl⟩ := he
  simpa [hammingNorm_vecOfSupport] using S.property

/-- **Statistical distance bound for `sampleSubsetProgram`:** mapped to `Fin n → ZMod 2`,
`sampleSubsetProgram n t width` is within `ENNReal.ofReal ((n.choose t : ℝ) / 2 ^ width)` of
`uniformWeightVecPMF n t ht`. -/
theorem closeTo_sampleSubsetProgram_uniform {n t width : ℕ} (ht : t ≤ n) :
    CloseTo ((ProbComp.eval (sampleSubsetProgram n t width)).map (Cslib.BitString.bitsToZMod n))
      (uniformWeightVecPMF n t ht)
      (ENNReal.ofReal ((n.choose t : ℝ) / (2 : ℝ) ^ width)) := by
  have hdist := closeTo_of_dist_le_ofReal (dist_eval_sampleSubsetProgram_le (width := width) ht)
  have hmap := hdist.map (vecOfSupport n)
  simpa only [uniformWeightVecPMF, PMF.map_comp, Function.comp_def,
    vecOfSupport_supportOfList] using hmap

/-- Choosing `width := n + κ` makes `(n.choose t : ℝ) / 2 ^ (n + κ) ≤ (2⁻¹) ^ κ`. -/
theorem choose_div_two_pow_add_le (n t κ : ℕ) :
    (n.choose t : ℝ) / (2 : ℝ) ^ (n + κ) ≤ (2⁻¹ : ℝ) ^ κ := by
  have hle_nat : n.choose t ≤ 2 ^ n := by
    calc n.choose t ≤ ∑ k ∈ Finset.range (n + 1), n.choose k := by
          by_cases ht : t ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
          · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]
      _ = 2 ^ n := Nat.sum_range_choose n
  have hle : (n.choose t : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle_nat
  rw [pow_add, inv_pow, ← one_div]
  calc
    (n.choose t : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ κ)
      ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ n * (2 : ℝ) ^ κ) := by gcongr
    _ = 1 / (2 : ℝ) ^ κ := by
        rw [div_mul_eq_div_div, div_self (pow_ne_zero n (by norm_num))]

end WeightBits

end Cslib.Crypto.Protocols.McEliece
