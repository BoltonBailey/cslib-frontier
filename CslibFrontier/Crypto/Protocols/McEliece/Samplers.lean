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
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.NonsingularMatrix
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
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
  rw [isFullRankBits_eq_true_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]

private def equivBitMatrix (k : ℕ) :
    Cslib.BitString (k * k) ≃ Matrix (Fin k) (Fin k) (ZMod 2) where
  toFun f := matFromBits k k (List.ofFn f)
  invFun A := Cslib.BitString.ofList (k * k) (matToBits A)
  left_inv f := by dsimp; rw [matToBits_matFromBits (by simp), Cslib.BitString.ofList_ofFn]
  right_inv A := by dsimp; rw [Cslib.BitString.ofFn_ofList (by simp), matFromBits_matToBits]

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

private theorem sampleGLBits_eval_eq (k fuel : ℕ) :
    ProbComp.eval (sampleGLBits k fuel) =
      (ProbComp.eval (retrySome (sampleGLOpt k) fuel)).map
        (Option.elim · (permMatBits k (List.range k)) id) := by
  induction fuel with
  | zero => simp [sampleGLBits, sampleGLRaw, retrySome]
  | succ fuel ih =>
    simp only [sampleGLBits, sampleGLRaw, sampleGLAttempt, retrySome, sampleGLOpt,
      OracleComp.retry_succ, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def] at ih ⊢
    congr 1 with Mbits : 1
    by_cases hfull : isFullRankBits k k Mbits = true
    · simp [hfull]
    · simpa [hfull] using ih

/-- Every output of `sampleGLBits k fuel` has length `k * k` and is full rank (`IsUnit det`). -/
theorem mem_support_sampleGLBits {k fuel : ℕ} {Mbits : List Bool}
    (hM : Mbits ∈ (ProbComp.eval (sampleGLBits k fuel)).support) :
    Mbits.length = k * k ∧ isFullRankBits k k Mbits = true ∧
      IsUnit (matFromBits k k Mbits).det := by
  rw [sampleGLBits_eval_eq, PMF.mem_support_map_iff] at hM
  obtain ⟨_ | b, ho, rfl⟩ := hM
  · have hdet : IsUnit (matFromBits k k (permMatBits k (List.range k))).det := by
      simp [← permOfEquiv_one k, matFromBits_permMatBits]
    exact ⟨by simp, (isFullRankBits_square_iff_isUnit_det k _).mpr hdet, hdet⟩
  · have hatt := mem_support_eval_retrySome ho
    supp_cases hatt [sampleGLOpt] with ⟨bits, hsupp, hite⟩
    split_ifs at hite with hfull
    cases hite
    exact ⟨Cslib.BitString.length_of_mem_support_uniformList
        (Cslib.BitString.eval_sampleList (k * k) ▸ hsupp),
      hfull, (isFullRankBits_square_iff_isUnit_det k b).mp hfull⟩

private theorem eval_sampleGLOpt_eq (k : ℕ) :
    ProbComp.eval (sampleGLOpt k) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).map
        (fun A => if A.det = 1 then some (matToBits A) else none) := by
  rw [← PMF.uniformOfFintype_map_equiv (equivBitMatrix k), PMF.map_comp, ← PMF.bind_pure_comp]
  simp only [sampleGLOpt, Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map]
  congr 1 with f : 1
  simp [equivBitMatrix, isFullRankBits_square_iff_isUnit_det, matToBits_matFromBits]

private theorem eval_sampleGLOpt_none_le (k : ℕ) :
    ProbComp.eval (sampleGLOpt k) none ≤ (3 / 4 : ℝ≥0∞) := by
  rw [eval_sampleGLOpt_eq, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    show (fun A : Matrix (Fin k) (Fin k) (ZMod 2) =>
        if A.det = 1 then some (matToBits A) else none) ⁻¹' {none} = {A | ¬ IsUnit A.det} from
      Set.ext fun A => by by_cases hA : A.det = 1 <;> simp [hA]]
  ennreal_to_real
  change Cslib.Probability.PMF.singularMatrixProb (ZMod 2) k ≤ 3 / 4
  linarith [Cslib.Probability.PMF.quarter_le_one_sub_singularMatrixProb (ZMod 2) k]

private theorem totalConditionedSome_sampleGLOpt (k : ℕ) :
    (totalConditionedSome (sampleGLOpt k)).map
        (fun o => matFromBits k k (o.elim (permMatBits k (List.range k)) id)) =
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map Units.val := by
  let ψ (A : Matrix (Fin k) (Fin k) (ZMod 2)) := if A.det = 1 then some (matToBits A) else none
  let E : Finset (Matrix (Fin k) (Fin k) (ZMod 2)) := Finset.univ.filter fun A => A.det = 1
  have h1 : ∃ A ∈ ψ ⁻¹' {o | o.isSome = true},
      A ∈ (PMF.uniformOfFintype (Matrix (Fin k) (Fin k) (ZMod 2))).support :=
    ⟨1, by simp [ψ], Probability.PMF.mem_support_uniformOfFintype _⟩
  rw [totalConditionedSome_of_exists _ ⟨ψ 1, by simp [ψ], eval_sampleGLOpt_eq k ▸
      (PMF.mem_support_map_iff ..).mpr ⟨1, Probability.PMF.mem_support_uniformOfFintype _, rfl⟩⟩,
    conditionedSome]
  simp only [eval_sampleGLOpt_eq k]
  rw [Probability.PMF.filter_map _ ψ _ (h' := h1), PMF.map_comp, ← PMF.bind_pure_comp,
    Probability.PMF.bind_congr_on_support _ _ PMF.pure fun A hA => by
      by_cases h : A.det = 1 <;> simp_all [ψ],
    PMF.bind_pure]
  refine (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (E := E) ⟨1, by simp [E]⟩
    (c := (PMF.uniformOfFintype _).filter (ψ ⁻¹' {o | o.isSome = true}) h1 1) fun A => by
      by_cases hA : A.det = 1 <;> simp [PMF.filter_apply, E, ψ, hA]).trans
    (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (E := E) ⟨1, by simp [E]⟩
      (c := (Fintype.card (GL (Fin k) (ZMod 2)) : ℝ≥0∞)⁻¹) fun A => ?_).symm
  by_cases hA : A.det = 1
  · let hu := ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_eq_one.mpr hA)).unit
    rw [PMF.map_apply, tsum_eq_single hu fun v hv => by
      simp only [show A ≠ v.val from fun h => hv (Units.ext h.symm), ↓reduceIte]]
    simp [E, hA, hu]
  · have hne : ∀ u : GL (Fin k) (ZMod 2), A ≠ u.val := fun u h =>
      hA (h ▸ isUnit_iff_eq_one.mp ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit))
    simp [E, hA, PMF.map_apply, hne]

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
  gcongr
  ennreal_to_real
  norm_num

/-- **Strict-PPT certificate for `sampleGLBits`:** for polynomial-time unary `(k, fuel)`,
`sampleGLBits (k a) (fuel a)` is uniformly `IsPPTOn`. -/
@[fun_prop]
theorem isPPTOn_sampleGLBits {α : Type} {input : α ↪ List Bool} {k fuel : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input encBits (fun a => sampleGLBits (k a) (fuel a)) := by
  exact (((by realize_ppt [sampleGLAttempt] :
      IsPPTOn input (encProd encUnary encBits) (fun a => sampleGLAttempt (k a))).retry
      (good := fun p => isFullRankBits p.1 p.1 p.2) (by fun_prop) hfuel).map_with
      (f := fun a o => (o.getD (k a, permMatBits (k a) (List.range (k a)))).2)
      (by realize_ppt)).congr fun a =>
    congrArg (fun f => ProbComp.eval (f <$> sampleGLRaw (k a) (fuel a)))
      (funext fun o : Option (ℕ × List Bool) => by cases o <;> rfl)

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
  · exact ⟨i, π, hi, by simpa using hst'⟩

private theorem samplePermState_support (n fuel : ℕ) :
    ∀ st' ∈ (ProbComp.eval (samplePermState n fuel)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') :=
  ProbComp.iterate_invariant fuel (fyLoopStep n) (0, List.range n)
    (fun _ st => ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st = (i', permOfEquiv π'))
    ⟨0, 1, Nat.zero_le n, by rw [permOfEquiv_one]⟩
    fun _ _ _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext)

/-- Every supported output list of `samplePermList n fuel` represents an `Equiv.Perm (Fin n)`. -/
theorem mem_support_samplePermList {n fuel : ℕ} {perm : List ℕ}
    (hp : perm ∈ (ProbComp.eval (samplePermList n fuel)).support) :
    ∃ π : Equiv.Perm (Fin n), perm = permOfEquiv π := by
  obtain ⟨st, hst, rfl⟩ := (PMF.mem_support_map_iff ..).mp (ProbComp.eval_map .. ▸ hp)
  obtain ⟨_, π, _, rfl⟩ := samplePermState_support n fuel st hst
  exact ⟨π, rfl⟩

private theorem toOuterMeasure_samplePermState_lt_le (n fuel : ℕ) :
    (ProbComp.eval (samplePermState n fuel)).toOuterMeasure {p | p.1 < n} ≤
      (2⁻¹ : ℝ≥0∞) ^ fuel := by
  induction fuel with
  | zero => simpa using Probability.PMF.toOuterMeasure_le_one _ _
  | succ fuel ih =>
    rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, pow_succ]
    refine Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
      (ProbComp.eval (samplePermState n fuel)) (fun st => ProbComp.eval (fyLoopStep n st))
      {p | p.1 < n} {p | p.1 < n} ih
      (fun st _ hlt => by
        simpa [fyLoopStep, show st.1 < n from hlt] using fyBatch_retry_le_half n st.1 st.2)
      (fun st _ hge => by
        simp [fyLoopStep, show ¬ st.1 < n from hge, PMF.toOuterMeasure_pure_apply])

/-- **Exponential closeness of `samplePermList` to uniform `Sₙ`:** for every `n` and `fuel`,
`(samplePermList n fuel).map (permFromList n)` is within statistical distance `(2⁻¹) ^ fuel` of
`PMF.uniformOfFintype (Equiv.Perm (Fin n))`. -/
theorem closeTo_samplePermList_uniform (n fuel : ℕ) :
    CloseTo ((ProbComp.eval (samplePermList n fuel)).map (permFromList n))
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ((2⁻¹ : ℝ≥0∞) ^ fuel) := by
  have huni : (ProbComp.eval (samplePermState n fuel)).bind
      (fun st => fisherYatesTarget n st.1 (permFromList n st.2)) =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
    induction fuel with
    | zero => simp [samplePermState, ← permOfEquiv_one n, fisherYatesTarget_zero]
    | succ fuel ih =>
      rw [samplePermState, OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_bind]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans ih
      obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
      simp only [fyLoopStep]
      split_ifs with hlt
      · simpa using fyBatch_harmonic hi π _ fun _ _ _ => by simp
      · simp
  rw [← huni, samplePermList, ProbComp.eval_map, PMF.map_comp, ← PMF.bind_pure_comp]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on _ _ _ {p | p.1 < n} fun st hst hge => ?_).mono
    (toOuterMeasure_samplePermState_lt_le n fuel)
  obtain ⟨i, π, hi, rfl⟩ := samplePermState_support n fuel st hst
  obtain rfl : i = n := le_antisymm hi (not_lt.mp hge)
  simp [fisherYatesTarget_of_ge le_rfl]

/-- **Strict-PPT certificate for `samplePermList`:** for polynomial-time unary `(n, fuel)`,
`samplePermList (n a) (fuel a)` is uniformly `IsPPTOn`. -/
@[fun_prop]
theorem isPPTOn_samplePermList {α : Type} {input : α ↪ List Bool} {n fuel : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input encPermList (fun a => samplePermList (n a) (fuel a)) := by
  have := hn.polyBounded
  have := isPPTOn_fyBatch
  exact (IsPPTOn.iterateWith_spec (input := input)
    (stateEncoding := encProd encUnary encPermList) (initial := fun a => (0, List.range (n a)))
    (step := fun a => fyLoopStep (n a)) hfuel (by realize_ppt) (by realize_ppt [fyLoopStep])
    (fun a _ st => ∃ (i : ℕ) (π : Equiv.Perm (Fin (n a))), i ≤ n a ∧ st = (i, permOfEquiv π))
    (fun a => ⟨0, 1, Nat.zero_le _, by rw [permOfEquiv_one]⟩)
    (fun a _ st _ ⟨i, π, hi, hst⟩ next hnext => fyLoopStep_support hi π next (hst ▸ hnext))
    (size := fun a => 2 * n a + 2 + n a * (2 * n a + 1)) (by growth_poly)
    (fun a _ st _ ⟨i, π, hi, hst⟩ => by
      subst hst
      have hlist : (encPermList (permOfEquiv π)).length ≤ n a * (2 * n a + 1) := by
        rw [length_encList]
        refine (List.sum_le_sum (g := fun _ => 2 * n a + 1) fun x hx => ?_).trans_eq (by simp)
        rcases List.mem_ofFn.mp hx with ⟨u, rfl⟩
        enc_len
      have hprod : (encProd encUnary encPermList (i, permOfEquiv π)).length =
          2 * i + 1 + (encPermList (permOfEquiv π)).length := by enc_len
      omega)).1.map (ComputableInPolyTime.snd encUnary encPermList)

end PermBits

/-! ### 3. Weight-`t` error vector sampling (`sampleSubsetProgram`) -/

section WeightBits

/-- Convert a subset `S : Finset (Fin n)` to its indicator vector in `Fin n → ZMod 2`. -/
private def vecOfSupport (n : ℕ) (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem hammingNorm_vecOfSupport {n : ℕ} (S : Finset (Fin n)) :
    hammingNorm (vecOfSupport n S) = S.card := by
  simp [hammingNorm, vecOfSupport]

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
  exact ⟨hlen, hcnt, by
    rw [← vecOfSupport_supportOfList, hammingNorm_vecOfSupport,
      Cslib.BitString.card_supportOfList_of_length hlen, hcnt]⟩

/-- Exact uniform distribution on weight-`t` vectors in `Fin n → ZMod 2`. -/
noncomputable def uniformWeightVecPMF (n t : ℕ) (ht : t ≤ n) : PMF (Fin n → ZMod 2) :=
  (@PMF.uniformOfFintype {S : Finset (Fin n) // S.card = t} _
    ⟨(Cslib.BitString.subsetEquiv n t).symm ⟨0, Nat.choose_pos ht⟩⟩).map
    (fun S => vecOfSupport n S.val)

theorem hammingNorm_eq_of_mem_uniformWeightVecPMF {n t : ℕ} (ht : t ≤ n) {e : Fin n → ZMod 2}
    (he : e ∈ (uniformWeightVecPMF n t ht).support) : hammingNorm e = t := by
  obtain ⟨S, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  simpa [hammingNorm_vecOfSupport] using S.property

/-- **Statistical distance bound for `sampleSubsetProgram`:** mapped to `Fin n → ZMod 2`,
`sampleSubsetProgram n t width` is within `ENNReal.ofReal ((n.choose t : ℝ) / 2 ^ width)` of
`uniformWeightVecPMF n t ht`. -/
theorem closeTo_sampleSubsetProgram_uniform {n t width : ℕ} (ht : t ≤ n) :
    CloseTo ((ProbComp.eval (sampleSubsetProgram n t width)).map (Cslib.BitString.bitsToZMod n))
      (uniformWeightVecPMF n t ht)
      (ENNReal.ofReal ((n.choose t : ℝ) / (2 : ℝ) ^ width)) := by
  simpa only [uniformWeightVecPMF, PMF.map_comp, Function.comp_def,
    vecOfSupport_supportOfList] using
    (closeTo_of_dist_le_ofReal (dist_eval_sampleSubsetProgram_le (width := width) ht)).map
      (vecOfSupport n)

/-- Choosing `width := n + κ` makes `(n.choose t : ℝ) / 2 ^ (n + κ) ≤ (2⁻¹) ^ κ`. -/
theorem choose_div_two_pow_add_le (n t κ : ℕ) :
    (n.choose t : ℝ) / (2 : ℝ) ^ (n + κ) ≤ (2⁻¹ : ℝ) ^ κ := by
  rw [pow_add, inv_pow, ← one_div, div_mul_eq_div_div,
    div_le_div_iff_of_pos_right (by positivity), div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow n t

end WeightBits

end Cslib.Crypto.Protocols.McEliece
