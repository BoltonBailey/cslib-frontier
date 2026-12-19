/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RationalLLLBridge
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SubspaceDecision
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Online Minor Compressor Unified onto Rational LLL

This module formalizes the computable online minor-compression oracle and its restart-test and
common-extension component of Theorem 4 (Online compression, §4.2, p. 16; proof in §5, application
in §3 of [OpenAI2026StronglyPolynomialLP]), unified directly onto
`Cslib.Algorithms.LatticeReduction.lll` via
`CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RationalLLLBridge`, and discharges
the `SubspaceRequestCorrect` contract required by
`CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SubspaceDecision`. Lean covers
rational pair-minor inputs and dimension-fixed precision under a four-term clipped accuracy
contract (`FourLogAccuracy` / `ValidMinorAssignment`), whereas the source Theorem 4 (§4.2, p. 16)
permits arbitrary real matrices and precision, requires agreement on all bounded integer affine
forms with one common positive denominator, and also guarantees per-request machine time and
restart bounds; those remaining obligations stay tracked under #18393:

1. **Range reduction** (`powerSearch`, `normalizedMagnitude`): repeated-squaring range reduction
   for arbitrary positive rationals, paired with `mantissaGridNumerator` from
   `CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Clipping`.
2. **Hybrid dyadic/symbolic log-proxy oracle** (`logProxyNumerator`, `logProxyValue`,
   `logProxySign`, `logProxySign_correct`): exact affine sign comparisons on fixed log proxies.
3. **Graph-lattice basis decoding and online request evaluation** (`requestGraphRat`,
   `requestInputRows`, `requestDecodeRow`, `runMinorRequest_reduced_basis`, `requestIndices`,
   `evaluateMinorRequest`, `knownRequestFamily`, `knownRequestFamily_spec`): decodes reduced
   rational bases into height-bounded affine representations on the current generator set.
4. **Native LLL request and epoch commitment** (`computeCommitWith`, `computedEpochCommitWith`,
   `nativeGraphRowReducer`, `nativeRequestRounded`, `nativeMinorRequest`, `matrixMinorCommit`,
   `matrixMinorRequest`): executes both per-request rounding/graph-reduction and epoch generator
   commitment using `Cslib.Algorithms.LatticeReduction.lll`.
5. **Unconditional `SubspaceRequestCorrect` theorem** (`matrixMinorRequest_subspaceRequestCorrect`):
   proves that `matrixMinorRequest D E fuel` satisfies
   `SubspaceRequestCorrect D E _ (minorCostMagnitude n)` for every complementary rational matrix
   pair `(D, E)` with `r + s = n`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.logProxySign`: exact affine sign query
  on dyadic/symbolic base-two logarithm proxies.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.nativeMinorRequest`: LLL-backed online
  minor representation routine.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixMinorCommit`: LLL-backed generator
  commitment routine.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixMinorRequest`: complete computable
  on-demand minor compression oracle for a complementary matrix pair `(D, E)`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.logProxySign_correct`: exact agreement of
  `logProxySign` with the fixed real proxy family.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.all_prefixes_extend`: every adaptive
  request prefix extends to a dimension-bounded `ValidMinorAssignment`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixMinorRequest_restartTest`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixMinorRequest_common_all`:
  online restart-test and common-extension component of Theorem 4 (§4.2, p. 16; proof in §5,
  application in §3) for rational pair-minor inputs and dimension-fixed precision under a four-term
  clipped accuracy contract (the source also permits arbitrary real matrices and precision,
  requires agreement on all bounded integer affine forms with one common positive denominator, and
  guarantees per-request machine time and restart bounds).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixMinorRequest_subspaceRequestCorrect`:
  discharges `SubspaceRequestCorrect D E (matrixMinorRequest D E fuel) (minorCostMagnitude n)`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 4 (Online compression, §4.2, p. 16; proof in §5, application in §3)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{ProxySeries,ProxyRange,ProxyOracle,
  RequestBasis,RequestIndex,RequestSize,RequestFamily,CommitProgram,AdaptiveRequests,
  ComputedEpoch,RequestProxy,RequestNative,MinorAssignments,MinorNative}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open scoped BigOperators
open Cslib.Algorithms.LatticeReduction SignType

section RangeReduction

/-- Output of bounded repeated-squaring range reduction. -/
structure PowerSearchResult where
  /-- Optional `(exponent, power)` pair, or `none` upon saturation. -/
  answer : Option (ℕ × ℚ)
  /-- Total upward and downward comparisons performed. -/
  comparisons : ℕ

/-- Repeated squaring followed by greedy binary descent to bracket `z` between `p ^ e` and
`p ^ (e + 1)` up to `e < 2 ^ fuel`. -/
@[expose] def powerSearch : ℕ → ℚ → ℚ → PowerSearchResult
  | 0, z, p =>
      if z < p then ⟨some (0, 1), 1⟩ else ⟨none, 1⟩
  | fuel + 1, z, p =>
      if z < p then ⟨some (0, 1), 1⟩ else
        let ret := powerSearch fuel z (p * p)
        match ret.answer with
        | none => ⟨none, ret.comparisons + 1⟩
        | some (e, q) =>
          let next := q * p
          if z < next then ⟨some (2 * e, q), ret.comparisons + 2⟩
          else ⟨some (2 * e + 1, next), ret.comparisons + 2⟩

/-- Exact bracket and comparison-count specification of `powerSearch`. -/
theorem powerSearch_spec (fuel : ℕ) (z p : ℚ) (hz : 1 ≤ z) (hp : 1 < p) :
    (powerSearch fuel z p).comparisons ≤ 2 * fuel + 1 ∧
    (match (powerSearch fuel z p).answer with
     | none => p ^ (2 ^ fuel) ≤ z
     | some (e, q) => q = p ^ e ∧ q ≤ z ∧ z < q * p ∧ e < 2 ^ fuel) := by
  induction fuel generalizing p with
  | zero =>
    by_cases h : z < p
    · simpa [powerSearch, h] using (show 1 ≤ z ∧ z < p from ⟨hz, h⟩)
    · simp [powerSearch, h, le_of_not_gt h]
  | succ n ih =>
    by_cases h : z < p
    · simp [powerSearch, h, hz]
    · have hsq : 1 < p * p := by nlinarith [sq_nonneg (p - 1)]
      have hrec := ih (p * p) hsq
      have hpow (k : ℕ) : (p * p) ^ k = p ^ (2 * k) := by rw [← sq, pow_mul]
      cases hr : powerSearch n z (p * p) with
      | mk answer cost =>
        rw [hr] at hrec
        obtain ⟨hc, ho⟩ := hrec
        change cost ≤ 2 * n + 1 at hc
        cases answer with
        | none =>
          change (p * p) ^ (2 ^ n) ≤ z at ho
          rw [hpow, ← Nat.pow_succ'] at ho
          simpa [powerSearch, h, hr, ho] using (show cost + 1 ≤ 2 * (n + 1) + 1 by omega)
        | some pair =>
          rcases pair with ⟨e, q⟩
          change q = (p * p) ^ e ∧ q ≤ z ∧ z < q * (p * p) ∧ e < 2 ^ n at ho
          obtain ⟨hq, hqz, hzq, he⟩ := ho
          rw [hpow] at hq
          have hcost : cost + 2 ≤ 2 * (n + 1) + 1 := by omega
          by_cases ht : z < q * p
          · have he' : 2 * e < 2 ^ (n + 1) := by rw [Nat.pow_succ']; omega
            simp only [powerSearch, ite_eq_right h, hr, ite_eq_left ht]
            exact ⟨hcost, hq, hqz, ht, he'⟩
          · have hn : q * p ≤ z := le_of_not_gt ht
            have hzq' : z < q * p * p := by simpa [mul_assoc] using hzq
            have hq' : q * p = p ^ (2 * e + 1) := by rw [hq, pow_succ]
            have he' : 2 * e + 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ']; omega
            simp only [powerSearch, ite_eq_right h, hr, ite_eq_right ht]
            exact ⟨hcost, hq', hn, hzq', he'⟩

/-- Normalize a positive rational magnitude to `[1, ∞)` by taking its reciprocal when `< 1`. -/
@[expose] def normalizedMagnitude (mag : ℚ) : ℚ := if mag < 1 then mag⁻¹ else mag

/-- Every positive rational normalizes to at least `1`. -/
theorem one_le_normalizedMagnitude {mag : ℚ} (h : 0 < mag) : 1 ≤ normalizedMagnitude mag := by
  by_cases hm : mag < 1
  · simpa [normalizedMagnitude, hm] using (one_le_inv₀ h).mpr hm.le
  · simpa [normalizedMagnitude, hm] using le_of_not_gt hm

/-- `log₂ (normalizedMagnitude mag)` equals `|log₂ mag|`. -/
theorem logb_normalizedMagnitude {mag : ℚ} (h : 0 < mag) :
    Real.logb 2 (normalizedMagnitude mag : ℝ) = |Real.logb 2 (mag : ℝ)| := by
  have hpos : (0 : ℝ) < mag := by exact_mod_cast h
  by_cases hm : mag < 1
  · have hneg : Real.logb 2 (mag : ℝ) < 0 :=
      (Real.logb_neg_iff (by norm_num) hpos).mpr (by exact_mod_cast hm)
    simp [normalizedMagnitude, hm, abs_of_neg hneg]
  · have hnonneg := Real.logb_nonneg (b := 2) (by norm_num) (x := (mag : ℝ))
      (by exact_mod_cast le_of_not_gt hm)
    simp [normalizedMagnitude, hm, abs_of_nonneg hnonneg]

/-- `powerSearch` saturates iff `2 ^ fuel ≤ |log₂ mag|`. -/
theorem powerSearch_saturates_iff (fuel : ℕ) {mag : ℚ} (hm : 0 < mag) :
    (powerSearch fuel (normalizedMagnitude mag) 2).answer = none ↔
      (2 : ℝ) ^ fuel ≤ |Real.logb 2 (mag : ℝ)| := by
  let z := normalizedMagnitude mag
  have hz : 1 ≤ z := one_le_normalizedMagnitude hm
  have hz' : (0 : ℝ) < z := by exact_mod_cast (zero_lt_one.trans_le hz)
  have hcomp : (2 : ℚ) ^ (2 ^ fuel) ≤ z ↔ (2 : ℝ) ^ fuel ≤ Real.logb 2 (z : ℝ) := by
    have he := Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (x := (2 : ℝ) ^ (2 ^ fuel : ℕ)) (by positivity) hz'
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at he
    exact_mod_cast he.symm
  rw [← logb_normalizedMagnitude hm]
  change (powerSearch fuel z 2).answer = none ↔ _
  rw [← hcomp]
  have hs := (powerSearch_spec fuel z 2 hz (by norm_num)).2
  cases hv : (powerSearch fuel z 2).answer with
  | none => simpa [hv] using hs
  | some pr =>
    rcases pr with ⟨e, q⟩
    simp only [hv] at hs
    obtain ⟨rfl, _, hu, he⟩ := hs
    have hle : (2 : ℚ) ^ (e + 1) ≤ 2 ^ (2 ^ fuel) := pow_le_pow_right₀ (by norm_num) he
    rw [← pow_succ] at hu
    simp [not_le.mpr (hu.trans_le hle)]

/-- Mantissa interval and exact log decomposition for a non-saturating `powerSearch`. -/
theorem powerSearch_mantissa (fuel : ℕ) {mag : ℚ} (hm : 0 < mag) {e : ℕ} {q : ℚ}
    (h : (powerSearch fuel (normalizedMagnitude mag) 2).answer = some (e, q)) :
    1 ≤ normalizedMagnitude mag / q ∧ normalizedMagnitude mag / q < 2 ∧
    |Real.logb 2 (mag : ℝ)| =
      e + Real.logb 2 ((normalizedMagnitude mag / q : ℚ) : ℝ) := by
  let z := normalizedMagnitude mag
  have hz : 1 ≤ z := one_le_normalizedMagnitude hm
  have hs := (powerSearch_spec fuel z 2 hz (by norm_num)).2
  change (powerSearch fuel z 2).answer = _ at h
  rw [h] at hs
  obtain ⟨rfl, hl, hu, _⟩ := hs
  have hp : (0 : ℚ) < 2 ^ e := by positivity
  refine ⟨(one_le_div hp).mpr hl, (div_lt_iff₀ hp).mpr (by simpa [mul_comm] using hu), ?_⟩
  rw [← logb_normalizedMagnitude hm]
  have hz' : (0 : ℝ) < z := by exact_mod_cast (zero_lt_one.trans_le hz)
  change Real.logb 2 (z : ℝ) = _
  push_cast
  rw [Real.logb_div hz'.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  ring

end RangeReduction

section ProxyOracle

/-- Gridded numerator (in units of `1 / 2 ^ (k + 2)`) for small logarithms, or `none` for large
symbolic logarithms. -/
@[expose] def logProxyNumerator (fuel k : ℕ) (mag : ℚ) : Option ℤ :=
  let z := normalizedMagnitude mag
  match (powerSearch fuel z 2).answer with
  | none => none
  | some (e, q) =>
    let digit := (mantissaGridNumerator (z / q) k).1
    let numerator : ℕ := 2 ^ (k + 2) * e + digit
    some (if mag < 1 then -(numerator : ℤ) else (numerator : ℤ))

/-- Real value denoted by a symbolic (`none`) or gridded (`some u`) log proxy. -/
@[expose] noncomputable def logProxyValue (k : ℕ) (mag : ℚ) : Option ℤ → ℝ
  | none => Real.logb 2 mag
  | some u => (u : ℝ) / (2 : ℝ) ^ (k + 2)

private theorem logProxyNumerator_of_some (fuel k : ℕ) (mag : ℚ) (e : ℕ) (q : ℚ)
    (h : (powerSearch fuel (normalizedMagnitude mag) 2).answer = some (e, q)) :
    logProxyNumerator fuel k mag =
      some (if mag < 1 then
          -((2 ^ (k + 2) * e +
            (mantissaGridNumerator (normalizedMagnitude mag / q) k).1 : ℕ) : ℤ)
        else
          ((2 ^ (k + 2) * e +
            (mantissaGridNumerator (normalizedMagnitude mag / q) k).1 : ℕ) : ℤ)) := by
  simp only [logProxyNumerator, h]

/-- Every hybrid log proxy lies strictly within `(1 / 2) ^ k / 2` of `log₂ mag`. -/
theorem logProxyValue_error (fuel k : ℕ) {mag : ℚ} (hm : 0 < mag) :
    |logProxyValue k mag (logProxyNumerator fuel k mag) - Real.logb 2 (mag : ℝ)| <
      (1 / 2 : ℝ) ^ k / 2 := by
  let z := normalizedMagnitude mag
  have hm' : (0 : ℝ) < mag := by exact_mod_cast hm
  cases hs : (powerSearch fuel z 2).answer with
  | none =>
    simp only [logProxyNumerator, ← show z = normalizedMagnitude mag from rfl, hs,
      logProxyValue, sub_self, abs_zero]
    positivity
  | some pair =>
    rcases pair with ⟨e, q⟩
    obtain ⟨hl, hu, he⟩ := powerSearch_mantissa fuel hm hs
    change |Real.logb 2 (mag : ℝ)| = (e : ℝ) + Real.logb 2 ((z / q : ℚ) : ℝ) at he
    let n := (mantissaGridNumerator (z / q) k).1
    let u := 2 ^ (k + 2) * e + n
    have hfrac : (u : ℝ) / (2 : ℝ) ^ (k + 2) = (e : ℝ) + (n : ℝ) / (2 : ℝ) ^ (k + 2) := by
      dsimp [u]; push_cast; field_simp
    have hg := mantissaGrid_error hl hu.le k
    change |(n : ℝ) / (2 : ℝ) ^ (k + 2) - Real.logb 2 ((z / q : ℚ) : ℝ)| < _ at hg
    have habs :
        |(u : ℝ) / (2 : ℝ) ^ (k + 2) - abs (Real.logb 2 (mag : ℝ))| < (1 / 2 : ℝ) ^ k / 2 := by
      rw [hfrac, he, add_sub_add_left_eq_sub]; exact hg
    rw [logProxyNumerator_of_some fuel k mag e q hs]
    by_cases hm1 : mag < 1
    · have hneg : Real.logb 2 (mag : ℝ) < 0 :=
        (Real.logb_neg_iff (by norm_num) hm').mpr (by exact_mod_cast hm1)
      rw [abs_of_neg hneg] at habs
      simp only [ite_eq_left hm1, logProxyValue, Int.cast_neg, Int.cast_natCast]
      change |-(u : ℝ) / (2 : ℝ) ^ (k + 2) - Real.logb 2 (mag : ℝ)| < _
      rw [show -(u : ℝ) / (2 : ℝ) ^ (k + 2) - Real.logb 2 (mag : ℝ) =
        -((u : ℝ) / (2 : ℝ) ^ (k + 2) + Real.logb 2 (mag : ℝ)) by ring, abs_neg]
      simpa [sub_neg_eq_add] using habs
    · have hpos := (Real.logb_nonneg_iff (by norm_num : (1 : ℝ) < 2) hm').mpr
        (by exact_mod_cast le_of_not_gt hm1)
      rw [abs_of_nonneg hpos] at habs
      simpa only [ite_eq_right hm1, logProxyValue, Int.cast_natCast] using habs

/-- Exact affine sign query on positive rational magnitudes using the hybrid dyadic/symbolic log
proxy family. -/
@[expose] def logProxySign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fuel k : ℕ) (c : ℤ) (a : ι → ℤ) (mag : ι → ℚ) : Ordering :=
  let data i := logProxyNumerator fuel k (mag i)
  let large := Finset.univ.filter (fun i => data i = none)
  compareProxyAffine large (2 ^ (k + 2)) c a (fun i => (data i).getD 0) mag

/-- `proxyAffine` with the filtered large indices evaluates the fixed proxy family. -/
theorem logProxyAffine_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fuel k : ℕ) (c : ℤ) (a : ι → ℤ) (mag : ι → ℚ) :
    let data i := logProxyNumerator fuel k (mag i)
    let large := Finset.univ.filter (fun i => data i = none)
    proxyAffine large (2 ^ (k + 2)) c a (fun i => (data i).getD 0) mag =
      (c : ℝ) + ∑ i, (a i : ℝ) * logProxyValue k (mag i) (data i) := by
  let data i := logProxyNumerator fuel k (mag i)
  let large := Finset.univ.filter (fun i => data i = none)
  change proxyAffine large (2 ^ (k + 2)) c a (fun i => (data i).getD 0) mag = _
  unfold proxyAffine
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = (a i : ℝ) * logProxyValue k (mag i) (data i)
  cases hi : data i <;> simp [large, hi, logProxyValue]

/-- `logProxySign` returns the exact trichotomy of `c + ∑ aᵢ · proxyᵢ`. -/
theorem logProxySign_correct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fuel k : ℕ) (c : ℤ) (a : ι → ℤ) (mag : ι → ℚ) (hm : ∀ i, 0 < mag i) :
    let value i := logProxyValue k (mag i) (logProxyNumerator fuel k (mag i))
    let form : ℝ := c + ∑ i, (a i : ℝ) * value i
    logProxySign fuel k c a mag = if form < 0 then .lt else if 0 < form then .gt else .eq := by
  let data i := logProxyNumerator fuel k (mag i)
  let large := Finset.univ.filter (fun i => data i = none)
  have hc := compareProxyAffine_correct large (2 ^ (k + 2)) (by positivity) c a
    (fun i => (data i).getD 0) mag (fun i _ => hm i)
  rw [logProxyAffine_eq fuel k c a mag] at hc
  exact hc

end ProxyOracle

section RequestBasisAndIndex

/-- Rational graph point `(z, ∑ zᵢ wᵢ)` before embedding into Euclidean space. -/
@[expose] def requestGraphRat {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) : Fin (d + 1) → ℚ :=
  Fin.snoc (fun i => (z i : ℚ)) (∑ i, (z i : ℚ) * w i)

/-- Standard linearly independent rational graph rows supplied to LLL reduction. -/
@[expose] def requestInputRows {d : ℕ} (w : Fin d → ℚ) (i : Fin d) : Fin (d + 1) → ℚ :=
  Fin.snoc (fun j => if i = j then 1 else 0) (w i)

/-- Prefix coordinate of `requestInputRows`. -/
@[simp, scoped grind =] theorem requestInputRows_castSucc {d : ℕ} (w : Fin d → ℚ) (i j : Fin d) :
    requestInputRows w i j.castSucc = if i = j then 1 else 0 := by simp [requestInputRows]

/-- Last coordinate of `requestInputRows`. -/
@[simp, scoped grind =] theorem requestInputRows_last {d : ℕ} (w : Fin d → ℚ) (i : Fin d) :
    requestInputRows w i (Fin.last d) = w i := by simp [requestInputRows]

/-- Prefix coordinate of `requestGraphRat`. -/
@[simp, scoped grind =] theorem requestGraphRat_castSucc {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ)
    (i : Fin d) : requestGraphRat w z i.castSucc = z i := by simp [requestGraphRat]

/-- Last coordinate of `requestGraphRat`. -/
@[simp, scoped grind =] theorem requestGraphRat_last {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    requestGraphRat w z (Fin.last d) = ∑ i, (z i : ℚ) * w i := by simp [requestGraphRat]

/-- Integer combinations of `requestInputRows w` produce `requestGraphRat w z`. -/
theorem requestInputRows_zsum {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    ∑ i, z i • requestInputRows w i = requestGraphRat w z := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [Finset.sum_apply, zsmul_eq_mul]
  · simp [Finset.sum_apply, zsmul_eq_mul, mul_ite]

/-- Integer span membership characterization for `requestInputRows w`. -/
theorem requestGraphRat_mem_span {d : ℕ} (w : Fin d → ℚ) (x : Fin (d + 1) → ℚ) :
    x ∈ Submodule.span ℤ (Set.range (requestInputRows w)) ↔ ∃ z, x = requestGraphRat w z := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm.trans (requestInputRows_zsum w z)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, requestInputRows_zsum w z⟩

/-- Decode the integer coordinates from the prefix of a rational row in the graph lattice. -/
@[expose] def requestDecodeRow {d : ℕ} (r : Fin (d + 1) → ℚ) (j : Fin d) : ℤ :=
  (r j.castSucc).num

/-- Any row in the integer span of `requestInputRows w` equals `requestGraphRat w` of its
decoded coordinates. -/
theorem requestDecodeRow_valid {d : ℕ} {w : Fin d → ℚ} {r : Fin (d + 1) → ℚ}
    (h : r ∈ Submodule.span ℤ (Set.range (requestInputRows w))) :
    r = requestGraphRat w (requestDecodeRow r) := by
  obtain ⟨z, rfl⟩ := (requestGraphRat_mem_span w r).mp h
  congr 1
  funext j
  simp [requestDecodeRow]

/-- Embedding `requestGraphRat w z` via `euclideanRow` agrees with `requestGraph w z`. -/
theorem euclideanRow_requestGraphRat {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    euclideanRow (requestGraphRat w z) = requestGraph w z := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change (requestGraphRat w z (Fin.last d) : ℝ) = _
    simp [requestForm]
  · change (requestGraphRat w z j.castSucc : ℝ) = _
    simp

/-- The standard graph rows are linearly independent in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem euclideanRow_requestInputRows_independent {d : ℕ} (w : Fin d → ℚ) :
    LinearIndependent ℝ (fun i => euclideanRow (requestInputRows w i)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x.ofLp i.castSucc) hc
  simpa [WithLp.ofLp_sum, euclideanRow, Finset.sum_apply, mul_ite, apply_ite] using he

/-- Any lattice-preserving rational reduction decodes to a spanning basis of `requestGraph w`. -/
theorem requestReducedRows_spec {d : ℕ} (w : Fin d → ℚ) (r : Fin d → Fin (d + 1) → ℚ)
    (hspan : Submodule.span ℤ (Set.range r) =
      Submodule.span ℤ (Set.range (requestInputRows w))) :
    (∀ i, euclideanRow (r i) = requestGraph w (requestDecodeRow (r i))) ∧
    ∀ z : Fin d → ℤ, ∃ a : Fin d → ℤ, requestGraph w z =
      ∑ i, (a i : ℝ) • requestGraph w (requestDecodeRow (r i)) := by
  have hr (i : Fin d) : euclideanRow (r i) = requestGraph w (requestDecodeRow (r i)) := by
    have he := requestDecodeRow_valid (w := w) (r := r i) (by
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩)
    exact (congrArg euclideanRow he).trans (euclideanRow_requestGraphRat _ _)
  refine ⟨hr, fun z => ?_⟩
  have hm : requestGraphRat w z ∈ Submodule.span ℤ (Set.range r) := by
    rw [hspan, requestGraphRat_mem_span]
    exact ⟨z, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp hm
  refine ⟨a, ?_⟩
  calc
    requestGraph w z = euclideanRow (requestGraphRat w z) :=
      (euclideanRow_requestGraphRat w z).symm
    _ = euclideanRow (∑ i, a i • r i) := congrArg euclideanRow ha.symm
    _ = ∑ i, (a i : ℝ) • euclideanRow (r i) := euclideanRow_sum a r
    _ = _ := by simp_rw [hr]

/-- Public request specification for any `(3 / 4)`-LLL reduced rational basis of the graph
lattice. -/
theorem runMinorRequest_reduced_basis {n : ℕ} (v : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℚ)
    (r : Fin (n + 1) → Fin ((n + 1) + 1) → ℚ) (oracle : (Fin (n + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0) (q : ℕ) (hq : 0 < q)
    (hprev : IsDissociated v (Finset.univ.erase (Fin.last n)))
    (hsign : RequestSigns v (fun i => w i) (((n + 1) + 2) * (requestCutoff (n + 1) + 3)))
    (hr : IsReduced (3 / 4) (fun i => euclideanRow (r i)))
    (hspan : Submodule.span ℤ (Set.range r) =
      Submodule.span ℤ (Set.range (requestInputRows w))) :
    match runMinorRequest w (fun i => requestDecodeRow (r i)) oracle q with
    | none => IsDissociated v Finset.univ
    | some (slope, offset) =>
      |v (Fin.last n) - (∑ i, (slope i : ℝ) * v i.castSucc + offset)| < (1 : ℝ) / q := by
  obtain ⟨he, hsz⟩ := requestReducedRows_spec w r hspan
  rw [funext he] at hr
  exact runMinorRequest_spec v w (fun i => requestDecodeRow (r i)) oracle ho q hq hprev hsign
    hr hsz

/-- Dissociation is invariant under injective reindexing. -/
theorem isDissociated_map_iff {ι κ : Type*} (x : ι → ℝ) (j : κ ↪ ι) (s : Finset κ) :
    IsDissociated x (s.map j) ↔ IsDissociated (fun i => x (j i)) s := by
  constructor
  · intro h A hA B hB hAB
    have hn : A.map j ≠ B.map j := fun he => hAB (Finset.map_injective j he)
    simpa only [Finset.sum_map] using h (A.map j) (Finset.map_subset_map.mpr hA)
      (B.map j) (Finset.map_subset_map.mpr hB) hn
  · intro h A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := Finset.subset_map_iff.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.subset_map_iff.mp hB
    simpa only [Finset.sum_map] using h A' hA' B' hB' (fun he => hAB (congrArg (Finset.map j) he))

/-- Sorted generator indices of `J` followed by the requested index `u`. -/
@[expose] def requestIndices {ι : Type*} [LinearOrder ι] (J : Finset ι) (u : ι) :
    Fin (J.card + 1) → ι :=
  Fin.snoc (J.orderEmbOfFin rfl) u

/-- Generator coordinates of `requestIndices`. -/
@[simp, scoped grind =] theorem requestIndices_castSucc {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (u : ι) (i : Fin J.card) :
    requestIndices J u i.castSucc = J.orderEmbOfFin rfl i := by simp [requestIndices]

/-- Last coordinate of `requestIndices`. -/
@[simp, scoped grind =] theorem requestIndices_last {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (u : ι) :
    requestIndices J u (Fin.last J.card) = u := by simp [requestIndices]

/-- Injective embedding of `Fin (J.card + 1)` onto `insert u J` when `u ∉ J`. -/
@[expose] def requestIndexEmbedding {ι : Type*} [LinearOrder ι] (J : Finset ι) (u : ι)
    (hu : u ∉ J) : Fin (J.card + 1) ↪ ι :=
  ⟨requestIndices J u, Fin.snoc_injective_of_injective (J.orderEmbOfFin rfl).injective (by
    simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hu)⟩

private theorem map_requestIndexEmbedding {ι : Type*} [LinearOrder ι] (J : Finset ι) (u : ι)
    (hu : u ∉ J) : Finset.univ.map (requestIndexEmbedding J u hu) = insert u J := by
  ext x
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h
    change requestIndices J u k ∈ insert u J
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
  · intro h
    rcases Finset.mem_insert.mp h with rfl | hj
    · exact Finset.mem_map.mpr ⟨Fin.last J.card, Finset.mem_univ _, requestIndices_last J _⟩
    · have hr : x ∈ Set.range (J.orderEmbOfFin rfl) := by
        simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hj
      obtain ⟨j, rfl⟩ := hr
      exact Finset.mem_map.mpr ⟨j.castSucc, Finset.mem_univ _, requestIndices_castSucc J u j⟩

private theorem request_dissociated_old {ι : Type*} [LinearOrder ι] {l : ι → ℝ} {J : Finset ι}
    {u : ι} (hu : u ∉ J) (hJ : IsDissociated l J) :
    IsDissociated (fun i => l (requestIndices J u i))
      (Finset.univ.erase (Fin.last J.card)) := by
  apply (isDissociated_map_iff l (requestIndexEmbedding J u hu) _).mp
  rw [Finset.map_erase, map_requestIndexEmbedding]
  rw [show requestIndexEmbedding J u hu (Fin.last J.card) = u from requestIndices_last J u]
  simpa [hu] using hJ

private theorem request_dissociated_insert {ι : Type*} [LinearOrder ι] {l : ι → ℝ} {J : Finset ι}
    {u : ι} (hu : u ∉ J)
    (h : IsDissociated (fun i => l (requestIndices J u i)) Finset.univ) :
    IsDissociated l (insert u J) := by
  rw [← map_requestIndexEmbedding J u hu]
  exact (isDissociated_map_iff l (requestIndexEmbedding J u hu) _).mpr h

/-- Evaluate an online minor request from committed generator values and a local affine
representation routine. -/
@[expose] def evaluateMinorRequest {ι : Type*} [LinearOrder ι]
    (commit : ∀ J : Finset ι, J → ℚ)
    (localRequest : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ)) : MinorRequest ι :=
  fun J u => if hu : u ∈ J then some (commit J ⟨u, hu⟩)
    else (localRequest J u).map fun f => ∑ i, f.1 i * commit J (J.orderIsoOfFin rfl i) + f.2

/-- Any `(3 / 4)`-LLL lattice-based local request implements `RestartTest`. -/
theorem evaluated_request_restartTest {ι : Type*} [LinearOrder ι]
    (l : ι → ℝ) (commit : ∀ J : Finset ι, J → ℚ) (q : ℕ) (hq : 0 < q)
    (w : ∀ J : Finset ι, ι → Fin (J.card + 1) → ℚ)
    (r : ∀ J : Finset ι, ι → Fin (J.card + 1) → Fin ((J.card + 1) + 1) → ℚ)
    (oracle : ∀ J : Finset ι, ι → (Fin (J.card + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ J u z c, oracle J u z c = true ↔
      requestForm (fun i => l (requestIndices J u i)) z + c < 0)
    (hsign : ∀ J u, RequestSigns (fun i => l (requestIndices J u i)) (fun i => w J u i)
      (((J.card + 1) + 2) * (requestCutoff (J.card + 1) + 3)))
    (hred : ∀ J u, IsReduced (3 / 4) (fun i => euclideanRow (r J u i)) ∧
      Submodule.span ℤ (Set.range (r J u)) =
        Submodule.span ℤ (Set.range (requestInputRows (w J u)))) :
    RestartTest l (evaluateMinorRequest commit (fun J u =>
      runMinorRequest (w J u) (fun i => requestDecodeRow (r J u i)) (oracle J u) q)) := by
  have fresh (J : Finset ι) (u : ι) (h : evaluateMinorRequest commit (fun J u =>
      runMinorRequest (w J u) (fun i => requestDecodeRow (r J u i)) (oracle J u) q) J u = none) :
      u ∉ J := by
    intro hu
    simp [evaluateMinorRequest, hu] at h
  refine ⟨fun J u _ h => fresh J u h, ?_⟩
  intro J u hJ h
  have hu := fresh J u h
  have hh : runMinorRequest (w J u) (fun i => requestDecodeRow (r J u i))
      (oracle J u) q = none := by
    simpa [evaluateMinorRequest, hu] using h
  obtain ⟨hr, hz⟩ := hred J u
  have hs := runMinorRequest_reduced_basis (fun i => l (requestIndices J u i)) (w J u) (r J u)
    (oracle J u) (ho J u) q hq (request_dissociated_old hu hJ) (hsign J u) hr hz
  rw [hh] at hs
  exact request_dissociated_insert hu hs

end RequestBasisAndIndex

section RequestHeightAndFamily

/-- Reduced height bound on slopes returned by `requestSlope`. -/
theorem requestSlope_height {n : ℕ} {w : Fin (n + 1) → ℚ} {z : Fin (n + 1) → ℤ}
    (hn : z (Fin.last n) ≠ 0) (hs : ‖requestGraph w z‖ ≤ requestCutoff (n + 1)) (i : Fin n) :
    (requestSlope z i).num.natAbs ≤ requestCutoff (n + 1) ∧
      (requestSlope z i).den ≤ requestCutoff (n + 1) := by
  have hc := (requestGraph_coords_le hs).1
  have hnat (j : Fin (n + 1)) : (z j).natAbs ≤ requestCutoff (n + 1) := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast hc j
  obtain ⟨hnum, hden⟩ := reduced_fraction_height (-z i.castSucc) (z (Fin.last n)) hn
  constructor
  · simpa [requestSlope] using hnum.trans (by simpa using hnat i.castSucc)
  · simpa [requestSlope] using hden.trans (hnat (Fin.last n))

/-- Reduced height bound on the offset produced by `requestGridRun`. -/
theorem requestOffset_height {d : ℕ} (v : Fin d → ℝ)
    (oracle : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0)
    (z : Fin d → ℤ) (last : Fin d) (hn : z last ≠ 0) (q K : ℕ) (hq : 0 < q)
    (hr : |requestForm v z / (z last : ℝ)| ≤ K) :
    let e' : ℚ := ((requestGridRun oracle z last q K).1 : ℚ) / q
    e'.num.natAbs ≤ K * q ∧ e'.den ≤ q := by
  have hn' := requestGridRun_num_bound v oracle ho z last hn q K hr
  have hn'' : (requestGridRun oracle z last q K).1.natAbs ≤ K * q := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hn'
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨hc, hd⟩ := reduced_fraction_height (requestGridRun oracle z last q K).1 (q : ℤ) hq'
  constructor
  · simpa using hc.trans hn''
  · simpa using hd

/-- Height bound on the rational affine representation selected by `runMinorRequest`. -/
theorem runMinorRequest_height {n : ℕ} (v : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℚ)
    (g : Fin (n + 1) → Fin (n + 1) → ℤ) (oracle : (Fin (n + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0) (q : ℕ) (hq : 0 < q)
    (hsign : RequestSigns v (fun i => w i) (((n + 1) + 2) * (requestCutoff (n + 1) + 3)))
    {f : (Fin n → ℚ) × ℚ} (h : runMinorRequest w g oracle q = some f) :
    (∀ i, (f.1 i).num.natAbs ≤ requestCutoff (n + 1) ∧
      (f.1 i).den ≤ requestCutoff (n + 1)) ∧
      f.2.num.natAbs ≤ requestCutoff (n + 1) * q ∧ f.2.den ≤ q := by
  unfold runMinorRequest at h
  cases hc : requestCandidate w g (Fin.last n) with
  | none => simp [hc] at h
  | some i =>
    obtain ⟨hn, hs⟩ := requestCandidate_some hc
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst f
    refine ⟨requestSlope_height hn hs, ?_⟩
    exact requestOffset_height v oracle ho _ _ hn q _ hq
      (request_residual_le v _ _ hn (abs_requestForm_le_of_basis v w _ hsign hs))

/-- Generator-indexed representation of a request row (coordinate projection on `J`). -/
@[expose] def requestRepresentation {ι : Type*} [LinearOrder ι] (J : Finset ι) (u : ι)
    (raw : Option ((Fin J.card → ℚ) × ℚ)) : Option ((J → ℚ) × ℚ) :=
  if hu : u ∈ J then some (fun j => if j = ⟨u, hu⟩ then 1 else 0, 0)
  else raw.map fun f => (fun j => f.1 ((J.orderIsoOfFin rfl).symm j), f.2)

/-- Subset of `U` accepted without restarting under `raw`. -/
@[expose] def acceptedRequests {ι : Type*} [LinearOrder ι] (U J : Finset ι)
    (raw : ι → Option ((Fin J.card → ℚ) × ℚ)) : Finset U :=
  Finset.univ.filter fun u : U => (requestRepresentation J u.val (raw u.val)).isSome

/-- Membership criterion for `acceptedRequests`. -/
theorem mem_acceptedRequests_iff {ι : Type*} [LinearOrder ι] (U J : Finset ι)
    (raw : ι → Option ((Fin J.card → ℚ) × ℚ)) (u : U) :
    u ∈ acceptedRequests U J raw ↔ (requestRepresentation J u.val (raw u.val)).isSome = true := by
  change u ∈ Finset.filter _ Finset.univ ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- `AffineFamily` assembling all accepted request rows in an epoch. -/
@[expose] def knownRequestFamily {ι : Type*} [LinearOrder ι] (U J : Finset ι)
    (raw : ι → Option ((Fin J.card → ℚ) × ℚ)) : AffineFamily U J where
  coefficient u := ((requestRepresentation J u.val (raw u.val)).getD (0, 0)).1
  offset u := ((requestRepresentation J u.val (raw u.val)).getD (0, 0)).2

private theorem sum_ordered_generators {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (J : Finset ι) (a : Fin J.card → R) (y : J → R) :
    (∑ j : J, a ((J.orderIsoOfFin rfl).symm j) * y j) =
      ∑ i, a i * y (J.orderIsoOfFin rfl i) := by
  let e := (J.orderIsoOfFin rfl).toEquiv
  have h := e.sum_comp (fun j : J => a (e.symm j) * y j)
  simpa [e] using h.symm

/-- On every accepted request, `evaluateMinorRequest` equals `knownRequestFamily.evalRat`. -/
theorem knownRequestFamily_evaluate {ι : Type*} [LinearOrder ι] (U J : Finset ι)
    (raw : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ))
    (commit : ∀ J : Finset ι, J → ℚ) (u : U) (hu : u ∈ acceptedRequests U J (raw J)) :
    evaluateMinorRequest commit raw J u.val =
      some ((knownRequestFamily U J (raw J)).evalRat (commit J) u) := by
  rw [mem_acceptedRequests_iff] at hu
  by_cases hj : u.val ∈ J
  · simp [evaluateMinorRequest, hj, knownRequestFamily, requestRepresentation,
      AffineFamily.evalRat, ite_mul]
  · cases hh : raw J u.val with
    | none => simp [requestRepresentation, hj, hh] at hu
    | some f =>
      simp only [evaluateMinorRequest, knownRequestFamily, requestRepresentation,
        AffineFamily.evalRat, dite_eq_right hj, hh, Option.map_some, Option.getD_some,
        Option.some.injEq]
      exact congrArg (· + f.2) (sum_ordered_generators J f.1 (commit J)).symm

/-- Any index receiving `some z` from `evaluateMinorRequest` belongs to `acceptedRequests`. -/
theorem mem_accepted_of_evaluate_some {ι : Type*} [LinearOrder ι] (U J : Finset ι)
    (raw : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ))
    (commit : ∀ J : Finset ι, J → ℚ) (u : U) {z : ℚ}
    (hz : evaluateMinorRequest commit raw J u.val = some z) :
    u ∈ acceptedRequests U J (raw J) := by
  rw [mem_acceptedRequests_iff]
  by_cases hj : u.val ∈ J
  · simp [requestRepresentation, hj]
  · cases hh : raw J u.val with
    | none => simp [evaluateMinorRequest, hj, hh] at hz
    | some _ => simp [requestRepresentation, hj]

/-- Generic accuracy and height specification for `knownRequestFamily`. -/
theorem knownRequestFamily_spec_of_raw {ι : Type*} [LinearOrder ι] (l : ι → ℝ) (U J : Finset ι)
    (q H : ℕ) (hq : 0 < q) (hH : 1 ≤ H) (raw : ι → Option ((Fin J.card → ℚ) × ℚ))
    (hr : ∀ u ∉ J, ∀ f, raw u = some f →
      |l u - (∑ i, (f.1 i : ℝ) * l (J.orderEmbOfFin rfl i) + f.2)| ≤ 1 / (q : ℝ) ∧
      (∀ i, (f.1 i).num.natAbs ≤ H ∧ (f.1 i).den ≤ H) ∧
      f.2.num.natAbs ≤ H ∧ f.2.den ≤ H) :
    let F := knownRequestFamily U J raw
    ∀ u ∈ acceptedRequests U J raw,
      |F.eval (fun j : J => l j) u - l u| ≤ 1 / (q : ℝ) ∧
      (∀ j, (F.coefficient u j).num.natAbs ≤ H ∧ (F.coefficient u j).den ≤ H) ∧
      (F.offset u).num.natAbs ≤ H ∧ (F.offset u).den ≤ H := by
  dsimp only
  intro u hu
  rw [mem_acceptedRequests_iff] at hu
  by_cases hj : u.val ∈ J
  · constructor
    · calc
        _ = 0 := by
          simp [knownRequestFamily, requestRepresentation, hj, AffineFamily.eval, ite_mul,
            apply_ite]
        _ ≤ 1 / (q : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hq)).le
    · constructor
      · intro j
        by_cases hju : j = (⟨u.val, hj⟩ : J) <;>
          simp [knownRequestFamily, requestRepresentation, hj, hju, hH]
      · simp [knownRequestFamily, requestRepresentation, hj, hH]
  · cases hh : raw u.val with
    | none => simp [requestRepresentation, hj, hh] at hu
    | some f =>
      obtain ⟨herr, hcf, hnum, hden⟩ := hr u.val hj f hh
      simp only [knownRequestFamily, requestRepresentation, dite_eq_right hj, hh, Option.map_some,
        Option.getD_some, AffineFamily.eval]
      refine ⟨?_, fun _ => hcf _, hnum, hden⟩
      rw [abs_sub_comm, sum_ordered_generators J (fun i => (f.1 i : ℝ)) (fun j => l j)]
      exact herr

/-- Concrete accuracy and height specification of `knownRequestFamily` for a `(3 / 4)`-LLL
lattice-reduced request routine. -/
theorem knownRequestFamily_spec {ι : Type*} [LinearOrder ι]
    (l : ι → ℝ) (U J : Finset ι) (hJ : IsDissociated l J) (q : ℕ) (hq : 0 < q)
    (w : ι → Fin (J.card + 1) → ℚ)
    (r : ι → Fin (J.card + 1) → Fin ((J.card + 1) + 1) → ℚ)
    (oracle : ι → (Fin (J.card + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ u z c, oracle u z c = true ↔
      requestForm (fun i => l (requestIndices J u i)) z + c < 0)
    (hsign : ∀ u, RequestSigns (fun i => l (requestIndices J u i)) (fun i => w u i)
      (((J.card + 1) + 2) * (requestCutoff (J.card + 1) + 3)))
    (hred : ∀ u, IsReduced (3 / 4) (fun i => euclideanRow (r u i)) ∧
      Submodule.span ℤ (Set.range (r u)) =
        Submodule.span ℤ (Set.range (requestInputRows (w u)))) :
    let raw := fun u => runMinorRequest (w u) (fun i => requestDecodeRow (r u i)) (oracle u) q
    let F := knownRequestFamily U J raw
    let H := requestCutoff (J.card + 1) * q
    ∀ u ∈ acceptedRequests U J raw,
      |F.eval (fun j : J => l j) u - l u| ≤ 1 / (q : ℝ) ∧
      (∀ j, (F.coefficient u j).num.natAbs ≤ H ∧ (F.coefficient u j).den ≤ H) ∧
      (F.offset u).num.natAbs ≤ H ∧ (F.offset u).den ≤ H := by
  dsimp only
  let K := requestCutoff (J.card + 1)
  have hK : 0 < K := by dsimp [K, requestCutoff]; positivity
  have hKq : K ≤ K * q := Nat.le_mul_of_pos_right K hq
  have hqK : q ≤ K * q := Nat.le_mul_of_pos_left q hK
  apply knownRequestFamily_spec_of_raw l U J q (K * q) hq (Nat.succ_le_of_lt (Nat.mul_pos hK hq))
  intro u hj f hraw
  obtain ⟨hr, hz⟩ := hred u
  have hs := runMinorRequest_reduced_basis (fun i => l (requestIndices J u i)) (w u) (r u)
    (oracle u) (ho u) q hq (request_dissociated_old hj hJ) (hsign u) hr hz
  rw [hraw] at hs
  obtain ⟨hcf, hnum, hden⟩ := runMinorRequest_height (fun i => l (requestIndices J u i)) (w u)
    (fun i => requestDecodeRow (r u i)) (oracle u) (ho u) q hq (hsign u) hraw
  refine ⟨?_, fun i => ⟨(hcf i).1.trans hKq, (hcf i).2.trans hKq⟩, hnum, hden.trans hqK⟩
  simpa only [requestIndices_castSucc, requestIndices_last] using hs.le

end RequestHeightAndFamily

section CommitProgramAndNativeLLL

/-- Interpret a homogeneous nonnegative query on `(x, 1)` from a strict-negative affine oracle. -/
@[expose] def affineCommitReply {d : ℕ} (negative : (Fin d → ℤ) → ℤ → Bool)
    (a : Fin (d + 1) → ℤ) : Bool :=
  !(negative (fun i => a i.castSucc) (a (Fin.last d)))

/-- Soundness of `affineCommitReply`. -/
theorem affineCommitReply_correct {d : ℕ} (x : Fin d → ℝ)
    (negative : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ a c, negative a c = true ↔ requestForm x a + c < 0) (a : Fin (d + 1) → ℤ) :
    affineCommitReply negative a = true ↔ 0 ≤ formValue a (Fin.snoc x (1 : ℝ)) := by
  have ha : formValue a (Fin.snoc x (1 : ℝ)) =
      requestForm x (fun i => a i.castSucc) + a (Fin.last d) := by
    simp [formValue, requestForm, Fin.sum_univ_castSucc]
  rw [ha]
  cases h : negative (fun i => a i.castSucc) (a (Fin.last d)) with
  | false =>
    have hnon : ¬ requestForm x (fun i => a i.castSucc) + a (Fin.last d) < 0 :=
      fun hh => by simpa [h] using (ho _ _).mpr hh
    simp [affineCommitReply, h, le_of_not_gt hnon]
  | true =>
    have hneg := (ho _ _).mp h
    simp [affineCommitReply, h, hneg.not_ge]

/-- Normalize the integer rounding-program output using a simultaneous-approximation selector. -/
@[expose] def computeCommitWith {d : ℕ} (M : ℕ)
    (select : (Fin (d + 1) → ℚ) → ℕ × (Fin (d + 1) → ℤ))
    (negative : (Fin d → ℤ) → ℤ → Bool) : Fin d → ℚ :=
  normalizeCommit (SignQueries.run (affineCommitReply negative) (roundingProgramWith M select))

/-- Bit-width bound for `computeCommitWith`. -/
@[expose] def affineCommitWidth (d M : ℕ) : ℕ := radixWidth (d + 1) M * (d + 1)

/-- Soundness of `computeCommitWith` for any simultaneous-approximation selector meeting the
Appendix A bound. -/
theorem computeCommitWith_spec {d M : ℕ} (x : Fin d → ℝ) (hM : 0 < M)
    (select : (Fin (d + 1) → ℚ) → ℕ × (Fin (d + 1) → ℤ))
    (hsel : ∀ u, 0 < (select u).1 ∧
      (select u).1 ≤ searchDenominator (d + 1) M ^ ((d + 1) + 1) ∧
      ∀ i, |((select u).1 : ℚ) * u i - (select u).2 i| ≤ 1 / (8 * ((d + 1 : ℕ) : ℚ) * M))
    (negative : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ a c, negative a c = true ↔ requestForm x a + c < 0) :
    let γ := computeCommitWith M select negative
    (∀ i, (γ i).num.natAbs.size ≤ affineCommitWidth d M ∧
      (γ i).den.size ≤ affineCommitWidth d M) ∧
    (∀ (a : Fin d → ℤ) (c : ℤ), (∑ i, |a i|) + |c| ≤ (M : ℤ) →
      sign (requestForm (fun i => (γ i : ℝ)) a + c) = sign (requestForm x a + c)) ∧
    RequestSigns x (fun i => (γ i : ℝ)) M := by
  let z := SignQueries.run (affineCommitReply negative) (roundingProgramWith M select)
  obtain ⟨hzb, hz⟩ := roundingProgramWith_correct (Nat.succ_pos d) hM select hsel
    (Fin.snoc x (1 : ℝ)) (affineCommitReply negative) (affineCommitReply_correct x negative ho)
  have hheight (i : Fin (d + 1)) : (z i).natAbs < 2 ^ (affineCommitWidth d M) :=
    Nat.size_le.mp (hzb i)
  obtain ⟨_, hh, hs, ht⟩ := normalizeCommit_spec_of_height x hM z hheight hz
  exact ⟨fun i => ⟨Nat.size_le.mpr (hh i).1, Nat.size_le.mpr (hh i).2⟩, hs, ht⟩

/-- Query-count upper bound for `computeCommitWith`. -/
theorem computeCommitWith_query_count {d : ℕ} (M : ℕ)
    (select : (Fin (d + 1) → ℚ) → ℕ × (Fin (d + 1) → ℤ))
    (negative : (Fin d → ℤ) → ℤ → Bool) :
    SignQueries.cost (affineCommitReply negative) (roundingProgramWith M select) ≤
      (d + 1) * (2 * (d + 1) + 1 + (d + 1) * searchPrecision (d + 1) M) :=
  roundingProgramWith_cost _ _ _

/-- Sign-form budget needed for a valid epoch commitment in dimension `d`. -/
@[expose] def epochFormBudget (d width H : ℕ) : ℕ :=
  (d + 1) * fiberProjectionBudget d width H + 1

/-- Any bounded-width vector preserving affine signs up to `epochFormBudget` is a
`ValidEpochCommit`. -/
theorem validEpochCommit_of_encoded_signs {κ : Type*} [Fintype κ] {d : ℕ}
    (e : κ ≃ Fin d) (x : κ → ℝ) (γ : Fin d → ℚ) (width H : ℕ)
    (hs : ∀ i, (γ i).num.natAbs.size ≤ affineCommitWidth d (epochFormBudget d width H) ∧
      (γ i).den.size ≤ affineCommitWidth d (epochFormBudget d width H))
    (ht : RequestSigns (fun i => x (e.symm i)) (fun i => (γ i : ℝ))
      (epochFormBudget d width H)) :
    ValidEpochCommit x width H (fun j => γ (e j)) := by
  have hd : Fintype.card κ = d := (Fintype.card_congr e).trans (Fintype.card_fin _)
  constructor
  · intro i
    rw [hd]
    exact ⟨computed_lt_fiberCommitCap (hs (e i)).1, computed_lt_fiberCommitCap (hs (e i)).2⟩
  · rw [hd]
    exact projection_tests_of_requestSigns e x γ (fiberProjectionBudget d width H) ht

/-- Computable epoch commitment parameterized by a simultaneous-approximation selector. -/
@[expose] def computedEpochCommitWith {κ : Type*} {d : ℕ} (e : κ ≃ Fin d)
    (width H : ℕ) (select : (Fin (d + 1) → ℚ) → ℕ × (Fin (d + 1) → ℤ))
    (negative : (Fin d → ℤ) → ℤ → Bool) (j : κ) : ℚ :=
  computeCommitWith (epochFormBudget d width H) select negative (e j)

/-- Soundness of `computedEpochCommitWith`. -/
theorem computedEpochCommitWith_valid {κ : Type*} [Fintype κ] {d : ℕ} (e : κ ≃ Fin d)
    (x : κ → ℝ) (width H : ℕ) (select : (Fin (d + 1) → ℚ) → ℕ × (Fin (d + 1) → ℤ))
    (hsel : ∀ v, 0 < (select v).1 ∧
      (select v).1 ≤ searchDenominator (d + 1) (epochFormBudget d width H) ^ ((d + 1) + 1) ∧
      ∀ i, |((select v).1 : ℚ) * v i - (select v).2 i| ≤
        1 / (8 * ((d + 1 : ℕ) : ℚ) * epochFormBudget d width H))
    (negative : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ a c, negative a c = true ↔ requestForm (fun i => x (e.symm i)) a + c < 0) :
    ValidEpochCommit x width H (computedEpochCommitWith e width H select negative) := by
  have hM : 0 < epochFormBudget d width H := Nat.zero_lt_succ _
  obtain ⟨hs, _, ht⟩ := computeCommitWith_spec (fun i => x (e.symm i)) hM select hsel negative ho
  exact validEpochCommit_of_encoded_signs e x _ width H hs ht

/-- Real log proxy associated to a positive rational magnitude `m`. -/
@[expose] noncomputable def requestMagnitudeProxy (fuel k : ℕ) (m : ℚ) : ℝ :=
  logProxyValue k m (logProxyNumerator fuel k m)

/-- Strict-negative affine comparison predicate on positive rational magnitudes. -/
@[expose] def requestMagnitudeNegative {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ)
    (z : Fin d → ℤ) (c : ℤ) : Bool :=
  decide (logProxySign fuel k c z mag = .lt)

/-- Exactness of `requestMagnitudeNegative`. -/
theorem requestMagnitudeNegative_correct {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ)
    (hm : ∀ i, 0 < mag i) (z : Fin d → ℤ) (c : ℤ) :
    requestMagnitudeNegative fuel k mag z c = true ↔
      requestForm (fun i => requestMagnitudeProxy fuel k (mag i)) z + c < 0 := by
  rw [requestMagnitudeNegative, decide_eq_true_eq, logProxySign_correct fuel k c z mag hm]
  let v := requestForm (fun i => requestMagnitudeProxy fuel k (mag i)) z
  change (if c + v < 0 then Ordering.lt else if 0 < c + v then .gt else .eq) = .lt ↔ v + c < 0
  rw [add_comm v]
  split_ifs <;> simp_all

/-- Signature for a rational graph-lattice row reducer. -/
abbrev GraphRowReducer :=
  ∀ n : ℕ, (Fin (n + 1) → ℚ) → Fin (n + 1) → Fin ((n + 1) + 1) → ℚ

/-- Specification of a `(3 / 4)`-LLL rational graph-lattice row reducer. -/
structure CorrectGraphRowReducer (reduce : GraphRowReducer) : Prop where
  /-- Output rows are `(3 / 4)`-LLL reduced and span the exact same integer lattice. -/
  spec : ∀ n (w : Fin (n + 1) → ℚ),
    IsReduced (3 / 4) (fun i => euclideanRow (reduce n w i)) ∧
    Submodule.span ℤ (Set.range (reduce n w)) =
      Submodule.span ℤ (Set.range (requestInputRows w))

/-- Computable rational graph-row reducer backed by `Cslib.Algorithms.LatticeReduction.lll`. -/
@[expose] def nativeGraphRowReducer : GraphRowReducer :=
  fun _ w => reduceRational (requestInputRows w)

/-- Soundness of `nativeGraphRowReducer` via `reduceRational_spec`. -/
theorem nativeGraphRowReducer_correct : CorrectGraphRowReducer nativeGraphRowReducer := by
  constructor
  intro _ w
  exact reduceRational_spec (requestInputRows w) (euclideanRow_requestInputRows_independent w)

/-- Computable per-request rounding using `lllShortSelector` and `requestMagnitudeNegative`. -/
@[expose] def nativeRequestRounded {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ) : Fin d → ℚ :=
  let M := (d + 2) * (requestCutoff d + 3)
  computeCommitWith M (lllShortSelector M) (requestMagnitudeNegative fuel k mag)

/-- Soundness and width bound of `nativeRequestRounded`. -/
theorem nativeRequestRounded_correct {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ)
    (hm : ∀ i, 0 < mag i) :
    let M := (d + 2) * (requestCutoff d + 3)
    let w := nativeRequestRounded fuel k mag
    (∀ i, (w i).num.natAbs.size ≤ affineCommitWidth d M ∧
      (w i).den.size ≤ affineCommitWidth d M) ∧
    RequestSigns (fun i => requestMagnitudeProxy fuel k (mag i)) (fun i => w i) M := by
  let M := (d + 2) * (requestCutoff d + 3)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨height, _, signed⟩ := computeCommitWith_spec
    (fun i => requestMagnitudeProxy fuel k (mag i)) hM
    (lllShortSelector M) (lllShortSelector_correct (Nat.succ_pos d) hM)
    (requestMagnitudeNegative fuel k mag) (requestMagnitudeNegative_correct fuel k mag hm)
  exact ⟨height, signed⟩

/-- Complete LLL-backed per-request local affine representation routine. -/
@[expose] def nativeMinorRequest {ι : Type*} [LinearOrder ι] (fuel k q : ℕ) (mag : ι → ℚ)
    (J : Finset ι) (u : ι) : Option ((Fin J.card → ℚ) × ℚ) :=
  let m := fun i => mag (requestIndices J u i)
  let w := nativeRequestRounded fuel k m
  let r := nativeGraphRowReducer J.card w
  runMinorRequest w (fun i => requestDecodeRow (r i)) (requestMagnitudeNegative fuel k m) q

/-- `nativeMinorRequest` satisfies `RestartTest` for any generator commitment. -/
theorem nativeMinorRequest_restartTest {ι : Type*} [LinearOrder ι] (fuel k q : ℕ) (hq : 0 < q)
    (mag : ι → ℚ) (hm : ∀ i, 0 < mag i) (commit : ∀ J : Finset ι, J → ℚ) :
    RestartTest (fun i => requestMagnitudeProxy fuel k (mag i))
      (evaluateMinorRequest commit (nativeMinorRequest fuel k q mag)) := by
  let m := fun (J : Finset ι) u i => mag (requestIndices J u i)
  let w := fun (J : Finset ι) u => nativeRequestRounded fuel k (m J u)
  exact evaluated_request_restartTest _ commit q hq w
    (fun J u => nativeGraphRowReducer J.card (w J u))
    (fun J u => requestMagnitudeNegative fuel k (m J u))
    (fun J u => requestMagnitudeNegative_correct _ _ _ fun i => hm (requestIndices J u i))
    (fun J u => (nativeRequestRounded_correct _ _ _ fun i => hm (requestIndices J u i)).2)
    (fun J u => nativeGraphRowReducer_correct.spec _ (w J u))

end CommitProgramAndNativeLLL

section AdaptiveOnlineAndMatrixMinorRequest

/-- Dyadic grid denominator `2 ^ (geoCutoff N + 7)` for online minor compression. -/
@[expose] def paperGrid (N : ℕ) : ℕ := 2 ^ (geoCutoff N + 7)

/-- Dimension-polynomial generator-set width bound `(N + 1) ^ 6`. -/
@[expose] def paperWidth (N : ℕ) : ℕ := (N + 1) ^ 6

/-- Candidate affine coefficient height in an epoch of size `k`. -/
@[expose] def epochCandidateHeight (N k : ℕ) : ℕ := requestCutoff (k + 1) * paperGrid N

/-- Combined epoch row height passed to `ValidEpochCommit`. -/
@[expose] def epochHeightFor (N k : ℕ) : ℕ :=
  epochRowHeight (geoCutoff N) (paperGrid N) (max (epochCandidateHeight N k) (2 * paperGrid N))

/-- Global dimension-bounded height and four-term clipped-form accuracy for a rational minor
assignment. -/
@[expose] def ValidMinorAssignment {ι : Type*} [Fintype ι] (N : ℕ) (trueLog : ι → ℝ)
    (f : ι → ℚ) : Prop :=
  (∀ u, |f u| ≤ ((2 : ℕ) ^ (onlineMinorBitPolynomial.eval N) : ℕ) ∧
    (f u).num.natAbs ≤ 2 ^ (onlineMinorBitPolynomial.eval N) ∧
    (f u).den ≤ 2 ^ (onlineMinorBitPolynomial.eval N)) ∧
  ∀ a : ι → ℤ, (∑ u, |(a u : ℝ)|) ≤ 4 →
    |clip (geoCutoff N) (intForm a (fun u => (f u : ℝ))) -
      clip (geoCutoff N) (intForm a trueLog)| ≤ 1 / (2 : ℝ) ^ (geoCutoff N)

private def liftUniv {ι : Type*} [Fintype ι] (i : ι) : (Finset.univ : Finset ι) :=
  ⟨i, Finset.mem_univ i⟩

private theorem reindex_sum {ι : Type*} [Fintype ι] (f : ↥(Finset.univ : Finset ι) → ℝ) :
    (∑ u, f u) = ∑ i : ι, f (liftUniv i) :=
  Finset.univ.sum_coe_sort (fun i => f (liftUniv i))

/-- Epoch-level accuracy and height contract on local affine representations. -/
structure GoodRequestRows {ι : Type*} [LinearOrder ι] [Fintype ι] (N : ℕ) (proxy : ι → ℝ)
    (raw : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ)) : Prop where
  /-- Every accepted request row is accurate to `1 / paperGrid N` and has height at most
  `epochCandidateHeight N J.card`. -/
  spec : ∀ J : Finset ι, IsDissociated proxy J →
    let F := knownRequestFamily (Finset.univ : Finset ι) J (raw J)
    let H := epochCandidateHeight N J.card
    ∀ u ∈ acceptedRequests Finset.univ J (raw J),
      |F.eval (fun j => proxy j) u - proxy u| ≤ 1 / (paperGrid N : ℝ) ∧
      (∀ j, (F.coefficient u j).num.natAbs ≤ H ∧ (F.coefficient u j).den ≤ H) ∧
      (F.offset u).num.natAbs ≤ H ∧ (F.offset u).den ≤ H

/-- `nativeMinorRequest` satisfies `GoodRequestRows`. -/
theorem nativeMinorRequest_goodRequestRows {ι : Type*} [LinearOrder ι] [Fintype ι]
    (N fuel k : ℕ) (mag : ι → ℚ) (hm : ∀ i, 0 < mag i) :
    GoodRequestRows N (fun i => requestMagnitudeProxy fuel k (mag i))
      (nativeMinorRequest fuel k (paperGrid N) mag) := by
  constructor
  intro J hJ
  let m := fun u i => mag (requestIndices J u i)
  let w := fun u => nativeRequestRounded fuel k (m u)
  exact knownRequestFamily_spec _ Finset.univ J hJ (paperGrid N) (by unfold paperGrid; positivity)
    w (fun u => nativeGraphRowReducer J.card (w u))
    (fun u => requestMagnitudeNegative fuel k (m u))
    (fun u => requestMagnitudeNegative_correct _ _ _ fun i => hm (requestIndices J u i))
    (fun u => (nativeRequestRounded_correct _ _ _ fun i => hm (requestIndices J u i)).2)
    (fun u => nativeGraphRowReducer_correct.spec _ (w u))

/-- Every dissociated generator set admits a single `ValidMinorAssignment` extending all
accepted requests of that epoch. -/
theorem all_successful_requests_extend {ι : Type*} [LinearOrder ι] [Fintype ι]
    (N : ℕ) (proxy trueLog : ι → ℝ)
    (hproxy : ∀ i, |proxy i - trueLog i| ≤ 1 / (paperGrid N : ℝ))
    (hwidth : ∀ J : Finset ι, IsDissociated proxy J → J.card ≤ paperWidth N)
    (raw : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ))
    (hrows : GoodRequestRows N proxy raw)
    (commit : ∀ J : Finset ι, J → ℚ)
    (hcommit : ∀ J : Finset ι, IsDissociated proxy J →
      ValidEpochCommit (fun j : J => proxy j) (paperWidth N)
        (epochHeightFor N J.card) (commit J))
    (J : Finset ι) (hJ : IsDissociated proxy J) :
    ∃ f : ι → ℚ, ValidMinorAssignment N trueLog f ∧
      ∀ u q, evaluateMinorRequest commit raw J u = some q → f u = q := by
  classical
  let U := (Finset.univ : Finset ι)
  let F := knownRequestFamily U J (raw J)
  let S := acceptedRequests U J (raw J)
  have hE : 0 < paperGrid N := by dsimp [paperGrid]; positivity
  have hgood := hrows.spec J hJ
  obtain ⟨f, hagree, hsize, hclip⟩ := epoch_commit_extends_accepted proxy U J
    (fun u => trueLog u) (Finset.subset_univ _) hJ (paperWidth N) (geoCutoff N)
    (paperGrid N) (epochCandidateHeight N J.card) hE (fun I _ => hwidth I)
    (fun u => hproxy u) S F (fun u hu => (hgood u hu).1)
    (fun u hu => (hgood u hu).2.1) (fun u hu => (hgood u hu).2.2) (commit J) (hcommit J hJ)
  refine ⟨fun i => f (liftUniv i), ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hcap := fiber_manuscript_value_height N J.card (paperWidth N) (hwidth J hJ) le_rfl
    have hn := (hsize (liftUniv i)).1.trans hcap
    have hd := (hsize (liftUniv i)).2.trans hcap
    exact ⟨(Cslib.ForMathlib.Rat.abs_le_natAbs_num _).trans (by exact_mod_cast hn), hn, hd⟩
  · intro a ha
    have hm : (∑ u : U, |(a u.val : ℝ)|) ≤ 4 := by rw [reindex_sum]; exact ha
    have h := hclip (fun u => a u.val) hm
    unfold intForm at h ⊢
    rw [reindex_sum, reindex_sum] at h
    apply h.trans
    simpa only [paperGrid, Nat.cast_pow, Nat.cast_ofNat] using
      seventeen_units_le_clip_precision (geoCutoff N)
  · intro i q hh
    have ha := mem_accepted_of_evaluate_some U J raw commit (liftUniv i) hh
    have h := knownRequestFamily_evaluate U J raw commit (liftUniv i) ha
    exact (hagree _ ha).trans (Option.some.inj (h.symm.trans hh))

/-- Every adaptive request prefix extends to a single `ValidMinorAssignment`. -/
theorem all_prefixes_extend {ι : Type*} [LinearOrder ι] [Fintype ι]
    (N : ℕ) (proxy trueLog : ι → ℝ)
    (hproxy : ∀ i, |proxy i - trueLog i| ≤ 1 / (paperGrid N : ℝ))
    (hwidth : ∀ J : Finset ι, IsDissociated proxy J → J.card ≤ paperWidth N)
    (raw : ∀ J : Finset ι, ι → Option ((Fin J.card → ℚ) × ℚ))
    (hrows : GoodRequestRows N proxy raw)
    (commit : ∀ J : Finset ι, J → ℚ)
    (hcommit : ∀ J : Finset ι, IsDissociated proxy J →
      ValidEpochCommit (fun j : J => proxy j) (paperWidth N)
        (epochHeightFor N J.card) (commit J))
    (hrestart : RestartTest proxy (evaluateMinorRequest commit raw)) (indices : List ι) :
    ∃ f : ι → ℚ, ValidMinorAssignment N trueLog f ∧
      ∀ u q, (u, q) ∈ (RequestTrace.replay (evaluateMinorRequest commit raw) indices).replies →
        f u = q :=
  RequestTrace.common_assignment proxy _ hrestart _
    (all_successful_requests_extend N proxy trueLog hproxy hwidth raw hrows commit hcommit) indices

/-- Exact division-free evaluation of a selected square minor of `(D, E)`. -/
@[expose] def evaluatePairMinor {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ) :
    PairMinorIndex rD rE N → ℚ
  | .inl ⟨_, row, col⟩ => Elimination.determinant (D.submatrix row col)
  | .inr ⟨_, row, col⟩ => Elimination.determinant (E.submatrix row col)

/-- `evaluatePairMinor` equals the mathematical determinant `pairMinorValue`. -/
@[simp] theorem evaluatePairMinor_eq {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (u : PairMinorIndex rD rE N) :
    evaluatePairMinor D E u = pairMinorValue D E u := by
  rcases u with ⟨_, row, col⟩ | ⟨_, row, col⟩ <;> exact Elimination.determinant_eq _

/-- Absolute value of a nonzero square minor of `(D, E)`. -/
@[expose] def minorMagnitude {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (u : NonzeroPairMinor D E) : ℚ :=
  |evaluatePairMinor D E u.val|

/-- Every `NonzeroPairMinor` has strictly positive `minorMagnitude`. -/
theorem minorMagnitude_pos {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (u : NonzeroPairMinor D E) : 0 < minorMagnitude D E u := by
  simpa [minorMagnitude, evaluatePairMinor_eq] using abs_pos.mpr u.property

/-- `log₂ (minorMagnitude D E u)` coincides with `pairMinorLog D E u`. -/
theorem logb_minorMagnitude_eq_pairMinorLog {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (u : NonzeroPairMinor D E) :
    Real.logb 2 ((minorMagnitude D E u : ℚ) : ℝ) = pairMinorLog D E u := by
  simp [minorMagnitude, pairMinorLog, evaluatePairMinor_eq]

/-- Fixed real log proxy assigned to every nonzero pair minor of `(D, E)`. -/
@[expose] noncomputable def minorProxy {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (fuel : ℕ) (u : NonzeroPairMinor D E) : ℝ :=
  requestMagnitudeProxy fuel (geoCutoff N + 7) (minorMagnitude D E u)

/-- Every `minorProxy` approximates `pairMinorLog` within `1 / paperGrid N`. -/
theorem minorProxy_close {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (fuel : ℕ) (u : NonzeroPairMinor D E) :
    |minorProxy D E fuel u - pairMinorLog D E u| ≤ 1 / (paperGrid N : ℝ) := by
  rw [← logb_minorMagnitude_eq_pairMinorLog D E u]
  have h := (logProxyValue_error fuel (geoCutoff N + 7) (minorMagnitude_pos D E u)).le
  apply h.trans
  rw [one_div_pow]
  have hpos : 0 ≤ 1 / (2 : ℝ) ^ (geoCutoff N + 7) := by positivity
  simp only [paperGrid, Nat.cast_pow, Nat.cast_ofNat]
  linarith

private theorem minorMagnitude_zero_columns {rD rE : ℕ}
    (D₀ : Matrix (Fin rD) (Fin 0) ℚ) (E₀ : Matrix (Fin rE) (Fin 0) ℚ)
    (u : NonzeroPairMinor D₀ E₀) : minorMagnitude D₀ E₀ u = 1 := by
  rcases u with ⟨u, _⟩
  rcases u with ⟨⟨k, hk⟩, _, _⟩ | ⟨⟨k, hk⟩, _, _⟩
  all_goals
    have : k = 0 := by omega
    subst k
    simp only [minorMagnitude, evaluatePairMinor_eq, pairMinorValue, Matrix.det_isEmpty, abs_one]

/-- Dissociated generator-set cardinality bound for all `N` (including `N = 0`). -/
theorem minorProxy_independent_bound_all {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (fuel : ℕ) (hr : rD + rE = N)
    (J : Finset (NonzeroPairMinor D E)) (hJ : IsDissociated (minorProxy D E fuel) J) :
    ((J.card : ℝ) ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1)) ∧ J.card ≤ paperWidth N := by
  cases N with
  | succ n =>
    have hclose (i : NonzeroPairMinor D E) :
        |minorProxy D E fuel i -
          Real.logb 2 (abs ((Rat.castHom ℝ) (pairMinorValue D E i.val)))| ≤
          1 / 2 ^ (100 * (n + 1 + 1) ^ 3 + 7 : ℕ) := by
      simpa only [pairMinorLog, paperGrid, geoCutoff, Nat.cast_pow, Nat.cast_ofNat,
        Rat.coe_castHom] using minorProxy_close D E fuel i
    have h := dissociated_nonzeroPairMinor_card_le D E (Nat.succ_pos n) hr (Rat.castHom ℝ)
      Rat.cast_injective J (minorProxy D E fuel) (fun i _ => hclose i) hJ
    refine ⟨h, ?_⟩
    have hc := h.trans_lt (log_bound_lt_cutoff (n + 1))
    unfold paperWidth
    exact_mod_cast hc.le
  | zero =>
    have hg : (1 : ℝ) ≤ paperGrid 0 := by
      exact_mod_cast (show 1 ≤ paperGrid 0 from Nat.two_pow_pos _)
    have small (j : NonzeroPairMinor D E) : |minorProxy D E fuel j| ≤ 1 := by
      have hlog : pairMinorLog D E j = 0 := by
        rw [← logb_minorMagnitude_eq_pairMinorLog]; simp [minorMagnitude_zero_columns]
      have he := minorProxy_close D E fuel j
      rw [hlog, sub_zero] at he
      exact he.trans ((div_le_one (by positivity)).mpr hg)
    have hempty : J = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hh := hJ {j} (Finset.singleton_subset_iff.mpr hj) ∅ (Finset.empty_subset _) (by simp)
      have ht : 2 < |minorProxy D E fuel j| := by simpa using hh
      linarith [small j]
    simp [hempty]

/-- Computable LLL-backed generator commitment for a complementary matrix pair `(D, E)`. -/
@[expose] def matrixMinorCommit {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (fuel : ℕ) (J : Finset (NonzeroPairMinor D E)) : J → ℚ :=
  let e := (J.orderIsoOfFin rfl).toEquiv.symm
  let w := paperWidth n
  let H := epochHeightFor n J.card
  let mag (i : Fin J.card) := minorMagnitude D E (e.symm i).val
  computedEpochCommitWith e w H (lllShortSelector (epochFormBudget J.card w H))
    (requestMagnitudeNegative fuel (geoCutoff n + 7) mag)

/-- Soundness of `matrixMinorCommit`. -/
theorem matrixMinorCommit_valid {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (fuel : ℕ) (J : Finset (NonzeroPairMinor D E)) :
    ValidEpochCommit (fun j : J => minorProxy D E fuel j.val) (paperWidth n)
      (epochHeightFor n J.card) (matrixMinorCommit D E fuel J) := by
  let e := (J.orderIsoOfFin rfl).toEquiv.symm
  let w := paperWidth n
  let H := epochHeightFor n J.card
  let mag (i : Fin J.card) := minorMagnitude D E (e.symm i).val
  apply computedEpochCommitWith_valid e (fun j : J => minorProxy D E fuel j.val) w H
    (lllShortSelector (epochFormBudget J.card w H))
    (lllShortSelector_correct (Nat.succ_pos _) (Nat.zero_lt_succ _))
    (requestMagnitudeNegative fuel (geoCutoff n + 7) mag)
  exact requestMagnitudeNegative_correct _ _ mag (fun i => minorMagnitude_pos D E (e.symm i).val)

/-- Computable LLL-backed on-demand minor compression oracle for `(D, E)`. -/
@[expose] def matrixMinorRequest {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (fuel : ℕ) : MinorRequest (NonzeroPairMinor D E) :=
  evaluateMinorRequest (matrixMinorCommit D E fuel)
    (nativeMinorRequest fuel (geoCutoff n + 7) (paperGrid n) (minorMagnitude D E))

/-- `matrixMinorRequest` satisfies `RestartTest` with respect to `minorProxy`. -/
theorem matrixMinorRequest_restartTest {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ) (fuel : ℕ) :
    RestartTest (minorProxy D E fuel) (matrixMinorRequest D E fuel) := by
  convert nativeMinorRequest_restartTest fuel (geoCutoff n + 7) (paperGrid n) (Nat.two_pow_pos _)
    (minorMagnitude D E) (minorMagnitude_pos D E) (matrixMinorCommit D E fuel)
  · rfl
  · rfl

/-- Common-extension component of Theorem 4 (Online compression, §4.2, p. 16; proof in §5,
application in §3) of [OpenAI2026StronglyPolynomialLP]: for rational pair-minor inputs `(D, E)` at
dimension-fixed precision and every dissociated generator set `J`, a single dimension-bounded
`ValidMinorAssignment` (four-term clipped accuracy contract) extends all accepted responses of
`matrixMinorRequest`. The source Theorem 4 permits arbitrary real matrices and precision, requires
agreement on all bounded integer affine forms with one common positive denominator, and also
guarantees per-request machine time and restart bounds. -/
theorem matrixMinorRequest_common_all {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (fuel : ℕ) (hd : r + s = n)
    (J : Finset (NonzeroPairMinor D E)) (hJ : IsDissociated (minorProxy D E fuel) J) :
    ∃ f : NonzeroPairMinor D E → ℚ, ValidMinorAssignment n (pairMinorLog D E) f ∧
      ∀ u v, matrixMinorRequest D E fuel J u = some v → f u = v :=
  all_successful_requests_extend n (minorProxy D E fuel) (pairMinorLog D E)
    (minorProxy_close D E fuel) (fun I hI => (minorProxy_independent_bound_all D E fuel hd I hI).2)
    (nativeMinorRequest fuel (geoCutoff n + 7) (paperGrid n) (minorMagnitude D E))
    (nativeMinorRequest_goodRequestRows n fuel (geoCutoff n + 7) (minorMagnitude D E)
      (minorMagnitude_pos D E))
    (matrixMinorCommit D E fuel) (fun I _ => matrixMinorCommit_valid D E fuel I) J hJ

/-- Every `ValidMinorAssignment` satisfies `AdmissibleMinorAssignment` at `minorCostMagnitude n`. -/
theorem validMinorAssignment_admissible {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    {f : NonzeroPairMinor D E → ℚ} (hf : ValidMinorAssignment n (pairMinorLog D E) f) :
    AdmissibleMinorAssignment D E (minorCostMagnitude n) f := by
  refine ⟨fun u => ?_, fun z hz => ?_⟩
  · rw [minorCostMagnitude_eq]
    exact_mod_cast (hf.1 u).1
  · have h := hf.2 z hz
    have hpow : (1 : ℝ) / (2 : ℝ) ^ (geoCutoff n) = (2 : ℝ) ^ (-(geoCutoff n : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    exact hpow ▸ h

/-- End-to-end discharge of `SubspaceRequestCorrect` for the computable LLL-backed
`matrixMinorRequest` oracle. -/
theorem matrixMinorRequest_subspaceRequestCorrect {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (fuel : ℕ) (hd : r + s = n) :
    SubspaceRequestCorrect D E (matrixMinorRequest D E fuel) (minorCostMagnitude n) := by
  refine ⟨minorProxy D E fuel, fun i => ?_, matrixMinorRequest_restartTest D E fuel,
    fun J hJ => ?_⟩
  · simpa only [paperGrid, geoCutoff, Nat.cast_pow, Nat.cast_ofNat] using
      minorProxy_close D E fuel i
  · obtain ⟨f, hf, hagree⟩ := matrixMinorRequest_common_all D E fuel hd J hJ
    exact ⟨f, validMinorAssignment_admissible D E hf, hagree⟩

end AdaptiveOnlineAndMatrixMinorRequest

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
