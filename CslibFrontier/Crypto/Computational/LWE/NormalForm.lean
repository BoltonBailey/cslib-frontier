/-
Copyright (c) 2026 Samuel Schlesinger, real-roots. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, real-roots
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import Mathlib.Algebra.Field.ZMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.NonsingularMatrix
import CslibFrontier.Probability.PMF.Uniform

/-!
# Normal-form reductions for prime-modulus LWE

Decision and search LWE in normal form — where the secret is drawn from the error distribution —
reduce to their standard uniform-secret variants via Peikert's leading-block transformation.

Given `n + m` samples `[A * s + e | A]`, the sample transformation splits `A` into a top `n × n`
block `A₁` and a bottom block `A₂`. When `A₁` is invertible it outputs the `m` samples
`[A' * e₁ + e₂ | A']` with `A' = -A₂ A₁⁻¹`, whose secret is the top error vector `e₁`; the
uniform secret `s` cancels. Otherwise it gives up. For every dimension `n` and prime modulus `q`,
a uniform `n × n` matrix over `ZMod q` is invertible with probability at least `1 / 4`, so both
reductions preserve advantage and success probability up to a constant factor of `4`.

Both `reduceNormalDecision` and `reduceNormalSearch` are certified as uniform strict PPT programs
(`isPPTOn_reduceNormalDecision`, `isPPT_reduceNormalDecision`, `isPPTOn_reduceNormalSearch`,
`isPPT_reduceNormalSearch`) by realizing `gaussInv?` via polynomial-time Gauss–Jordan elimination
over `ZMod q` with modular inversion via Fermat's little theorem (`powMod q x (q - 2)`), for any
unary polynomial-time dimension schedules `n, m` and binary polynomial-time prime modulus `q`. In
the asymptotic normal-form theorems, `n κ` and `m κ` are inferred directly from the framed matrix
word, so only binary polynomial-time computability of `q` is needed.

## Main definitions

* `Cslib.Crypto.PrimeLWE.decodeZModRows`, `Cslib.Crypto.PrimeLWE.encodeNatRows`: computable
  residue-matrix codecs shared with search-to-decision.
* `Cslib.Crypto.PrimeLWE.inferredDim`, `Cslib.Crypto.PrimeLWE.inferredSamples`: computable matrix
  dimension and sample-count extractors from `encMatrix`-framed inputs.
* `Cslib.Crypto.PrimeLWE.prepareNormalWord`, `Cslib.Crypto.PrimeLWE.recoverNormalSearchWord`:
  computable sample transformation and secret recovery on framed words.
* `Cslib.Crypto.PrimeLWE.reduceNormalDecision`, `Cslib.Crypto.PrimeLWE.normalDecisionReduction`:
  sample-transformation reductions for Decision LWE (fixed-dimension and parameter-inferring).
* `Cslib.Crypto.PrimeLWE.reduceNormalSearch`, `Cslib.Crypto.PrimeLWE.normalSearchReduction`:
  sample-transformation and secret-recovery reductions for Search LWE (fixed-dimension and
  parameter-inferring).

## Main results

* `Cslib.Crypto.PrimeLWE.computableInPolyTime_decodeZModRows`,
  `Cslib.Crypto.PrimeLWE.computableInPolyTime_encodeNatRows`,
  `Cslib.Crypto.PrimeLWE.computableInPolyTime_inferredDim`,
  `Cslib.Crypto.PrimeLWE.computableInPolyTime_inferredSamples`,
  `Cslib.Crypto.PrimeLWE.computableInPolyTime_prepareNormalWord`,
  `Cslib.Crypto.PrimeLWE.computableInPolyTime_recoverNormalSearchWord`: polynomial-time
  certificates for the matrix codecs, dimension extractors, and word-level helpers.
* `Cslib.Crypto.PrimeLWE.reduceNormalDecision_eq_prepare`,
  `Cslib.Crypto.PrimeLWE.reduceNormalSearch_eq_prepare`: equivalence identities relating the fixed
  reductions to `prepareNormalWord` and `recoverNormalSearchWord`.
* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceNormalDecision`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceNormalDecision`,
  `Cslib.Crypto.PrimeLWE.isPPT_normalDecisionReduction`: uniform strict PPT certificates for the
  normal-form decision reductions.
* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceNormalSearch`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceNormalSearch`,
  `Cslib.Crypto.PrimeLWE.isPPT_normalSearchReduction`: uniform strict PPT certificates for the
  normal-form search reductions.
* `Cslib.Crypto.PrimeLWE.decisionNormalForm`,
  `Cslib.Crypto.PrimeLWE.advantage_errorSecret_le_four_mul_normalDecisionReduction`: concrete finite
  bounds on error-secret decision-LWE advantage.
* `Cslib.Crypto.PrimeLWE.searchNormalForm`,
  `Cslib.Crypto.PrimeLWE.succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction`:
  the corresponding concrete bounds for search LWE.
* `Cslib.Crypto.PrimeLWE.decisionNormalForm_of_primeDecisionLWE`: unregistered asymptotic step
  toward normal-form decision LWE after `[Peikert2016]` §4.2.1 under standard `PrimeDecisionLWE`.
* `Cslib.Crypto.PrimeLWE.searchNormalForm_of_primeSearchLWE`: unregistered asymptotic step toward
  normal-form search LWE after `[Peikert2016]` §4.2.1 under the novel assumption `PrimeSearchLWE`.

## Source-to-Lean mapping and deviations

* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016] (February 17, 2016 author PDF),
  Section 4.2.1, unnumbered "Normal form" paragraph (printed p. 23). Both
  `decisionNormalForm_of_primeDecisionLWE` and `searchNormalForm_of_primeSearchLWE` are framed as
  unregistered asymptotic steps (no `CslibFrontierResults/` registration is claimed):
  1. **Prime modulus vs. general integer `q`:** Peikert §4.2.1 states the transformation over an
     arbitrary modulus `q` (drawing until an invertible `n × n` block over `ℤ_q` is found), whereas
     here `q κ` is restricted to primes (`Fact (Nat.Prime (q κ))`) computable in binary polynomial
     time (`ComputableInPolyTime q encUnary encNat`).
  2. **Fixed `n κ + m κ` batch and factor-`4` abort loss vs. oracle sampling:** Peikert's oracle
     reduction draws `O(n)` samples in expectation until `n` linearly independent rows form an
     invertible block `A₁`, preserving advantage exactly; here a single fixed batch of `n κ + m κ`
     samples is transformed and singular `A₁` aborts, giving exact multiplicative factor
     `1 - δ ≥ 1 / 4` (uniform across all `n κ` and prime `q κ`).
  3. **Arbitrary noise law and uniform-secret / negligible-success assumptions:** No discrete
     Gaussian or sub-Gaussian restriction is placed on `noise κ`;
     `decisionNormalForm_of_primeDecisionLWE` rests on fixed-sample uniform-secret
     `PrimeDecisionLWE`, and `searchNormalForm_of_primeSearchLWE` rests on the novel uniform-secret
     negligible-success assumption `PrimeSearchLWE`.
  4. **Uniform classical strict PPT on framed binary encodings:** Adversaries are uniform classical
     strict PPT `ProbComp` machines (`IsPPT encBool` / `IsPPT encBits`) operating on `encMatrix`
     framed binary words, rather than oracle-access machines over `ℤ_q^n × ℤ_q` or `ℤ_q^n × 𝕋`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF).
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016] (February 17, 2016 author PDF),
  Section 4.2.1, unnumbered "Normal form" paragraph (printed p. 23), for the error-secret sample
  transformation from `n + m` uniform-secret samples to `m` error-secret samples and its
  singular-block loss.
-/

public section

namespace Cslib.Crypto.PrimeLWE
open LWE

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix

/-- Decode a framed binary matrix word into rows of residues reduced modulo `q`. -/
@[expose]
def decodeZModRows (q : ℕ) (word : List Bool) : List (List ℕ) :=
  (frames word).map fun r => (frames r).map fun w => (decodeIntBin w % (q : ℤ)).toNat

/-- Encode rows of canonical residue naturals using the same binary-integer framing as
`encMatrix`. -/
@[expose]
def encodeNatRows (rows : List (List ℕ)) : List Bool :=
  encList (encList encIntBin) (rows.map fun row => row.map Int.ofNat)

private theorem getElem?_frames : ∀ (k : ℕ) (w : List Bool),
    (frames w)[k]? =
      let u := dropDelimited^[k] w
      if u.isEmpty then none else some (undelimit u)
  | 0, [] => by simp only [frames_nil, List.getElem?_nil, Function.iterate_zero_apply,
      List.isEmpty_nil, ↓reduceIte]
  | 0, _ :: _ => by
    rw [frames_of_ne_nil (List.cons_ne_nil _ _)]
    rfl
  | k + 1, [] => by
    simpa only [frames_nil, List.getElem?_nil, Function.iterate_succ_apply,
      show dropDelimited ([] : List Bool) = [] from rfl] using getElem?_frames k []
  | k + 1, _ :: _ => by
    rw [frames_of_ne_nil (List.cons_ne_nil _ _), List.getElem?_cons_succ,
      Function.iterate_succ_apply, getElem?_frames k]

/-- Decode a vector over ZMod q. -/
def decodeZModVec (n q : ℕ) (word : List Bool) : Fin n → ZMod q :=
  let lst := (frames word).map (fun w => (decodeIntBin w : ZMod q))
  fun i => lst.getD i.val 0

/-- Compiler implementation of `decodeZModVec` scanning directly to frame `i` without allocating or
decoding other frames. -/
def decodeZModVecImpl (n q : ℕ) (word : List Bool) (i : Fin n) : ZMod q :=
  let u := dropDelimited^[i.val] word
  if u.isEmpty then 0 else (decodeIntBin (undelimit u) : ZMod q)

/-- Proved compiler replacement of `decodeZModVec` by `decodeZModVecImpl`. -/
@[csimp] theorem decodeZModVec_eq_decodeZModVecImpl :
    @decodeZModVec = @decodeZModVecImpl := by
  funext n q word i
  simp only [decodeZModVec, decodeZModVecImpl, List.getD_eq_getElem?_getD,
    List.getElem?_map, getElem?_frames]
  cases (dropDelimited^[i.val] word).isEmpty <;> rfl

/-- Decode a matrix over ZMod q. -/
def decodeMatrix (n m q : ℕ) (word : List Bool) : Matrix (Fin n) (Fin m) (ZMod q) :=
  let lstlst := (frames word).map (fun r => (frames r).map (fun w => (decodeIntBin w : ZMod q)))
  fun i j => (lstlst.getD i.val []).getD j.val 0

/-- Compiler implementation of `decodeMatrix` scanning directly to row `i` and column `j` without
splitting or decoding other entries. -/
def decodeMatrixImpl (n m q : ℕ) (word : List Bool) (i : Fin n) (j : Fin m) : ZMod q :=
  let r := dropDelimited^[i.val] word
  if r.isEmpty then 0
  else
    let u := dropDelimited^[j.val] (undelimit r)
    if u.isEmpty then 0 else (decodeIntBin (undelimit u) : ZMod q)

/-- Proved compiler replacement of `decodeMatrix` by `decodeMatrixImpl`. -/
@[csimp] theorem decodeMatrix_eq_decodeMatrixImpl :
    @decodeMatrix = @decodeMatrixImpl := by
  funext n m q word i j
  simp only [decodeMatrix, decodeMatrixImpl, List.getD_eq_getElem?_getD,
    List.getElem?_map, getElem?_frames]
  cases (dropDelimited^[i.val] word).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
      List.getElem?_map, getElem?_frames]
    cases (dropDelimited^[j.val] (undelimit (dropDelimited^[i.val] word))).isEmpty <;> rfl
  · rfl

/-- The inverse of a square matrix over `ZMod q`, or `none` when it is singular.
Specified algebraically via determinant and adjugate; `isPPTOn_reduceNormalDecision` and
`isPPTOn_reduceNormalSearch` realize this operation in polynomial time via Gauss–Jordan elimination
over `ZMod q`. -/
def gaussInv? {n q : ℕ} [Fact (Nat.Prime q)] (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    Option (Matrix (Fin n) (Fin n) (ZMod q)) :=
  let d := A.det
  if d = 0 then none
  else some (d⁻¹ • A.adjugate)

theorem gaussInv?_eq_some_inv {n q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    A.det ≠ 0 ↔ gaussInv? A = some A⁻¹ := by
  dsimp only [gaussInv?]
  split_ifs with h <;> simp [Matrix.inv_def, h, Ring.inverse_eq_inv A.det]

private theorem gaussInv?_eq {n q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    gaussInv? A = if A.det = 0 then none else some A⁻¹ := by
  if h : A.det = 0 then simp [gaussInv?, h] else simpa [h] using (gaussInv?_eq_some_inv A).mp h

/-- Build the initial Gauss-Jordan state `(true, [A | I])` of shape `n × (n + n)` with entries
reduced modulo `q`, or `(false, [])` if `q = 0`. -/
private def gaussInitRows (n q : ℕ) (Arows : List (List ℕ)) : Bool × List (List ℕ) :=
  if decide (q = 0) then (false, [])
  else
    (true, (List.range n).map fun i =>
      let row := Arows.getD i []
      ((List.range n).map fun j => row.getD j 0 % q) ++
        ((List.range n).map fun j => if i = j then 1 % q else 0))

/-- Candidate pivot row indices `i ∈ [k, n)` whose entry in column `k` is nonzero. -/
private def gaussPivots (n k : ℕ) (M : List (List ℕ)) : List ℕ :=
  (List.range n).filter fun i => decide (k ≤ i) && decide ((M.getD i []).getD k 0 ≠ 0)

/-- Swap pivot row `p` into row `k`, scale it by `powMod q piv (q - 2)`, and clear column `k` in
every other row of an `n × (n + n)` augmented residue matrix modulo `q`. -/
private def gaussElimRows (n q k p : ℕ) (M : List (List ℕ)) : List (List ℕ) :=
  let pivRow := M.getD p []
  let invPiv := powMod q (pivRow.getD k 0) (q - 2)
  let scaledPiv := (List.range (n + n)).map fun c => (pivRow.getD c 0 * invPiv) % q
  (List.range n).map fun i =>
    if i = k then scaledPiv
    else
      let srcRow := if i = p then M.getD k [] else M.getD i []
      let factor := srcRow.getD k 0
      (List.range (n + n)).map fun c =>
        (srcRow.getD c 0 + (q - (factor * scaledPiv.getD c 0) % q)) % q

/-- One Gauss-Jordan elimination step at column `k` on the augmented `n × (n + n)` matrix state
`(ok, M)` modulo `q`. -/
private def gaussStepRows (par : ℕ × ℕ) (acc : Bool × List (List ℕ)) (k : ℕ) :
    Bool × List (List ℕ) :=
  if !acc.1 || decide (par.2 = 0) then (false, [])
  else
    let pivots := gaussPivots par.1 k acc.2
    if pivots.isEmpty then (false, [])
    else (true, gaussElimRows par.1 par.2 k (pivots.headD 0) acc.2)

/-- Gauss-Jordan inversion of an `n × n` residue matrix modulo `q`, returning `(true, A⁻¹)` when
every column finds a pivot and `(false, [])` otherwise. -/
private def gaussInvRows (n q : ℕ) (Arows : List (List ℕ)) : Bool × List (List ℕ) :=
  let res := (List.range n).foldl (gaussStepRows (n, q)) (gaussInitRows n q Arows)
  if res.1 then (true, res.2.map fun row => row.drop n) else (false, [])

/-- Shape and residue-range invariant for the Gauss-Jordan fold state. -/
private def AugInv (n q : ℕ) (acc : Bool × List (List ℕ)) : Prop :=
  (acc.1 = false ∧ acc.2 = []) ∨
  (acc.1 = true ∧ 0 < q ∧ acc.2.length = n ∧
    ∀ row ∈ acc.2, row.length = n + n ∧ ∀ v ∈ row, v < q)

private theorem natCast_sum_map_range_mod {n q : ℕ} (f : ℕ → ℕ) :
    ((((List.range n).map fun r => f r % q).sum : ℕ) : ZMod q) =
      ∑ r : Fin n, (f r.val : ZMod q) := by
  rw [List.sum_map_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ => ZMod.natCast_mod (f r.val) q

private theorem augInv_gaussInitRows (n q : ℕ) (Arows : List (List ℕ)) :
    AugInv n q (gaussInitRows n q Arows) := by
  by_cases hq : q = 0
  · simp [AugInv, gaussInitRows, hq]
  · have hqp : 0 < q := Nat.pos_of_ne_zero hq
    refine Or.inr ⟨by simp [gaussInitRows, hq], hqp, by simp [gaussInitRows, hq], ?_⟩
    simp only [gaussInitRows, hq, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.mem_map, List.mem_range, forall_exists_index, and_imp]
    rintro _ i _ rfl
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Nat.mod_lt _ hqp
    · split_ifs
      · exact Nat.mod_lt _ hqp
      · exact hqp

private theorem augInv_gaussStepRows (n q : ℕ) (acc : Bool × List (List ℕ)) (k : ℕ) :
    AugInv n q (gaussStepRows (n, q) acc k) := by
  dsimp only [gaussStepRows]
  split_ifs with hbad _
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hq : 0 < q := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
      exact Nat.pos_of_ne_zero hbad.2
    refine Or.inr ⟨rfl, hq, by rw [gaussElimRows, List.length_map, List.length_range],
      fun _ hrow => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (by simpa only [gaussElimRows] using hrow)
    split_ifs <;>
      exact ⟨by rw [List.length_map, List.length_range], fun v hv => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.mod_lt _ hq⟩

/-! ### Algebraic correctness of Gauss-Jordan inversion -/

section GaussCorrectness

variable {n q : ℕ} [Fact (Nat.Prime q)]

private def leftMat (n q : ℕ) (M : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod q) :=
  fun i j => ((M.getD i.val []).getD j.val 0 : ZMod q)

private def rightMat (n q : ℕ) (M : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod q) :=
  fun i j => ((M.getD i.val []).getD (n + j.val) 0 : ZMod q)

private def GaussStateInv (n q : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod q))
    (k : ℕ) (acc : Bool × List (List ℕ)) : Prop :=
  AugInv n q acc ∧
    (acc.1 = false → A.det = 0) ∧
    (acc.1 = true →
      rightMat n q acc.2 * A = leftMat n q acc.2 ∧
      (rightMat n q acc.2).det ≠ 0 ∧
      ∀ i r : Fin n, r.val < k → leftMat n q acc.2 i r = if i = r then 1 else 0)

private theorem gaussStateInv_init (A : Matrix (Fin n) (Fin n) (ZMod q)) (Arows : List (List ℕ))
    (hA : ∀ i j : Fin n, ((Arows.getD i.val []).getD j.val 0 : ZMod q) = A i j) :
    GaussStateInv n q A 0 (gaussInitRows n q Arows) := by
  have hq : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hL : leftMat n q (gaussInitRows n q Arows).2 = A := Matrix.ext fun i j => by
    simp only [leftMat, gaussInitRows, hq, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.getD_map_range _ _ i.isLt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [j.isLt])]
    simpa [List.getD_eq_getElem?_getD, ZMod.natCast_mod] using hA i j
  have hR : rightMat n q (gaussInitRows n q Arows).2 = 1 := Matrix.ext fun i j => by
    simp only [rightMat, gaussInitRows, hq, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.getD_map_range _ _ i.isLt, List.getD_eq_getElem?_getD, Matrix.one_apply]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left]
    simp [Fin.val_inj, ZMod.natCast_mod]
  refine ⟨augInv_gaussInitRows n q Arows, fun h => by simp [gaussInitRows, hq] at h,
    fun _ => ⟨by simp [hL, hR], by simp [hR], fun _ _ hr => (Nat.not_lt_zero _ hr).elim⟩⟩

private theorem det_eq_zero_of_no_pivot {A B C : Matrix (Fin n) (Fin n) (ZMod q)} {j : Fin n}
    (hCA : C * A = B) (hC : C.det ≠ 0)
    (hpre : ∀ i r : Fin n, r.val < j.val → B i r = if i = r then 1 else 0)
    (hcol : ∀ i : Fin n, j.val ≤ i.val → B i j = 0) : A.det = 0 := by
  let v : Fin n → ZMod q := fun r => if r < j then B r j else if r = j then -1 else 0
  have hBv : B *ᵥ v = 0 := funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl fun r hr =>
      show B i r * v r = if r = i ∧ i < j then B i j else 0 by
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        by_cases hlt : r < j
        · rcases eq_or_ne r i with rfl | hri <;> simp [v, hpre _ r hlt, Ne.symm, *]
        · simp [v, hlt, hrj, show ¬ (r = i ∧ i < j) from fun ⟨h, hi⟩ => hlt (h ▸ hi)]]
    by_cases hi : i < j
    · simp [v, hi, Finset.mem_erase.mpr ⟨ne_of_lt hi, Finset.mem_univ i⟩]
    · simp [v, hi, hcol i (not_lt.mp hi)]
  by_contra hA
  have hv0 : v = 0 := by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul B
      (isUnit_iff_ne_zero.mpr (by rw [← hCA, Matrix.det_mul]; exact mul_ne_zero hC hA)),
      ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  exact neg_ne_zero.mpr (one_ne_zero (α := ZMod q)) (by simpa [v] using congrFun hv0 j)

private theorem exists_unit_mul_gaussStep (B : Matrix (Fin n) (Fin n) (ZMod q)) (j p : Fin n)
    (hp : B p j ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) (ZMod q), U.det ≠ 0 ∧
      ∀ (M : Matrix (Fin n) (Fin n) (ZMod q)) (i c : Fin n),
        (U * M) i c =
          if i = j then M p c * (B p j)⁻¹
          else M (Equiv.swap j p i) c - B (Equiv.swap j p i) j * (M p c * (B p j)⁻¹) := by
  let P : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.of fun i r => if r = Equiv.swap j p i then 1 else 0
  let D : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.diagonal fun i => if i = j then (B p j)⁻¹ else 1
  let N : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.of fun i r => if r = j ∧ i ≠ j then B (Equiv.swap j p i) j else 0
  have hPdet : P.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse (B := P) (Matrix.ext fun i c => by
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self, eq_comm])).ne_zero
  have hDdet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      split_ifs <;> simp only [inv_ne_zero hp, one_ne_zero, ne_eq, not_false_eq_true]
  have hNN : N * N = 0 := Matrix.ext fun i c => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun r _ => by
      by_cases hr : r = j <;>
        simp only [N, Matrix.of_apply, hr, ne_eq, not_true_eq_false, and_false, false_and,
          ↓reduceIte, mul_zero, zero_mul]
  have hLdet : (1 - N).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse (B := 1 + N) (by
    rw [add_mul, one_mul, mul_sub, mul_one, hNN, sub_zero, sub_add_cancel])).ne_zero
  have hDPM (M : Matrix (Fin n) (Fin n) (ZMod q)) (i c : Fin n) :
      (D * (P * M)) i c = if i = j then (B p j)⁻¹ * M p c else M (Equiv.swap j p i) c := by
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [P, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    split_ifs with hi
    · rw [hi, Equiv.swap_apply_left]
    · rfl
  refine ⟨(1 - N) * (D * P), (Matrix.det_mul (1 - N) (D * P)).symm ▸ mul_ne_zero hLdet
      ((Matrix.det_mul D P).symm ▸ mul_ne_zero hDdet hPdet), fun M i c => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    hDPM, Matrix.mul_apply,
    Finset.sum_eq_single j (fun r _ hr => by simp only [N, Matrix.of_apply, hr, false_and,
      ↓reduceIte, zero_mul]) (fun h => (h (Finset.mem_univ j)).elim), hDPM]
  by_cases hi : i = j <;>
    simp only [N, Matrix.of_apply, hi, ne_eq, not_true_eq_false, not_false_eq_true, and_false,
      and_self, ↓reduceIte, zero_mul, sub_zero, mul_comm (B p j)⁻¹]

private theorem gaussElimRows_entry {M : List (List ℕ)} {j p : Fin n}
    (hp_lt_q : (M.getD p.val []).getD j.val 0 < q) (hp_nz : leftMat n q M p j ≠ 0)
    (i : Fin n) (c : ℕ) (hc : c < n + n) :
    (((gaussElimRows n q j.val p.val M).getD i.val []).getD c 0 : ZMod q) =
      if i = j then (((M.getD p.val []).getD c 0 : ℕ) : ZMod q) * (leftMat n q M p j)⁻¹
      else (((M.getD (Equiv.swap j p i).val []).getD c 0 : ℕ) : ZMod q) -
        leftMat n q M (Equiv.swap j p i) j *
          ((((M.getD p.val []).getD c 0 : ℕ) : ZMod q) * (leftMat n q M p j)⁻¹) := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  have hinvPiv : (powMod q ((M.getD p.val []).getD j.val 0) (q - 2) : ZMod q) =
      (leftMat n q M p j)⁻¹ := by
    rw [← ZMod.val_natCast_of_lt hp_lt_q]
    exact powMod_sub_two_zmod (leftMat n q M p j) hp_nz
  let scaledPiv : List ℕ := (List.range (n + n)).map fun c' =>
    ((M.getD p.val []).getD c' 0 * powMod q ((M.getD p.val []).getD j.val 0) (q - 2)) % q
  have hscaled : (scaledPiv.getD c 0 : ZMod q) =
      (((M.getD p.val []).getD c 0 : ℕ) : ZMod q) * (leftMat n q M p j)⁻¹ := by
    simp only [scaledPiv, List.getD_map_range _ _ hc, ZMod.natCast_mod, Nat.cast_mul, hinvPiv]
  rw [gaussElimRows, List.getD_map_range _ _ i.isLt]
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte] using hscaled
  · have hsrc : (if i = p then M.getD j.val [] else M.getD i.val []) =
        M.getD (Equiv.swap j p i).val [] := by
      by_cases hip : i = p
      · subst hip
        simp [Equiv.swap_apply_right]
      · simp [hip, Equiv.swap_apply_of_ne_of_ne hij hip]
    simp only [Fin.val_inj, hij, ↓reduceIte, hsrc, List.getD_map_range _ _ hc]
    rw [← Nat.add_sub_assoc (Nat.mod_lt _ hqp).le, ZMod.natCast_add_sub_mod_eq_sub, Nat.cast_mul,
      ZMod.natCast_mod, Nat.cast_mul, hinvPiv]
    rfl

private theorem gaussPivots_headD_spec {M : List (List ℕ)} {k : ℕ} (hk : k < n)
    (hMlen : M.length = n) (hMrows : ∀ row ∈ M, row.length = n + n ∧ ∀ v ∈ row, v < q)
    (hne : (gaussPivots n k M).isEmpty = false) :
    ∃ (hp_lt : (gaussPivots n k M).headD 0 < n),
      k ≤ (gaussPivots n k M).headD 0 ∧
      (M.getD ((gaussPivots n k M).headD 0) []).getD k 0 < q ∧
      leftMat n q M ⟨(gaussPivots n k M).headD 0, hp_lt⟩ ⟨k, hk⟩ ≠ 0 := by
  set pIdx := (gaussPivots n k M).headD 0
  have hp_mem : pIdx ∈ gaussPivots n k M := by
    cases h : gaussPivots n k M <;> simp_all [pIdx]
  simp only [gaussPivots, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hp_mem
  obtain ⟨hp_lt, hp_ge, hp_nz_nat⟩ := hp_mem
  obtain ⟨hrlen, hrlt⟩ := hMrows (M[pIdx]'(by omega)) (List.getElem_mem _)
  have hp_lt_q : (M.getD pIdx []).getD k 0 < q := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pIdx < M.length),
      Option.getD_some, List.getElem?_eq_getElem (by omega : k < (M[pIdx]'(by omega)).length)] using
      hrlt _ (List.getElem_mem (by omega : k < (M[pIdx]'(by omega)).length))
  exact ⟨hp_lt, hp_ge, hp_lt_q, fun h0 => hp_nz_nat <| by
    simpa only [leftMat, ZMod.val_natCast_of_lt hp_lt_q, ZMod.val_zero] using congrArg ZMod.val h0⟩

private theorem gaussStateInv_step {A : Matrix (Fin n) (Fin n) (ZMod q)} {k : ℕ} (hk : k < n)
    {acc : Bool × List (List ℕ)} (hacc : GaussStateInv n q A k acc) :
    GaussStateInv n q A (k + 1) (gaussStepRows (n, q) acc k) := by
  have hq : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  cases ha : acc.1 with
  | false =>
    exact ⟨augInv_gaussStepRows n q acc k, fun _ => hacc.2.1 ha, fun h => by
      simp only [gaussStepRows, ha, Bool.not_false, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true] at h⟩
  | true =>
    obtain ⟨hCA, hCdet, hpre⟩ := hacc.2.2 ha
    obtain ⟨_, _, hMlen, hMrows⟩ :=
      hacc.1.resolve_left (fun h => Bool.false_ne_true (h.1.symm.trans ha))
    cases hne : (gaussPivots n k acc.2).isEmpty with
    | true =>
      have hstep : gaussStepRows (n, q) acc k = (false, []) := by
        simp only [gaussStepRows, ha, hq, decide_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hne]
      refine ⟨augInv_gaussStepRows n q acc k, fun _ =>
        det_eq_zero_of_no_pivot (j := ⟨k, hk⟩) hCA hCdet hpre fun i hi => ?_,
        fun h => (Bool.false_ne_true ((congrArg Prod.fst hstep).symm.trans h)).elim⟩
      have hnm : i.val ∉ gaussPivots n k acc.2 := (List.isEmpty_iff.mp hne) ▸ List.not_mem_nil
      simp only [gaussPivots, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, not_and, not_not] at hnm
      rw [leftMat, hnm i.isLt hi, Nat.cast_zero]
    | false =>
      obtain ⟨hp_lt, hp_ge, hp_lt_q, hp_nz⟩ := gaussPivots_headD_spec hk hMlen hMrows hne
      let j : Fin n := ⟨k, hk⟩
      let p : Fin n := ⟨(gaussPivots n k acc.2).headD 0, hp_lt⟩
      obtain ⟨U, hUdet, hUM⟩ := exists_unit_mul_gaussStep (leftMat n q acc.2) j p hp_nz
      have hstep : gaussStepRows (n, q) acc k = (true, gaussElimRows n q j.val p.val acc.2) := by
        simp only [gaussStepRows, ha, hq, decide_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hne, j, p]
      have hL' : leftMat n q (gaussStepRows (n, q) acc k).2 = U * leftMat n q acc.2 :=
        Matrix.ext fun i c => (congrArg Prod.snd hstep) ▸
          (gaussElimRows_entry hp_lt_q hp_nz i c.val (by omega)).trans
            (hUM (leftMat n q acc.2) i c).symm
      have hR' : rightMat n q (gaussStepRows (n, q) acc k).2 = U * rightMat n q acc.2 :=
        Matrix.ext fun i c => (congrArg Prod.snd hstep) ▸
          (gaussElimRows_entry hp_lt_q hp_nz i (n + c.val) (by omega)).trans
            (hUM (rightMat n q acc.2) i c).symm
      refine ⟨augInv_gaussStepRows n q acc k,
        fun h => (Bool.false_ne_true (h.symm.trans (congrArg Prod.fst hstep))).elim,
        fun _ => ⟨by rw [hL', hR', Matrix.mul_assoc, hCA],
          (hR' ▸ Matrix.det_mul U (rightMat n q acc.2)).symm ▸ mul_ne_zero hUdet hCdet,
          fun i r hr => ?_⟩⟩
      rw [hL', hUM]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
      · have hrj : r ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt hrlt)
        have hrp : r ≠ p := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hrlt hp_ge))
        have hpr : leftMat n q acc.2 p r = 0 := by rw [hpre p r hrlt, ite_eq_right hrp.symm]
        by_cases hij : i = j
        · rw [ite_eq_left hij, hpr, zero_mul, ite_eq_right (hij ▸ hrj.symm)]
        · have hiff : Equiv.swap j p i = r ↔ i = r := by
            simpa only [Equiv.swap_apply_of_ne_of_ne hrj hrp] using
              (Equiv.swap j p).apply_eq_iff_eq (x := i) (y := r)
          rw [ite_eq_right hij, hpr, zero_mul, mul_zero, sub_zero, hpre _ r hrlt]
          exact if_congr hiff rfl rfl
      · obtain rfl : r = j := Fin.ext hreq
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left hij, mul_inv_cancel₀ hp_nz]
        · rw [ite_eq_right hij, ite_eq_right hij, mul_inv_cancel₀ hp_nz, mul_one, sub_self]

private theorem gaussStateInv_foldl (A : Matrix (Fin n) (Fin n) (ZMod q)) (Arows : List (List ℕ))
    (hA : ∀ i j : Fin n, ((Arows.getD i.val []).getD j.val 0 : ZMod q) = A i j) :
    ∀ k ≤ n, GaussStateInv n q A k
      ((List.range k).foldl (gaussStepRows (n, q)) (gaussInitRows n q Arows))
  | 0, _ => gaussStateInv_init A Arows hA
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact gaussStateInv_step hk (gaussStateInv_foldl A Arows hA k (Nat.le_of_succ_le hk))

private theorem gaussInvRows_spec (A : Matrix (Fin n) (Fin n) (ZMod q)) (Arows : List (List ℕ))
    (hA : ∀ i j : Fin n, ((Arows.getD i.val []).getD j.val 0 : ZMod q) = A i j) :
    (gaussInvRows n q Arows).1 = decide (A.det ≠ 0) ∧
      (A.det ≠ 0 →
        (gaussInvRows n q Arows).2.length = n ∧
        (∀ row ∈ (gaussInvRows n q Arows).2, row.length = n ∧ ∀ v ∈ row, v < q) ∧
        ∀ i j : Fin n, (((gaussInvRows n q Arows).2.getD i.val []).getD j.val 0 : ZMod q) =
          A⁻¹ i j) := by
  have hinv := gaussStateInv_foldl A Arows hA n le_rfl
  set res := (List.range n).foldl (gaussStepRows (n, q)) (gaussInitRows n q Arows)
  cases hres : res.1 with
  | false =>
    exact ⟨by simp [gaussInvRows, res, hres, hinv.2.1 hres], fun h => (h (hinv.2.1 hres)).elim⟩
  | true =>
    obtain ⟨hCA, _, hB1⟩ := hinv.2.2 hres
    have hCA1 : rightMat n q res.2 * A = 1 :=
      hCA.trans (Matrix.ext fun i j => by simpa [Matrix.one_apply] using hB1 i j j.isLt)
    have hdet : A.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hCA1).ne_zero
    obtain ⟨_, _, hlen, hrows⟩ := hinv.1.resolve_left (by simp [hres])
    refine ⟨by simp [gaussInvRows, res, hres, hdet], fun _ =>
      ⟨by simp [gaussInvRows, res, hres, hlen], fun _ hrow => ?_, fun i j => ?_⟩⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [gaussInvRows, res, hres] using hrow)
      exact ⟨by simp [(hrows r hr).1], fun v hv => (hrows r hr).2 v (List.mem_of_mem_drop hv)⟩
    · rw [Matrix.inv_eq_left_inv hCA1, rightMat]
      simp [gaussInvRows, res, hres, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.val < res.2.length)]

end GaussCorrectness

private def lookupMatrixVec {n q : ℕ}
    (tbl : Vector (Vector (ZMod q) n) n) (i j : Fin n) : ZMod q :=
  (tbl[i.val]'i.isLt)[j.val]'j.isLt

/-- Compiler implementation of `gaussInv?` via `O(n^3)` Gauss-Jordan elimination (`gaussInvRows`),
materializing the inverse into a 2D `Vector` table so entry lookups run in `O(1)`. -/
def gaussInvImpl {n q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    Option (Matrix (Fin n) (Fin n) (ZMod q)) :=
  let Arows : List (List ℕ) :=
    (List.finRange n).map fun i => (List.finRange n).map fun j => (A i j).val
  let res := gaussInvRows n q Arows
  if res.1 then
    let tbl : Vector (Vector (ZMod q) n) n :=
      Vector.ofFn fun i =>
        let row := res.2.getD i.val []
        Vector.ofFn fun j => (row.getD j.val 0 : ZMod q)
    some (lookupMatrixVec tbl)
  else
    none

/-- Proved compiler replacement of `gaussInv?` by `gaussInvImpl`. -/
@[csimp] theorem gaussInv?_eq_gaussInvImpl : @gaussInv? = @gaussInvImpl := by
  funext n q _ A
  have hA (i j : Fin n) :
      ((((List.finRange n).map fun r =>
        (List.finRange n).map fun c => (A r c).val).getD i.val []).getD j.val 0 : ZMod q) =
        A i j := by
    simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt]
  obtain ⟨hflag, hsome⟩ := gaussInvRows_spec A _ hA
  rw [gaussInv?_eq, gaussInvImpl]
  dsimp only
  rw [hflag]
  by_cases hdet : A.det = 0
  · simp [hdet]
  · simp only [hdet, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine congrArg some (Matrix.ext fun i j => ?_)
    simpa [lookupMatrixVec] using ((hsome hdet).2.2 i j).symm

/-- Extract the top block. -/
def topBlock {m n q : ℕ}
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q) :=
  fun i j => A (Fin.castAdd m i) j

/-- Extract the bottom block. -/
def bottomBlock {m n q : ℕ}
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) : Matrix (Fin m) (Fin n) (ZMod q) :=
  fun i j => A (Fin.natAdd n i) j

/-- Extract the top `n` elements. -/
def topVec {m n q : ℕ} (b : Fin (n + m) → ZMod q) : Fin n → ZMod q :=
  fun i => b (Fin.castAdd m i)

/-- Extract the bottom `m` elements. -/
def bottomVec {m n q : ℕ} (b : Fin (n + m) → ZMod q) : Fin m → ZMod q :=
  fun i => b (Fin.natAdd n i)

/-- Transform a sample into an error-secret sample using a computed inverse `inv` of the top
block. -/
def transform {m n q : ℕ}
    (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q))
    (b : Fin (n + m) → ZMod q) :
    Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) :=
  let A2 := bottomBlock A
  let b1 := topVec b
  let b2 := bottomVec b
  let A' := -(A2 * inv)
  let b' := b2 + A' *ᵥ b1
  (A', b')

/-- Transform an augmented matrix using a computed inverse `inv` of its top block. -/
def transformAugmented {m n q : ℕ}
    (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (Ab : Matrix (Fin (n + m)) (Fin (n + 1)) (ZMod q)) :
    Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  let A := fun i j => Ab i (Fin.succ j)
  let b := fun (i : Fin (n + m)) => Ab i (0 : Fin (n + 1))
  let (A', b') := transform inv A b
  fun i => Fin.cons (b' i) (A' i)

/-- Decode a framed binary vector word once into a materialized `Array (ZMod q)` buffer. -/
private def decodeZModVecArray (q : ℕ) (word : List Bool) : Array (ZMod q) :=
  ((frames word).map fun w => (decodeIntBin w : ZMod q)).toArray

/-- Read entry `i` of a materialized `Array (ZMod q)` buffer with `0` fallback. -/
private def lookupZModVecArray {n q : ℕ} (arr : Array (ZMod q)) (i : Fin n) : ZMod q :=
  arr.getD i.val 0

private theorem lookupZModVecArray_decodeZModVecArray (n q : ℕ) (word : List Bool) :
    lookupZModVecArray (n := n) (decodeZModVecArray q word) = decodeZModVec n q word := by
  funext i
  simp [lookupZModVecArray, decodeZModVecArray, decodeZModVec, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]

/-- Decode a framed binary matrix word once into a materialized `Array (Array (ZMod q))` buffer. -/
private def decodeMatrixArray (q : ℕ) (word : List Bool) : Array (Array (ZMod q)) :=
  ((frames word).map fun r => decodeZModVecArray q r).toArray

/-- Read entry `(i, j)` of a materialized `Array (Array (ZMod q))` buffer with `0` fallback. -/
private def lookupMatrixArray {n m q : ℕ}
    (arr : Array (Array (ZMod q))) (i : Fin n) (j : Fin m) : ZMod q :=
  (arr.getD i.val #[]).getD j.val 0

private theorem lookupMatrixArray_decodeMatrixArray (n m q : ℕ) (word : List Bool) :
    lookupMatrixArray (n := n) (m := m) (decodeMatrixArray q word) =
      decodeMatrix n m q word := by
  ext i j
  simp only [lookupMatrixArray, decodeMatrixArray, decodeZModVecArray, decodeMatrix,
    Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray,
    List.getElem?_map]
  cases (frames word)[i.val]? <;> simp

/-- Finite sample-transformation caller for Decision LWE in normal form. -/
def reduceNormalDecision {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool)
    (word : List Bool) : ProbComp Bool := do
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A := fun i j => Ab i (Fin.succ j)
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure false
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    adversary word'

/-- Compiler implementation of `reduceNormalDecision` materializing the decoded input matrix once
into an `Array (Array (ZMod q))` buffer and inverting the top block via `gaussInvImpl`. -/
def reduceNormalDecisionImpl {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool)
    (word : List Bool) : ProbComp Bool := do
  let AbArr := decodeMatrixArray q word
  let Ab := lookupMatrixArray (n := n + m) (m := n + 1) AbArr
  let A := fun i j => Ab i (Fin.succ j)
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure false
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    adversary word'

/-- Proved compiler replacement of `reduceNormalDecision` by `reduceNormalDecisionImpl`. -/
@[csimp] theorem reduceNormalDecision_eq_reduceNormalDecisionImpl :
    @reduceNormalDecision = @reduceNormalDecisionImpl := by
  funext n m q _ adversary word
  simp only [reduceNormalDecision, reduceNormalDecisionImpl, lookupMatrixArray_decodeMatrixArray]

/-- Finite sample-transformation caller for Search LWE in normal form. -/
def reduceNormalSearch {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool))
    (word : List Bool) : ProbComp (List Bool) := do
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A := fun i j => Ab i (Fin.succ j)
  let b := fun (i : Fin (n + m)) => Ab i (0 : Fin (n + 1))
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure []
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    let guessWord ← adversary word'
    let e1 := decodeZModVec n q guessWord
    let b1 := topVec b
    let s := inv *ᵥ (b1 - e1)
    pure (encZModVec n q s)

/-- Compiler implementation of `reduceNormalSearch` materializing decoded matrix and vector inputs
once into concrete `Array` buffers and inverting the top block via `gaussInvImpl`. -/
def reduceNormalSearchImpl {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool))
    (word : List Bool) : ProbComp (List Bool) := do
  let AbArr := decodeMatrixArray q word
  let Ab := lookupMatrixArray (n := n + m) (m := n + 1) AbArr
  let A := fun i j => Ab i (Fin.succ j)
  let b := fun (i : Fin (n + m)) => Ab i (0 : Fin (n + 1))
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure []
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    let guessWord ← adversary word'
    let e1Arr := decodeZModVecArray q guessWord
    let e1 := lookupZModVecArray (n := n) e1Arr
    let b1 := topVec b
    let s := inv *ᵥ (b1 - e1)
    pure (encZModVec n q s)

/-- Proved compiler replacement of `reduceNormalSearch` by `reduceNormalSearchImpl`. -/
@[csimp] theorem reduceNormalSearch_eq_reduceNormalSearchImpl :
    @reduceNormalSearch = @reduceNormalSearchImpl := by
  funext n m q _ adversary word
  simp only [reduceNormalSearch, reduceNormalSearchImpl, lookupMatrixArray_decodeMatrixArray,
    lookupZModVecArray_decodeZModVecArray]

/-! ### Correctness of the reductions -/

section Proofs

variable {n m q : ℕ} [Fact (Nat.Prime q)]

omit [Fact (Nat.Prime q)] in
/-- Decoding inverts the vector encoding. -/
theorem decodeZModVec_encZModVec (v : Fin n → ZMod q) :
    decodeZModVec n q (encZModVec n q v) = v := by
  funext i
  simp only [decodeZModVec, encZModVec, encZMod, Function.Embedding.coeFn_mk, frames_encList,
    List.map_map, Function.comp_def, decodeIntBin_encIntBin, ZMod.intCast_zmod_cast]
  simp

omit [Fact (Nat.Prime q)] in
/-- Decoding inverts the matrix encoding. -/
theorem decodeMatrix_encMatrix (M : Matrix (Fin n) (Fin m) (ZMod q)) :
    decodeMatrix n m q (encMatrix n m q M) = M := by
  funext i j
  simp only [decodeMatrix, encMatrix, encZMod, Function.Embedding.coeFn_mk, frames_encList,
    List.map_map, Function.comp_def, decodeIntBin_encIntBin, ZMod.intCast_zmod_cast]
  simp

omit [Fact (Nat.Prime q)] in
private theorem publicMatrix_tail {k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin k → ZMod q) :
    (fun i j => publicMatrix A s e i (Fin.succ j)) = A := by
  funext i j
  simp [publicMatrix]

private theorem publicMatrix_head {k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin k → ZMod q) :
    (fun i => publicMatrix A s e i 0) = A *ᵥ s + e := by
  funext i
  simp [publicMatrix]

private theorem transformAugmented_publicMatrix (A : Matrix (Fin (n + m)) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q) (h : (topBlock A).det ≠ 0) :
    transformAugmented (topBlock A)⁻¹ (publicMatrix A s e) =
      publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e) := by
  have key : bottomVec (A *ᵥ s + e) + (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec (A *ᵥ s + e) =
      (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec e + bottomVec e := by
    change bottomBlock A *ᵥ s + bottomVec e +
        (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ (topBlock A *ᵥ s + topVec e) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one, Matrix.neg_mulVec]
    abel
  simp only [transformAugmented, transform, publicMatrix_tail, publicMatrix_head, key]
  rfl

/-- The common shape of both reductions: drawing a full sample and giving up on a singular top
block is drawing the top block first, then an error-secret sample when the block is invertible. -/
private theorem bind_split {β : Type*} (noise : PMF (ZMod q)) (μ : PMF β)
    (K : Matrix (Fin m) (Fin n) (ZMod q) → (Fin n → ZMod q) → (Fin m → ZMod q) → PMF Bool) :
    (μ.bind fun _ => (PMF.uniformOfFintype (Matrix (Fin (n + m)) (Fin n) (ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin (n + m) => noise).bind fun e =>
        if (topBlock A).det = 0 then PMF.pure false else
          K (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e)) =
    (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
      if A1.det = 0 then PMF.pure false else
        (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
            (PMF.pi fun _ : Fin m => noise).bind fun e2 => K A' e1 e2 := by
  let stack : Matrix (Fin n) (Fin n) (ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) ≃
      Matrix (Fin (n + m)) (Fin n) (ZMod q) := Fin.appendEquiv n m
  have hpi : PMF.pi (fun _ : Fin (n + m) => noise) =
      ((PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.pi fun _ : Fin m => noise).map fun e2 => (e1, e2)).map
        fun x => Fin.append x.1 x.2 := by
    ext x
    change _ = (PMF.map (Fin.appendEquiv n m) _) x
    rw [PMF.map_equiv_apply, PMF.bind_map_prodMk_apply]
    simpa only [PMF.pi_apply, Fin.appendEquiv_symm_apply] using
      Fin.prod_univ_add fun i => noise (x i)
  have htop (A1 : Matrix (Fin n) (Fin n) (ZMod q)) (A2 : Matrix (Fin m) (Fin n) (ZMod q)) :
      topBlock (stack (A1, A2)) = A1 := Matrix.ext fun i j => congrFun (Fin.append_left _ _ i) j
  have hbot (A1 : Matrix (Fin n) (Fin n) (ZMod q)) (A2 : Matrix (Fin m) (Fin n) (ZMod q)) :
      bottomBlock (stack (A1, A2)) = A2 := Matrix.ext fun i j => congrFun (Fin.append_right _ _ i) j
  have htvec (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
      topVec (Fin.append e1 e2) = e1 := funext (Fin.append_left e1 e2)
  have hbvec (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
      bottomVec (Fin.append e1 e2) = e2 := funext (Fin.append_right e1 e2)
  rw [PMF.bind_const, hpi, ← PMF.uniformOfFintype_map_equiv stack, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm, htop, hbot, htvec, hbvec]
  refine congrArg (PMF.bind _) (funext fun A1 => ?_)
  split_ifs with h
  · simp only [PMF.bind_const]
  · have hu := isUnit_iff_ne_zero.mpr h
    rw [PMF.bind_comm (PMF.pi fun _ : Fin n => noise)]
    exact PMF.uniformOfFintype_bind_equiv
      ({ toFun := fun A2 => -(A2 * A1⁻¹), invFun := fun A2' => -(A2' * A1),
         left_inv := fun A2 => by
           simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
             Matrix.mul_one],
         right_inv := fun A2' => by
           simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
             Matrix.mul_one] } :
        Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q))
      (fun A' => (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.pi fun _ : Fin m => noise).bind fun e2 => K A' e1 e2)

omit [Fact (Nat.Prime q)] in
private theorem toReal_bind_ite_apply_true {α : Type*} (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (g : PMF Bool) :
    ((μ.bind fun a => if P a then PMF.pure false else g) true).toReal =
      (1 - (μ.toOuterMeasure {a | P a}).toReal) * (g true).toReal := by
  have hsplit : (μ.bind fun a => if P a then PMF.pure false else g) true =
      μ.toOuterMeasure {a | P a}ᶜ * g true := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by by_cases h : P a <;> simp [h]
  rw [hsplit, ENNReal.toReal_mul, eq_sub_of_add_eq' (PMF.toOuterMeasure_toReal_add_compl μ _)]

/-- With a uniform error the public matrix `[A * s + e | A]` is uniform, whatever the secret's
law. -/
private theorem bind_publicMatrix_uniform {k : ℕ} (μ : PMF (Fin n → ZMod q)) :
    (μ.bind fun s => (PMF.uniformOfFintype (Matrix (Fin k) (Fin n) (ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (ZMod q)).bind fun e =>
        PMF.pure (publicMatrix A s e)) =
      PMF.uniformOfFintype (Matrix (Fin k) (Fin (n + 1)) (ZMod q)) := by
  rw [PMF.pi_uniformOfFintype]
  simp only [uniform_bind_publicMatrix, PMF.bind_const]

private theorem uniformEnsemble_eq_realEnsemble {k : ℕ} :
    uniformEnsemble (fun _ => n) (fun _ => k) (fun _ => q) 0 =
      realEnsemble (fun _ => n) (fun _ => k) (fun _ => q)
        (fun _ => PMF.uniformOfFintype (ZMod q)) 0 := by
  simp only [uniformEnsemble, realEnsemble, publicMatrixLaw, pmf_norm, bind_publicMatrix_uniform]

private theorem uniformEnsemble_eq_realEnsembleErrorSecret {k : ℕ} :
    uniformEnsemble (fun _ => n) (fun _ => k) (fun _ => q) 0 =
      realEnsembleErrorSecret (fun _ => n) (fun _ => k) (fun _ => q)
        (fun _ => PMF.uniformOfFintype (ZMod q)) 0 := by
  simp only [uniformEnsemble, realEnsembleErrorSecret, publicMatrixLawErrorSecret, pmf_norm,
    bind_publicMatrix_uniform]

/-- Reducing uniform-secret decision LWE via `reduceNormalDecision` scales advantage by the
nonsingularity probability of the top `n × n` block. -/
private theorem advantage_reduceNormalDecision (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp Bool) :
    (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary))
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary)) : ℝ) =
      (1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal) *
      Game.advantage
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          adversary)
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary) := by
  have hgame (ν : PMF (ZMod q)) :
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => ν) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary) true).toReal =
        (1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
          {A | A.det = 0}).toReal) *
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => ν) 0)
          adversary true).toReal := by
    rw [← toReal_bind_ite_apply_true]
    congr 2
    have heval (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
        (e : Fin (n + m) → ZMod q) :
        ProbComp.eval (reduceNormalDecision (n := n) (m := m) (q := q) adversary
            (encMatrix _ _ _ (publicMatrix A s e))) =
          if (topBlock A).det = 0 then PMF.pure false else
            ProbComp.eval (adversary (encMatrix _ _ _
              (publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e)))) := by
      simp only [reduceNormalDecision, decodeMatrix_encMatrix, publicMatrix_tail, gaussInv?_eq]
      split_ifs with h
      · exact ProbComp.eval_pure false
      · simp only [transformAugmented_publicMatrix A s e h]
    simpa only [distinguishingGame_eq_bind, realEnsemble, realEnsembleErrorSecret,
      publicMatrixLaw, publicMatrixLawErrorSecret, pmf_norm, heval] using
      bind_split ν (PMF.uniformOfFintype (Fin n → ZMod q))
        (fun A' e1 e2 => ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2))))
  have hU := hgame (PMF.uniformOfFintype (ZMod q))
  rw [← uniformEnsemble_eq_realEnsemble, ← uniformEnsemble_eq_realEnsembleErrorSecret] at hU
  simp only [Game.coe_advantage, Game.coe_succProbability, hgame noise, hU, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (PMF.toOuterMeasure_toReal_le_one
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))) {A | A.det = 0}))]

/-- On real samples with an invertible top block, the search reduction recovers the secret
whenever the adversary names the error-secret sample's secret. -/
private theorem le_searchGame_reduceNormalSearch (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp (List Bool)) :
    (1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal) *
      (Game.succProbability (searchGameErrorSecret n m q noise adversary) : ℝ) ≤
      Game.succProbability
        (searchGame n (n + m) q noise
          (reduceNormalSearch (n := n) (m := m) (q := q) adversary)) := by
  simp only [Game.coe_succProbability]
  rw [← toReal_bind_ite_apply_true]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have hsplit := bind_split (n := n) (m := m) noise (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun A' e1 e2 => (ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2)))).bind
      fun g => PMF.pure (decide (g = encZModVec n q e1)))
  simp only [searchGameErrorSecret, searchGame, pmf_norm] at hsplit ⊢
  rw [← hsplit]
  refine PMF.bind_apply_mono_on_support _ _ fun s _ =>
    PMF.bind_apply_mono_on_support _ _ fun A _ =>
      PMF.bind_apply_mono_on_support _ _ fun e _ => ?_
  split_ifs with h
  · simp
  · simp only [reduceNormalSearch, decodeMatrix_encMatrix, publicMatrix_tail, publicMatrix_head,
      gaussInv?_eq, h, ↓reduceIte, transformAugmented_publicMatrix A s e h, pmf_norm]
    refine PMF.bind_apply_mono_on_support _ _ fun g _ => ?_
    rcases eq_or_ne g (encZModVec n q (topVec e)) with rfl | hg
    · have htop : topVec (A *ᵥ s + e) = topBlock A *ᵥ s + topVec e := rfl
      simp [decodeZModVec_encZModVec, htop, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
    · simp [hg]

end Proofs

/-- **Concrete finite bound for normal-form decision LWE** ([Peikert2016], §4.2.1, p. 23).
An adversary's error-secret decision-LWE advantage on `m` samples is bounded by
`reduceNormalDecision`'s uniform-secret advantage on `n + m` samples plus the probability that a
uniform `n × n` matrix over `ZMod q` is singular. See `isPPT_reduceNormalDecision` and
`decisionNormalForm_of_primeDecisionLWE` for the uniform strict PPT certificate and asymptotic
security step. -/
theorem decisionNormalForm {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)}
    (adversary : List Bool → ProbComp Bool) :
    Game.advantage
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        adversary)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary)
    ≤ Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary)) +
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  have hred := advantage_reduceNormalDecision (n := n) (m := m) noise adversary
  have h1 : (Game.advantage
      (distinguishingGame (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q)
        (fun _ => noise) 0) adversary)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        adversary) : ℝ) ≤ 1 := by exact_mod_cast Game.advantage_le_one _ _
  linarith [mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := (PMF.uniformOfFintype
    (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure {A | A.det = 0}))]

/-- **Concrete finite bound for normal-form search LWE** ([Peikert2016], §4.2.1, p. 23).
An adversary's success probability in `searchGameErrorSecret` on `m` samples is bounded by
`reduceNormalSearch`'s success probability in uniform-secret `searchGame` on `n + m` samples plus
the probability that a uniform `n × n` matrix over `ZMod q` is singular. See
`isPPT_reduceNormalSearch` and `searchNormalForm_of_primeSearchLWE` for the uniform strict PPT
certificate and asymptotic security step. -/
theorem searchNormalForm {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)}
    (adversary : List Bool → ProbComp (List Bool)) :
    Game.succProbability (searchGameErrorSecret n m q noise adversary)
    ≤ Game.succProbability (searchGame n (n + m) q noise
        (reduceNormalSearch (n := n) (m := m) (q := q) adversary)) +
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  have hS := le_searchGame_reduceNormalSearch (n := n) (m := m) noise adversary
  have h1 : (Game.succProbability (searchGameErrorSecret n m q noise adversary) : ℝ) ≤ 1 := by
    exact_mod_cast Game.succProbability_le_one _
  linarith [mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := (PMF.uniformOfFintype
    (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure {A | A.det = 0}))]

/-! ### Polynomial-time Gauss-Jordan realization and PPT witnesses -/

/-- Decode a framed binary vector word into canonical residues modulo `q`. -/
@[expose] def decodeZModVecRows (q : ℕ) (word : List Bool) : List ℕ :=
  (frames word).map fun w => (decodeIntBin w % (q : ℤ)).toNat

/-- Encode canonical residue naturals using the same binary-integer framing as `encZModVec`. -/
@[expose] def encodeNatVec (xs : List ℕ) : List Bool :=
  encList encIntBin (xs.map Int.ofNat)

/-- `decodeZModRows` is computable in polynomial time for any binary modulus `q`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_decodeZModRows {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {word : α → List Bool}
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => decodeZModRows (q a) (word a))
      input (encList (encList encNat)) :=
  ComputableInPolyTime.mapWithInput (computableInPolyTime_frames.comp hword) <|
    ComputableInPolyTime.mapWithInput
      (computableInPolyTime_frames.comp (ComputableInPolyTime.snd input encBits)) <|
      ComputableInPolyTime.intBin_emodNat'
        (computableInPolyTime_decodeIntBin.comp
          (ComputableInPolyTime.snd (encProd input encBits) encBits))
        (hq.comp ((ComputableInPolyTime.fst input encBits).comp
          (ComputableInPolyTime.fst (encProd input encBits) encBits)))

/-- `encodeNatRows` is computable in polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encodeNatRows {α : Type} {input : α ↪ List Bool}
    {rows : α → List (List ℕ)}
    (hrows : ComputableInPolyTime rows input (encList (encList encNat))) :
    ComputableInPolyTime (fun a => encodeNatRows (rows a)) input encBits :=
  (ComputableInPolyTime.mapWithInput hrows <|
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.snd input (encList encNat))
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.snd (encProd input (encList encNat)) encNat))).encoding_comp

/-- `decodeZModVecRows` is computable in polynomial time for any binary modulus `q`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_decodeZModVecRows {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {word : α → List Bool}
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => decodeZModVecRows (q a) (word a)) input (encList encNat) :=
  ComputableInPolyTime.mapWithInput (computableInPolyTime_frames.comp hword) <|
    ComputableInPolyTime.intBin_emodNat'
      (computableInPolyTime_decodeIntBin.comp (ComputableInPolyTime.snd input encBits))
      (hq.comp (ComputableInPolyTime.fst input encBits))

/-- `encodeNatVec` is computable in polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encodeNatVec {α : Type} {input : α ↪ List Bool}
    {xs : α → List ℕ}
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => encodeNatVec (xs a)) input encBits :=
  (ComputableInPolyTime.mapWithInput hxs
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.snd input encNat))).encoding_comp

/-- Entrywise cast of `decodeZModVecRows` agrees with `decodeZModVec`. -/
theorem decodeZModVecRows_getD_cast {n q : ℕ} (hq : 0 < q) (word : List Bool) (i : Fin n) :
    (((decodeZModVecRows q word).getD i.val 0 : ℕ) : ZMod q) = decodeZModVec n q word i := by
  simp only [decodeZModVecRows, decodeZModVec, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (frames word)[i.val]? with _ | w
  · simp
  · simp only [Option.map_some, Option.getD_some]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod]

private theorem decodeZModRows_getD_cast {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (i : Fin n) (j : Fin m) :
    (((decodeZModRows q word).getD i.val []).getD j.val 0 : ZMod q) =
      decodeMatrix n m q word i j := by
  simp only [decodeZModRows, decodeMatrix, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (frames word)[i.val]? with _ | r
  · simp
  · simpa [decodeZModVecRows, decodeZModVec, List.getD_eq_getElem?_getD] using
      decodeZModVecRows_getD_cast (n := m) hq r j

/-- Canonical residue vectors encode identically under `encodeNatVec` and `encZModVec`. -/
theorem encodeNatVec_eq_encZModVec {n q : ℕ} [NeZero q] (xs : List ℕ)
    (v : Fin n → ZMod q) (hlen : xs.length = n) (hlt : ∀ x ∈ xs, x < q)
    (hcast : ∀ i : Fin n, (xs.getD i.val 0 : ZMod q) = v i) :
    encodeNatVec xs = encZModVec n q v := by
  dsimp only [encodeNatVec, encZModVec, Function.Embedding.coeFn_mk]
  rw [encList_eq_encList_bits_map (enc := encIntBin),
    encList_eq_encList_bits_map (enc := encZMod q), List.map_map]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  have hc : (xs[i]'(by simpa using hi₁) : ZMod q) = v ⟨i, by simpa using hi₂⟩ := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi₁)] using
      hcast ⟨i, by simpa using hi₂⟩
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_def, encZMod,
    Function.Embedding.coeFn_mk, ZMod.cast_eq_val]
  rw [← hc, ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem (by simpa using hi₁)))]
  rfl

/-- Canonical residue row tables encode identically under `encodeNatRows` and `encMatrix`. -/
theorem encodeNatRows_eq_encMatrix {m k q : ℕ} [NeZero q] (rows : List (List ℕ))
    (M : Matrix (Fin m) (Fin k) (ZMod q)) (hlen : rows.length = m)
    (hrow : ∀ row ∈ rows, row.length = k ∧ ∀ x ∈ row, x < q)
    (hcast : ∀ i : Fin m, ∀ j : Fin k, ((rows.getD i.val []).getD j.val 0 : ZMod q) = M i j) :
    encodeNatRows rows = encMatrix m k q M := by
  dsimp only [encodeNatRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_eq_encList_bits_map (enc := encList encIntBin),
    encList_eq_encList_bits_map (enc := encList (encZMod q)), List.map_map]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  obtain ⟨hrlen, hrlt⟩ := hrow (rows[i]'(by simpa using hi₁)) (List.getElem_mem _)
  simpa only [List.getElem_map, List.getElem_ofFn, Function.comp_def, encodeNatVec, encZModVec,
    Function.Embedding.coeFn_mk] using
    encodeNatVec_eq_encZModVec (rows[i]'(by simpa using hi₁)) (M ⟨i, by simpa using hi₂⟩) hrlen
      hrlt fun j => by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi₁)] using
          hcast ⟨i, by simpa using hi₂⟩ j

/-! ### Word-level transformation and PPT certificates -/

private def extractTopARows (n : ℕ) (AbRows : List (List ℕ)) : List (List ℕ) :=
  (List.range n).map fun i =>
    let row := AbRows.getD i []
    (List.range n).map fun j => row.getD (j + 1) 0

private def transformAugRows (n m q : ℕ) (invRows AbRows : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i =>
    let a2Row := AbRows.getD (n + i) []
    let rowA' := (List.range n).map fun j =>
      let dot := ((List.range n).map fun r =>
        (a2Row.getD (r + 1) 0 * (invRows.getD r []).getD j 0) % q).sum % q
      (q - dot) % q
    let dotB := ((List.range n).map fun j =>
      (rowA'.getD j 0 * (AbRows.getD j []).getD 0 0) % q).sum % q
    let b' := (a2Row.getD 0 0 + dotB) % q
    b' :: rowA'

private def recoverSecretRows (n q : ℕ) (invRows AbRows : List (List ℕ))
    (guessWord : List Bool) : List ℕ :=
  let e1Vec := decodeZModVecRows q guessWord
  (List.range n).map fun i =>
    let invRow := invRows.getD i []
    ((List.range n).map fun j =>
      let b1j := (AbRows.getD j []).getD 0 0
      let e1j := e1Vec.getD j 0 % q
      let diff := (b1j + (q - e1j)) % q
      (invRow.getD j 0 * diff) % q).sum % q

/-- Preprocess an `(n + m)`-sample (uniform-secret) LWE instance `word` into
`(invertible?, transformedWord)` for an `m`-sample normal-form instance. -/
def prepareNormalWord (n m q : ℕ) (word : List Bool) : Bool × List Bool :=
  let AbRows := decodeZModRows q word
  let res := gaussInvRows n q (extractTopARows n AbRows)
  if res.1 then (true, encodeNatRows (transformAugRows n m q res.2 AbRows))
  else (false, [])

/-- Recover the original secret encoding from a normal-form search adversary's guess word. -/
def recoverNormalSearchWord (n q : ℕ) (word guessWord : List Bool) : List Bool :=
  let AbRows := decodeZModRows q word
  let invRows := (gaussInvRows n q (extractTopARows n AbRows)).2
  encodeNatVec (recoverSecretRows n q invRows AbRows guessWord)

private theorem poly_gaussInitRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => gaussInitRows p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) (encList (encList encNat)))
      (encProd encBool (encList (encList encNat))) := by
  open ComputableInPolyTime in
  unfold gaussInitRows
  have hn := (fst encUnary encNat).comp' (fst _ (encList (encList encNat)))
  have hq := (snd encUnary encNat).comp' (fst _ (encList (encList encNat)))
  have h1 := fst (encProd (encProd encUnary encNat) (encList (encList encNat))) encUnary
  have h11 := h1.comp' (fst _ encUnary)
  exact ite (decide_eq' hq (const 0)) (const (false, []))
    ((const true).prod <| mapWithInput (unary_range' hn) <| (listAppend encNat).comp' <|
      (mapWithInput (unary_range' (hn.comp' h1)) <| binary_mod' (listGetDWithInput
        (listGetDWithInput ((snd _ _).comp' h11) ((snd _ _).comp' (fst _ _)) []) (snd _ _) 0)
        (hq.comp' h11)).prod
      (mapWithInput (unary_range' (hn.comp' h1)) <| ite_decide
        (decide_eq' ((snd _ _).comp' (fst _ _)) (snd _ _))
        (binary_mod' (const 1) (hq.comp' h11)) (const 0)))

private theorem poly_gaussPivots :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => gaussPivots p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList (encList encNat))) (encList encUnary) := by
  open ComputableInPolyTime in
  unfold gaussPivots
  have hpar := fst (encProd encUnary encUnary) (encList (encList encNat))
  have hk := (snd encUnary encUnary).comp' hpar
  have h1 := fst (encProd (encProd encUnary encUnary) (encList (encList encNat))) encUnary
  exact filterWithInput (unary_range' ((fst encUnary encUnary).comp' hpar)) <|
    bool_and' (unary_le' (hk.comp' h1) (snd _ _))
      (decide_ne (listGetDWithInput (listGetDWithInput ((snd _ _).comp' h1) (snd _ _) [])
        (hk.comp' h1) 0) (const 0))

private theorem poly_gaussElimRows :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List (List ℕ) =>
        gaussElimRows p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encNat) encUnary) encUnary)
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  open ComputableInPolyTime in
  unfold gaussElimRows
  let eL := encProd (encProd (encProd encUnary encNat) encUnary) encUnary
  let eIn := encProd eL (encList (encList encNat))
  have hP := fst eL (encList (encList encNat))
  have hK := (fst (encProd (encProd encUnary encNat) encUnary) encUnary).comp' hP
  have hNQ := (fst (encProd encUnary encNat) encUnary).comp' hK
  have hn := (fst encUnary encNat).comp' hNQ
  have hq := (snd encUnary encNat).comp' hNQ
  have hk := (snd (encProd encUnary encNat) encUnary).comp' hK
  have hp := (snd (encProd (encProd encUnary encNat) encUnary) encUnary).comp' hP
  have hM := snd eL (encList (encList encNat))
  have h1 := fst eIn encUnary
  have h21 := fst (encProd eIn encUnary) encUnary
  have h11 := h1.comp' h21
  have hscaledPiv := mapWithInput (f := fun p c => ((p.2.getD p.1.2 []).getD c 0 *
      powMod p.1.1.1.2 ((p.2.getD p.1.2 []).getD p.1.1.2 0) (p.1.1.1.2 - 2)) % p.1.1.1.2)
    (unary_range' (unary_add' hn hn)) <| binary_mod' (binary_mul'
    (listGetDWithInput (listGetDWithInput (hM.comp' h1) (hp.comp' h1) []) (snd _ _) 0)
    ((computableInPolyTime_powMod hq (listGetDWithInput (listGetDWithInput hM hp []) hk 0)
      (binary_sub' hq (const 2))).comp' h1)) (hq.comp' h1)
  have hsrcRow := ite_decide (decide_eq' ((snd _ _).comp' h21) (hp.comp' h11))
    (listGetDWithInput (hM.comp' h11) (hk.comp' h11) [])
    (listGetDWithInput (hM.comp' h11) ((snd _ _).comp' h21) [])
  exact mapWithInput (unary_range' hn) <| ite_decide (decide_eq' (snd _ _) (hk.comp' h1))
    (hscaledPiv.comp' h1) <| mapWithInput (unary_range' (unary_add' (hn.comp' h1) (hn.comp' h1))) <|
      binary_mod' (binary_add' (listGetDWithInput hsrcRow (snd _ _) 0)
        (binary_sub' (hq.comp' h11) (binary_mod' (binary_mul'
          (listGetDWithInput hsrcRow (hk.comp' h11) 0)
          (listGetDWithInput (hscaledPiv.comp' h11) (snd _ _) 0)) (hq.comp' h11)))) (hq.comp' h11)

private theorem poly_gaussStepRows :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × (Bool × List (List ℕ))) × ℕ =>
      gaussStepRows p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encNat) (encProd encBool (encList (encList encNat))))
        encUnary)
      (encProd encBool (encList (encList encNat))) := by
  open ComputableInPolyTime in
  unfold gaussStepRows
  let ePA := encProd (encProd encUnary encNat) (encProd encBool (encList (encList encNat)))
  have hPar := (fst (encProd encUnary encNat) _).comp' (fst ePA encUnary)
  have hAcc := (snd (encProd encUnary encNat) _).comp' (fst ePA encUnary)
  have hn := (fst encUnary encNat).comp' hPar
  have hq := (snd encUnary encNat).comp' hPar
  have hM := (snd encBool (encList (encList encNat))).comp' hAcc
  have hpivots := poly_gaussPivots.comp' ((hn.prod (snd ePA encUnary)).prod hM)
  exact ite (bool_or' (bool_not.comp' ((fst encBool _).comp' hAcc)) (decide_eq' hq (const 0)))
    (const (false, [])) (ite ((listIsEmpty' encUnary).comp' hpivots) (const (false, []))
      ((const true).prod (poly_gaussElimRows.comp' ((((hn.prod hq).prod
        (snd ePA encUnary)).prod (listHeadDWithInput hpivots (const 0))).prod hM))))

private theorem computableInPolyTime_gaussInvRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => gaussInvRows p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) (encList (encList encNat)))
      (encProd encBool (encList (encList encNat))) := by
  open ComputableInPolyTime in
  let encPar := encProd encUnary encNat
  let encIn := encProd encPar (encList (encList encNat))
  have hfold := foldlWith_inv (encA := encUnary) (encL := encList encUnary) (encP := encPar)
    (par := Prod.fst) (list := fun p : (ℕ × ℕ) × List (List ℕ) => List.range p.1.1)
    (init := fun p => gaussInitRows p.1.1 p.1.2 p.2) (step := gaussStepRows)
    (fst encPar _) (unary_range' ((fst encUnary encNat).comp' (fst encPar _)))
    poly_gaussInitRows poly_gaussStepRows
    (fun p acc => AugInv p.1.1 p.1.2 acc) (fun p => augInv_gaussInitRows p.1.1 p.1.2 p.2)
    (fun p acc k _ _ => augInv_gaussStepRows p.1.1 p.1.2 acc k)
    (size := fun p => 3 + (encIn p).length *
      (2 * (((encIn p).length + (encIn p).length) * (2 * (encIn p).length + 1)) + 1))
    ((PolyBounded.const 3).add <| PolyBounded.self.mul <| ((PolyBounded.const 2).mul <|
      (PolyBounded.self.add PolyBounded.self).mul <|
        ((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)).add
      (PolyBounded.const 1)) fun p acc hinv => by
    have hn' : p.1.1 ≤ (encIn p).length :=
      (by simp only [encUnary_apply, List.length_replicate, le_refl] :
        p.1.1 ≤ (encUnary p.1.1).length).trans
        ((length_le_encProd_left encUnary encNat p.1).trans (length_le_encProd_left _ _ p))
    have hq' : (encNat p.1.2).length ≤ (encIn p).length :=
      (length_le_encProd_right encUnary encNat p.1).trans (length_le_encProd_left _ _ p)
    rw [length_encProd, show (encBool acc.1).length = 1 by cases acc.1 <;> rfl]
    rcases hinv with ⟨_, h2⟩ | ⟨_, _, hlen, hrows⟩
    · simp [h2]
    · refine Nat.add_le_add_left (length_encList_le_mul (encList encNat) (hlen.le.trans hn')
        fun row hrow => ?_) 3
      obtain ⟨hrlen, hrv⟩ := hrows row hrow
      refine length_encList_le_mul encNat (hrlen.le.trans (by omega)) fun v hv => le_trans ?_ hq'
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size (hrv v hv).le
  exact ite hfold.fst' ((const true).prod <| mapWithInput hfold.snd' <| listDropWithInput
    (snd encIn (encList encNat))
    ((fst encUnary encNat).comp' ((fst encPar _).comp' (fst encIn (encList encNat)))))
    (const (false, []))

private theorem poly_extractTopARows {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {AbRows : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hAb : ComputableInPolyTime AbRows input (encList (encList encNat))) :
    ComputableInPolyTime (fun a => extractTopARows (n a) (AbRows a))
      input (encList (encList encNat)) := by
  open ComputableInPolyTime in
  unfold extractTopARows
  have h1 := fst input encUnary
  have h11 := h1.comp' (fst (encProd input encUnary) encUnary)
  exact mapWithInput (unary_range' hn) <| mapWithInput (unary_range' (hn.comp' h1)) <|
    listGetDWithInput (listGetDWithInput (hAb.comp' h11)
      ((snd input encUnary).comp' (fst (encProd input encUnary) encUnary)) [])
      (unary_add' (snd _ _) (const 1)) 0

private theorem poly_transformAugRows {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {invRows AbRows : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hinv : ComputableInPolyTime invRows input (encList (encList encNat)))
    (hAb : ComputableInPolyTime AbRows input (encList (encList encNat))) :
    ComputableInPolyTime
      (fun a => transformAugRows (n a) (m a) (q a) (invRows a) (AbRows a))
      input (encList (encList encNat)) := by
  open ComputableInPolyTime in
  unfold transformAugRows
  have h1 := fst input encUnary
  have hJ1 := fst (encProd input encUnary) encUnary
  have h11 := h1.comp' hJ1
  have hR1 := fst (encProd (encProd input encUnary) encUnary) encUnary
  have h111 := h11.comp' hR1
  have hr := snd (encProd (encProd input encUnary) encUnary) encUnary
  have hrowA' := mapWithInput (f := fun p j => (q p.1 - ((List.range (n p.1)).map fun r =>
      (((AbRows p.1).getD (n p.1 + p.2) []).getD (r + 1) 0 *
        ((invRows p.1).getD r []).getD j 0) % q p.1).sum % q p.1) % q p.1)
    (unary_range' (hn.comp' h1)) <| binary_mod'
    (binary_sub' (hq.comp' h11) (binary_mod' (binary_sum.comp'
      (mapWithInput (unary_range' (hn.comp' h11)) <| binary_mod' (binary_mul'
        (listGetDWithInput (listGetDWithInput (hAb.comp' h111)
          (unary_add' (hn.comp' h111) (((snd input encUnary).comp' hJ1).comp' hR1)) [])
          (unary_add' hr (const 1)) 0)
        (listGetDWithInput (listGetDWithInput (hinv.comp' h111) hr [])
          ((snd (encProd input encUnary) encUnary).comp' hR1) 0)) (hq.comp' h111)))
      (hq.comp' h11))) (hq.comp' h11)
  exact mapWithInput (unary_range' hm) <| (cons encNat).comp' <|
    (binary_mod' (binary_add'
      (listGetDWithInput (listGetDWithInput (hAb.comp' h1)
        (unary_add' (hn.comp' h1) (snd input encUnary)) []) (const 0) 0)
      (binary_mod' (binary_sum.comp' (mapWithInput (unary_range' (hn.comp' h1)) <|
        binary_mod' (binary_mul' (listGetDWithInput (hrowA'.comp' hJ1) (snd _ _) 0)
          (listGetDWithInput (listGetDWithInput (hAb.comp' h11) (snd _ _) []) (const 0) 0))
          (hq.comp' h11))) (hq.comp' h1))) (hq.comp' h1)).prod hrowA'

private theorem poly_recoverSecretRows {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {invRows AbRows : α → List (List ℕ)} {guessWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hinv : ComputableInPolyTime invRows input (encList (encList encNat)))
    (hAb : ComputableInPolyTime AbRows input (encList (encList encNat)))
    (hguess : ComputableInPolyTime guessWord input encBits) :
    ComputableInPolyTime
      (fun a => recoverSecretRows (n a) (q a) (invRows a) (AbRows a) (guessWord a))
      input (encList encNat) := by
  open ComputableInPolyTime in
  unfold recoverSecretRows
  have h1 := fst input encUnary
  have hJ1 := fst (encProd input encUnary) encUnary
  have h11 := h1.comp' hJ1
  have hj := snd (encProd input encUnary) encUnary
  exact mapWithInput (unary_range' hn) <| binary_mod' (binary_sum.comp'
    (mapWithInput (unary_range' (hn.comp' h1)) <| binary_mod' (binary_mul'
      (listGetDWithInput (listGetDWithInput (hinv.comp' h11) ((snd input encUnary).comp' hJ1) [])
        hj 0)
      (binary_mod' (binary_add'
        (listGetDWithInput (listGetDWithInput (hAb.comp' h11) hj []) (const 0) 0)
        (binary_sub' (hq.comp' h11) (binary_mod' (listGetDWithInput
          (computableInPolyTime_decodeZModVecRows (hq.comp' h11) (hguess.comp' h11)) hj 0)
          (hq.comp' h11)))) (hq.comp' h11))) (hq.comp' h11))) (hq.comp' h1)

/-- `prepareNormalWord` is computable in polynomial time. -/
theorem computableInPolyTime_prepareNormalWord {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => prepareNormalWord (n a) (m a) (q a) (word a))
      input (encProd encBool encBits) := by
  open ComputableInPolyTime in
  have hAb := computableInPolyTime_decodeZModRows hq hword
  have hres := computableInPolyTime_gaussInvRows.comp'
    ((hn.prod hq).prod (poly_extractTopARows hn hAb))
  exact ite hres.fst'
    ((const true).prod <| computableInPolyTime_encodeNatRows <|
      poly_transformAugRows hn hm hq hres.snd' hAb)
    (const (false, []))

/-- `recoverNormalSearchWord` is computable in polynomial time. -/
theorem computableInPolyTime_recoverNormalSearchWord {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {word guessWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits)
    (hguess : ComputableInPolyTime guessWord input encBits) :
    ComputableInPolyTime (fun a => recoverNormalSearchWord (n a) (q a) (word a) (guessWord a))
      input encBits := by
  have hAb := computableInPolyTime_decodeZModRows hq hword
  have hres := computableInPolyTime_gaussInvRows.comp'
    ((hn.prod hq).prod (poly_extractTopARows hn hAb))
  exact computableInPolyTime_encodeNatVec <| poly_recoverSecretRows hn hq hres.snd' hAb hguess

private theorem prepareNormalWord_spec {n m q : ℕ} [Fact (Nat.Prime q)] (word : List Bool) :
    let Ab := decodeMatrix (n + m) (n + 1) q word
    let A1 := topBlock (fun i j => Ab i j.succ)
    (prepareNormalWord n m q word).1 = decide (A1.det ≠ 0) ∧
      (A1.det ≠ 0 →
        (prepareNormalWord n m q word).2 =
          encMatrix m (n + 1) q (transformAugmented A1⁻¹ Ab) ∧
        ∀ i j : Fin n,
          (((gaussInvRows n q (extractTopARows n (decodeZModRows q word))).2.getD i.val []).getD
            j.val 0 : ZMod q) = A1⁻¹ i j) := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A : Matrix (Fin (n + m)) (Fin n) (ZMod q) := fun r k => Ab r k.succ
  let A1 := topBlock A
  have htop (i j : Fin n) :
      (((extractTopARows n (decodeZModRows q word)).getD i.val []).getD j.val 0 : ZMod q) =
        A1 i j := by
    simpa [extractTopARows, A1, A, Ab, topBlock] using
      decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.castAdd m i) j.succ
  obtain ⟨hflag, hsome⟩ := gaussInvRows_spec A1 (extractTopARows n (decodeZModRows q word)) htop
  refine ⟨?_, fun hdet => ?_⟩
  · dsimp only [prepareNormalWord]
    split_ifs with h <;> simpa [h] using hflag
  obtain ⟨_, _, hinv⟩ := hsome hdet
  refine ⟨?_, hinv⟩
  dsimp only [prepareNormalWord]
  rw [hflag, decide_eq_true hdet, ite_eq_left rfl]
  refine encodeNatRows_eq_encMatrix _ _
    (by rw [transformAugRows, List.length_map, List.length_range]) (fun _ hrow => ?_) fun i c => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by rw [List.length_cons, List.length_map, List.length_range], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ hqp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ hqp
  · set invRows := (gaussInvRows n q (extractTopARows n (decodeZModRows q word))).2
    have hA' (j : Fin n) :
        (((q - ((List.range n).map fun r =>
          (((decodeZModRows q word).getD (n + i.val) []).getD (r + 1) 0 *
            (invRows.getD r []).getD j.val 0) % q).sum % q) % q : ℕ) : ZMod q) =
          (-(bottomBlock A * A1⁻¹)) i j := by
      rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, natCast_sum_map_range_mod,
        Matrix.neg_apply, Matrix.mul_apply]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => ?_)
      rw [Nat.cast_mul, hinv r j]
      simpa [bottomBlock, A, Ab, Fin.natAdd] using congrArg (· * A1⁻¹ r j)
        (decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.natAdd n i) r.succ)
    simp only [transformAugRows, List.getD_map_range _ _ i.isLt]
    refine Fin.cases ?_ (fun j => by
      simpa [transformAugmented, transform, List.getD_map_range _ _ j.isLt] using hA' j) c
    simp only [Fin.val_zero, List.getD_cons_zero, transformAugmented, transform, Fin.cons_zero,
      ZMod.natCast_mod, Nat.cast_add, natCast_sum_map_range_mod, Pi.add_apply, Matrix.mulVec,
      dotProduct]
    refine congrArg₂ HAdd.hAdd (by
        simpa [bottomVec, Ab, Fin.natAdd] using
          decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.natAdd n i) 0)
      (Finset.sum_congr rfl fun j _ => by
        rw [Nat.cast_mul, List.getD_map_range _ _ j.isLt, hA' j]
        exact congrArg _ (by
          simpa [topVec, Ab, Fin.castAdd] using
            decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.castAdd m j) 0))

/-- Unfold `reduceNormalDecision` in terms of `prepareNormalWord`. -/
theorem reduceNormalDecision_eq_prepare {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool) (word : List Bool) :
    reduceNormalDecision (n := n) (m := m) (q := q) adversary word =
      if (prepareNormalWord n m q word).1 then adversary (prepareNormalWord n m q word).2
      else pure false := by
  obtain ⟨hflag, hsome⟩ := prepareNormalWord_spec (n := n) (m := m) (q := q) word
  dsimp only [reduceNormalDecision]
  rw [gaussInv?_eq, hflag]
  by_cases hdet : (topBlock (fun i j => decodeMatrix (n + m) (n + 1) q word i j.succ)).det = 0
  · simp [hdet]
  · simp [hdet, (hsome hdet).1]

/-- Unfold `reduceNormalSearch` in terms of `prepareNormalWord` and `recoverNormalSearchWord`. -/
theorem reduceNormalSearch_eq_prepare {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool)) (word : List Bool) :
    reduceNormalSearch (n := n) (m := m) (q := q) adversary word =
      if (prepareNormalWord n m q word).1 then
        (fun guessWord => recoverNormalSearchWord n q word guessWord) <$>
          adversary (prepareNormalWord n m q word).2
      else pure [] := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  obtain ⟨hflag, hsome⟩ := prepareNormalWord_spec (n := n) (m := m) (q := q) word
  dsimp only [reduceNormalSearch, recoverNormalSearchWord]
  rw [gaussInv?_eq, hflag]
  by_cases hdet : (topBlock (fun i j => decodeMatrix (n + m) (n + 1) q word i j.succ)).det = 0
  · simp [hdet]
  · obtain ⟨henc, hinvCast⟩ := hsome hdet
    simp only [hdet, ↓reduceIte, decide_eq_true hdet, henc, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun guessWord => Eq.symm ?_)
    refine encodeNatVec_eq_encZModVec (recoverSecretRows n q _ _ guessWord) _
      (by rw [recoverSecretRows, List.length_map, List.length_range]) (fun _ hx => ?_) fun i => ?_
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by simpa only [recoverSecretRows] using hx)
      exact Nat.mod_lt _ hqp
    simp only [recoverSecretRows, List.getD_map_range _ _ i.isLt, ZMod.natCast_mod,
      natCast_sum_map_range_mod, Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, ← Nat.add_sub_assoc (Nat.mod_lt _ hqp).le,
      ZMod.natCast_add_sub_mod_eq_sub, hinvCast i j,
      decodeZModVecRows_getD_cast (n := n) hqp guessWord j]
    congr 2
    simpa [topVec, Fin.castAdd] using
      decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.castAdd m j) 0

/-- Uniform strict PPT certificate for `reduceNormalDecision` over any unary polynomial-time
dimension schedules `n, m` and binary polynomial-time prime modulus `q`. -/
@[program_certificate]
theorem isPPTOn_reduceNormalDecision {α : Type} {input : α ↪ List Bool}
    {κ n m q : α → ℕ} [∀ a, Fact (Nat.Prime (q a))]
    {word : α → List Bool} {adversary : Distinguisher}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      reduceNormalDecision (n := n a) (m := m a) (q := q a) (adversary (κ a)) (word a) := by
  have hprep := computableInPolyTime_prepareNormalWord hn hm hq hword
  exact (IsPPTOn.cond hprep.fst' (hadversary.preprocess hκ hprep.snd')
    (ComputableInPolyTime.const false).isPPTOn).congr fun a =>
      congrArg ProbComp.eval (reduceNormalDecision_eq_prepare (adversary (κ a)) (word a)).symm

/-- `reduceNormalDecision` is uniform strict PPT whenever `n, m` are computable in unary
polynomial time, `q` is a prime schedule computable in binary polynomial time, and `adversary` is
uniform strict PPT. -/
@[program_certificate]
theorem isPPT_reduceNormalDecision {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool fun κ word =>
      reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ) word :=
  let hfst := ComputableInPolyTime.fst encUnary encBits
  isPPTOn_reduceNormalDecision hfst (hn.comp hfst) (hm.comp hfst) (hq.comp hfst)
    (ComputableInPolyTime.snd encUnary encBits) hadversary

/-- Uniform strict PPT certificate for `reduceNormalSearch` over any unary polynomial-time
dimension schedules `n, m` and binary polynomial-time prime modulus `q`. -/
@[program_certificate]
theorem isPPTOn_reduceNormalSearch {α : Type} {input : α ↪ List Bool}
    {κ n m q : α → ℕ} [∀ a, Fact (Nat.Prime (q a))]
    {word : α → List Bool} {adversary : ℕ → List Bool → ProbComp (List Bool)}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBits adversary) :
    IsPPTOn input encBits fun a =>
      reduceNormalSearch (n := n a) (m := m a) (q := q a) (adversary (κ a)) (word a) := by
  have hprep := computableInPolyTime_prepareNormalWord hn hm hq hword
  have hfst := ComputableInPolyTime.fst input encBits
  have hrec := computableInPolyTime_recoverNormalSearchWord (hn.comp hfst) (hq.comp hfst)
    (hword.comp hfst) (ComputableInPolyTime.snd input encBits)
  exact (IsPPTOn.cond hprep.fst'
    ((hadversary.preprocess hκ hprep.snd').map_with hrec)
    (ComputableInPolyTime.const []).isPPTOn).congr fun a =>
      congrArg ProbComp.eval (reduceNormalSearch_eq_prepare (adversary (κ a)) (word a)).symm

/-- `reduceNormalSearch` is uniform strict PPT whenever `n, m` are computable in unary polynomial
time, `q` is a prime schedule computable in binary polynomial time, and `adversary` is uniform
strict PPT. -/
@[program_certificate]
theorem isPPT_reduceNormalSearch {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : ℕ → List Bool → ProbComp (List Bool)} (hadversary : IsPPT encBits adversary) :
    IsPPT encBits fun κ word =>
      reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ) word :=
  let hfst := ComputableInPolyTime.fst encUnary encBits
  isPPTOn_reduceNormalSearch hfst (hn.comp hfst) (hm.comp hfst) (hq.comp hfst)
    (ComputableInPolyTime.snd encUnary encBits) hadversary

/-! ### Dimension inference, nonsingularity lower bound, and asymptotic normal-form steps -/

/-- Secret dimension inferred from a framed `encMatrix (n + m) (n + 1) q` word: the first row has
`n + 1` entries when `n + m > 0`, and when `n + m = 0` both `n` and `0 - 1` equal `0`. -/
def inferredDim (word : List Bool) : ℕ :=
  (frames ((frames word).headD [])).length - 1

/-- Sample count inferred from a framed `encMatrix (n + m) (n + 1) q` word. -/
def inferredSamples (word : List Bool) : ℕ :=
  (frames word).length - inferredDim word

/-- `inferredDim` is computable in polynomial time. -/
theorem computableInPolyTime_inferredDim :
    ComputableInPolyTime inferredDim encBits encUnary :=
  ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.length encBits).comp
      (computableInPolyTime_frames.comp
        (ComputableInPolyTime.listHeadDWithInput computableInPolyTime_frames
          (ComputableInPolyTime.const []))))
    (ComputableInPolyTime.const 1)

/-- `inferredSamples` is computable in polynomial time. -/
theorem computableInPolyTime_inferredSamples :
    ComputableInPolyTime inferredSamples encBits encUnary :=
  ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.length encBits).comp computableInPolyTime_frames)
    computableInPolyTime_inferredDim

private theorem frames_encMatrix {r c q : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod q)) :
    frames (encMatrix r c q M) =
      (List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => M i j).map (encList (encZMod q)) :=
  frames_encList (encList (encZMod q)) _

private theorem inferredDim_encMatrix {n m q : ℕ}
    (Ab : Matrix (Fin (n + m)) (Fin (n + 1)) (ZMod q)) :
    inferredDim (encMatrix (n + m) (n + 1) q Ab) = n := by
  rw [inferredDim, frames_encMatrix]
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    simp
  · rw [List.headD_eq_head?, List.head?_eq_getElem?]
    simp only [List.getElem?_map, List.getElem?_ofFn, hpos, ↓reduceDIte, Option.map_some,
      Option.getD_some, frames_encList, List.length_map, List.length_ofFn, Nat.add_sub_cancel]

private theorem inferredSamples_encMatrix {n m q : ℕ}
    (Ab : Matrix (Fin (n + m)) (Fin (n + 1)) (ZMod q)) :
    inferredSamples (encMatrix (n + m) (n + 1) q Ab) = m := by
  rw [inferredSamples, inferredDim_encMatrix, frames_encMatrix, List.length_map, List.length_ofFn]
  omega

/-- For every dimension `n` and prime modulus `q`, a uniform `n × n` matrix over `ZMod q` is
invertible with probability at least `1 / 4`. -/
private theorem quarter_le_one_sub_singularProb (n q : ℕ) [Fact (Nat.Prime q)] :
    (1 / 4 : ℝ) ≤
      1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  have hset : ({A : Matrix (Fin n) (Fin n) (ZMod q) | A.det = 0} : Set _) =
      {A | ¬ IsUnit A.det} := by
    ext A; simp [isUnit_iff_ne_zero]
  rw [hset]
  exact Probability.PMF.quarter_le_one_sub_singularMatrixProb (ZMod q) n

/-- Uniform normal-form decision reduction inferring `(n, m)` from the framed matrix input `word`.
-/
@[expose] def normalDecisionReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (adversary : Distinguisher) : Distinguisher :=
  fun κ word =>
    reduceNormalDecision (n := inferredDim word) (m := inferredSamples word) (q := q κ)
      (adversary κ) word

/-- `normalDecisionReduction` is uniform strict PPT whenever `q` is computable in binary
polynomial time and `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_normalDecisionReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat) {adversary : Distinguisher}
    (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (normalDecisionReduction q adversary) :=
  let hfst := ComputableInPolyTime.fst encUnary encBits
  let hsnd := ComputableInPolyTime.snd encUnary encBits
  isPPTOn_reduceNormalDecision hfst (computableInPolyTime_inferredDim.comp hsnd)
    (computableInPolyTime_inferredSamples.comp hsnd) (hq.comp hfst) hsnd hadversary

/-- Pointwise factor-`4` concrete advantage bound for `normalDecisionReduction` at parameter `κ`.
-/
theorem advantage_errorSecret_le_four_mul_normalDecisionReduction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (adversary : Distinguisher) (κ : ℕ) :
    Game.advantage
        (distinguishingGame (realEnsembleErrorSecret n m q noise κ) (adversary κ))
        (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) ≤
      4 * Game.advantage
        (distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (normalDecisionReduction q adversary κ))
        (distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (normalDecisionReduction q adversary κ)) := by
  have hcongr (D : PMF (Matrix (Fin (n κ + m κ)) (Fin (n κ + 1)) (ZMod (q κ)))) :
      distinguishingGame (D.map (encMatrix (n κ + m κ) (n κ + 1) (q κ)))
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (D.map (encMatrix (n κ + m κ) (n κ + 1) (q κ)))
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, normalDecisionReduction, inferredDim_encMatrix, inferredSamples_encMatrix]
  rw [show distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
      (normalDecisionReduction q adversary κ) = _ from hcongr _,
    show distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
      (normalDecisionReduction q adversary κ) = _ from hcongr _]
  have hred := advantage_reduceNormalDecision (n := n κ) (m := m κ) (noise κ) (adversary κ)
  have hmul := mul_le_mul_of_nonneg_right (quarter_le_one_sub_singularProb (n κ) (q κ))
    (NNReal.coe_nonneg (Game.advantage
      (distinguishingGame (realEnsembleErrorSecret n m q noise κ) (adversary κ))
      (distinguishingGame (uniformEnsemble n m q κ) (adversary κ))))
  dsimp only [realEnsemble, uniformEnsemble, realEnsembleErrorSecret] at hred hmul ⊢
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

/-- Step toward normal-form decision LWE (`[Peikert2016]`, §4.2.1, p. 23, February 17, 2016 author
PDF; unregistered in `CslibFrontierResults/`): when the prime modulus schedule `q` is computable in
binary polynomial time, uniform-secret `PrimeDecisionLWE` on `n κ + m κ` samples implies
computational indistinguishability of error-secret (`realEnsembleErrorSecret`) and uniform samples
on `m κ` samples against every uniform strict PPT distinguisher.

The reduction reads `n κ` and `m κ` directly from the framed `encMatrix` input (`inferredDim`,
`inferredSamples`) and invokes `reduceNormalDecision` (`isPPTOn_reduceNormalDecision`), succeeding
with probability at least `1 / 4` for every dimension `n κ` and prime `q κ`. Deviations from
`[Peikert2016]` §4.2.1: (1) prime modulus `q κ` computable in binary polynomial time rather than
arbitrary modulus `q`; (2) fixed `n κ + m κ` batch with abort and constant factor-`4` loss rather
than oracle sampling until `n` independent rows are obtained; (3) arbitrary `noise κ` under
fixed-sample uniform-secret `PrimeDecisionLWE`; and (4) uniform classical strict PPT distinguishers
on `encMatrix`-framed binary words. -/
theorem decisionNormalForm_of_primeDecisionLWE (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hdec : PrimeDecisionLWE n (fun κ => n κ + m κ) q noise) :
    ComputationallyIndistinguishable (realEnsembleErrorSecret n m q noise)
      (uniformEnsemble n m q) := by
  intro adversary hadversary
  exact negligible_of_le
    ((hdec (normalDecisionReduction q adversary)
      (isPPT_normalDecisionReduction q hq hadversary)).const_mul 4)
    fun κ => advantage_errorSecret_le_four_mul_normalDecisionReduction n m q noise adversary κ

/-- Uniform normal-form search reduction inferring `(n, m)` from the framed matrix input `word`. -/
@[expose] def normalSearchReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (adversary : ℕ → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → ProbComp (List Bool) :=
  fun κ word =>
    reduceNormalSearch (n := inferredDim word) (m := inferredSamples word) (q := q κ)
      (adversary κ) word

/-- `normalSearchReduction` is uniform strict PPT whenever `q` is computable in binary polynomial
time and `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_normalSearchReduction (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : ℕ → List Bool → ProbComp (List Bool)} (hadversary : IsPPT encBits adversary) :
    IsPPT encBits (normalSearchReduction q adversary) :=
  let hfst := ComputableInPolyTime.fst encUnary encBits
  let hsnd := ComputableInPolyTime.snd encUnary encBits
  isPPTOn_reduceNormalSearch hfst (computableInPolyTime_inferredDim.comp hsnd)
    (computableInPolyTime_inferredSamples.comp hsnd) (hq.comp hfst) hsnd hadversary

/-- Pointwise factor-`4` concrete search bound for `normalSearchReduction` at parameter `κ`. -/
theorem succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (adversary : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) :
    Game.succProbability (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) ≤
      4 * Game.succProbability
        (searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ)) := by
  rw [show searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ) =
      searchGame (n κ) (n κ + m κ) (q κ) (noise κ)
        (reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ)) by
    simp only [searchGame, normalSearchReduction, inferredDim_encMatrix, inferredSamples_encMatrix]]
  have hS := le_searchGame_reduceNormalSearch (n := n κ) (m := m κ) (noise κ) (adversary κ)
  have hmul := mul_le_mul_of_nonneg_right (quarter_le_one_sub_singularProb (n κ) (q κ))
    (NNReal.coe_nonneg (Game.succProbability
      (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ))))
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

/-- Step toward normal-form search LWE (`[Peikert2016]`, §4.2.1, p. 23, February 17, 2016 author
PDF; unregistered in `CslibFrontierResults/`), under the novel uniform-secret negligible-success
assumption `PrimeSearchLWE`.

When the prime modulus schedule `q` is computable in binary polynomial time, uniform-secret
`PrimeSearchLWE` on `n κ + m κ` samples implies that every uniform strict PPT solver has
negligible success probability in the error-secret search game `searchGameErrorSecret` on `m κ`
samples, inferring `n κ` and `m κ` directly from the framed `encMatrix` input. -/
theorem searchNormalForm_of_primeSearchLWE (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hsearch : PrimeSearchLWE n (fun κ => n κ + m κ) q noise) :
    ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability
            (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) := by
  intro adversary hadversary
  exact negligible_of_le
    ((hsearch (normalSearchReduction q adversary)
      (isPPT_normalSearchReduction q hq hadversary)).const_mul 4)
    fun κ => succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction n m q noise
      adversary κ

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Row-swap pivoting boundary: over `ZMod 5`, `A = !![0, 2; 3, 1]` has zero `(0, 0)` entry, so
`gaussInvRows` swaps rows `0` and `1` and returns `!![4, 2; 3, 0]`; the singular matrix
`!![1, 2; 2, 4]` returns `(false, [])`. -/
private example :
    gaussInvRows 2 5 [[0, 2], [3, 1]] = (true, [[4, 2], [3, 0]]) ∧
      gaussInvRows 2 5 [[1, 2], [2, 4]] = (false, []) := by
  decide

/-- Non-vacuity witness for `decisionNormalForm_of_primeDecisionLWE`: constant schedules
`n = m = 1`, `q = 2` with uniform noise satisfy all hypotheses of the theorem. -/
private example :
    ComputationallyIndistinguishable
      (realEnsembleErrorSecret (fun _ => 1) (fun _ => 1) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (ZMod 2)))
      (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2)) :=
  decisionNormalForm_of_primeDecisionLWE (fun _ => 1) (fun _ => 1) (fun _ => 2)
    (fun _ => PMF.uniformOfFintype (ZMod 2))
    (ComputableInPolyTime.const 2)
    (fun _ _ => by
      have heq (κ : ℕ) : realEnsemble (fun _ => 1) (fun _ => 1 + 1) (fun _ => 2)
          (fun _ => PMF.uniformOfFintype (ZMod 2)) κ =
          uniformEnsemble (fun _ => 1) (fun _ => 1 + 1) (fun _ => 2) κ :=
        (uniformEnsemble_eq_realEnsemble (n := 1) (q := 2) (k := 1 + 1)).symm
      simp only [heq, Game.advantage_self]
      exact negligible_zero)

end Cslib.Crypto.PrimeLWE
