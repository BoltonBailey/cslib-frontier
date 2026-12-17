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
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.NonsingularMatrix
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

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

/-- Decode a vector over ZMod q. -/
def decodeZModVec (n q : ℕ) (word : List Bool) : Fin n → ZMod q :=
  let lst := (frames word).map (fun w => (decodeIntBin w : ZMod q))
  fun i => lst.getD i.val 0

/-- Decode a matrix over ZMod q. -/
def decodeMatrix (n m q : ℕ) (word : List Bool) : Matrix (Fin n) (Fin m) (ZMod q) :=
  let lstlst := (frames word).map (fun r => (frames r).map (fun w => (decodeIntBin w : ZMod q)))
  fun i j => (lstlst.getD i.val []).getD j.val 0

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

/-! ### Correctness of the reductions -/

section Proofs

variable {n m q : ℕ} [Fact (Nat.Prime q)]

private theorem gaussInv?_eq (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    gaussInv? A = if A.det = 0 then none else some A⁻¹ := by
  if h : A.det = 0 then simp [gaussInv?, h] else simpa [h] using (gaussInv?_eq_some_inv A).mp h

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

private theorem map_neg_mul_inv (A1 : Matrix (Fin n) (Fin n) (ZMod q)) (hA1 : A1.det ≠ 0) :
    PMF.map (fun A2 : Matrix (Fin m) (Fin n) (ZMod q) => -(A2 * A1⁻¹))
      (PMF.uniformOfFintype _) = PMF.uniformOfFintype _ := by
  have hu := isUnit_iff_ne_zero.mpr hA1
  exact PMF.uniformOfFintype_map_equiv
    ({ toFun := fun A2 => -(A2 * A1⁻¹)
       invFun := fun A2' => -(A2' * A1)
       left_inv := fun A2 => by simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
       right_inv := fun A2' => by simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu] } :
      Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q))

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
  have hu : IsUnit (topBlock A).det := isUnit_iff_ne_zero.mpr h
  have key : bottomVec (A *ᵥ s + e) + (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec (A *ᵥ s + e) =
      (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec e + bottomVec e := by
    change bottomBlock A *ᵥ s + bottomVec e +
        (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ (topBlock A *ᵥ s + topVec e) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.neg_mulVec]
    abel
  simp only [transformAugmented, transform, publicMatrix_tail, publicMatrix_head, key]
  rfl

private theorem eval_reduceNormalDecision_publicMatrix (adversary : List Bool → ProbComp Bool)
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q) :
    ProbComp.eval (reduceNormalDecision (n := n) (m := m) (q := q) adversary
        (encMatrix _ _ _ (publicMatrix A s e))) =
      if (topBlock A).det = 0 then PMF.pure false else
        ProbComp.eval (adversary (encMatrix _ _ _
          (publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e)))) := by
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp only [publicMatrix_tail, gaussInv?_eq]
  if h : (topBlock A).det = 0 then simp [h]
  else simp only [h, ↓reduceIte, transformAugmented_publicMatrix A s e h]

private theorem eval_reduceNormalSearch_publicMatrix
    (adversary : List Bool → ProbComp (List Bool))
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q)
    (h : (topBlock A).det ≠ 0) :
    ProbComp.eval (reduceNormalSearch (n := n) (m := m) (q := q) adversary
        (encMatrix _ _ _ (publicMatrix A s e))) =
      (ProbComp.eval (adversary (encMatrix _ _ _
        (publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e))))).bind
        fun g => PMF.pure (encZModVec n q ((topBlock A)⁻¹ *ᵥ
          (topBlock A *ᵥ s + topVec e - decodeZModVec n q g))) := by
  unfold reduceNormalSearch
  rw [decodeMatrix_encMatrix]
  simp only [publicMatrix_tail, publicMatrix_head, gaussInv?_eq, h, ↓reduceIte,
    transformAugmented_publicMatrix A s e h, pmf_norm]
  rfl

/-- Stack a top block on a bottom block. -/
private def stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : Matrix (Fin (n + m)) (Fin n) (ZMod q) :=
  Fin.append A1 A2

omit [Fact (Nat.Prime q)] in
private theorem topBlock_stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : topBlock (stackRows A1 A2) = A1 := by
  funext i j
  exact congrFun (Fin.append_left A1 A2 i) j

omit [Fact (Nat.Prime q)] in
private theorem bottomBlock_stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : bottomBlock (stackRows A1 A2) = A2 := by
  funext i j
  exact congrFun (Fin.append_right A1 A2 i) j

omit [Fact (Nat.Prime q)] in
private theorem topVec_append (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
    topVec (Fin.append e1 e2) = e1 :=
  funext (Fin.append_left e1 e2)

omit [Fact (Nat.Prime q)] in
private theorem bottomVec_append (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
    bottomVec (Fin.append e1 e2) = e2 :=
  funext (Fin.append_right e1 e2)

private theorem uniformOfFintype_matrix_split :
    PMF.uniformOfFintype (Matrix (Fin (n + m)) (Fin n) (ZMod q)) =
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).map fun A2 => (A1, A2)).map
        fun p => stackRows p.1 p.2 := by
  rw [PMF.uniformOfFintype_prod]
  exact (PMF.uniformOfFintype_map_equiv (Fin.appendEquiv n m)).symm

omit [Fact (Nat.Prime q)] in
private theorem pi_fin_add {γ : Type*} [Finite γ] (p : PMF γ) :
    PMF.pi (fun _ : Fin (n + m) => p) =
      ((PMF.pi fun _ : Fin n => p).bind fun e1 =>
        (PMF.pi fun _ : Fin m => p).map fun e2 => (e1, e2)).map
        fun x => Fin.append x.1 x.2 := by
  ext outcome
  have heq : (fun x : (Fin n → γ) × (Fin m → γ) => Fin.append x.1 x.2) = Fin.appendEquiv n m := rfl
  rw [heq, PMF.map_equiv_apply, PMF.bind_map_prodMk_apply]
  simpa only [PMF.pi_apply, Fin.appendEquiv_symm_apply] using
    Fin.prod_univ_add fun i => p (outcome i)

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
  rw [PMF.bind_const, uniformOfFintype_matrix_split (n := n) (m := m) (q := q),
    pi_fin_add (n := n) (m := m)]
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, topBlock_stackRows,
    bottomBlock_stackRows, topVec_append, bottomVec_append]
  congr 1
  funext A1
  split_ifs with h
  · simp only [PMF.bind_const]
  · conv_rhs =>
      rw [PMF.bind_comm (PMF.pi fun _ : Fin n => noise), ← map_neg_mul_inv (m := m) A1 h]
    rw [PMF.bind_map]; rfl

omit [Fact (Nat.Prime q)] in
private theorem toReal_bind_ite_apply_true {α : Type*} (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (g : PMF Bool) :
    ((μ.bind fun a => if P a then PMF.pure false else g) true).toReal =
      (1 - (μ.toOuterMeasure {a | P a}).toReal) * (g true).toReal := by
  have hsplit : (μ.bind fun a => if P a then PMF.pure false else g) true =
      μ.toOuterMeasure {a | P a}ᶜ * g true := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by by_cases h : P a <;> simp [h]
  have hcompl : (μ.toOuterMeasure {a | P a}ᶜ).toReal = 1 - (μ.toOuterMeasure {a | P a}).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl μ {a | P a}]
  rw [hsplit, ENNReal.toReal_mul, hcompl]

/-- On real samples, the decision reduction runs the adversary on an error-secret sample exactly
when the top block is invertible. -/
private theorem distinguishingGame_reduceNormalDecision (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp Bool) :
    distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary) =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        if A1.det = 0 then PMF.pure false else
          distinguishingGame
            (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            adversary := by
  have herr : distinguishingGame
      (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        adversary =
      (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
          (PMF.pi fun _ : Fin m => noise).bind fun e2 =>
            ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2))) := by
    simp only [distinguishingGame_eq_bind, realEnsembleErrorSecret, publicMatrixLawErrorSecret,
      pmf_norm]
  rw [herr, ← bind_split noise (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun A' e1 e2 => ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2))))]
  simp only [distinguishingGame_eq_bind, realEnsemble, publicMatrixLaw, pmf_norm,
    eval_reduceNormalDecision_publicMatrix]

private theorem toReal_distinguishingGame_reduceNormalDecision (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp Bool) :
    (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary) true).toReal =
      (1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal) *
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          adversary true).toReal := by
  rw [distinguishingGame_reduceNormalDecision, toReal_bind_ite_apply_true]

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

/-- On real samples with an invertible top block, the search reduction recovers the secret
whenever the adversary names the error-secret sample's secret. -/
private theorem le_searchGame_reduceNormalSearch (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp (List Bool)) :
    ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        if A1.det = 0 then PMF.pure false else searchGameErrorSecret n m q noise adversary) true ≤
      searchGame n (n + m) q noise (reduceNormalSearch (n := n) (m := m) (q := q) adversary)
        true := by
  have herr : searchGameErrorSecret n m q noise adversary =
      (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
          (PMF.pi fun _ : Fin m => noise).bind fun e2 =>
            (ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2)))).bind fun g =>
              PMF.pure (decide (g = encZModVec n q e1)) := by
    simp only [searchGameErrorSecret, pmf_norm]
  rw [herr, ← bind_split noise (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun A' e1 e2 => (ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2)))).bind
      fun g => PMF.pure (decide (g = encZModVec n q e1)))]
  simp only [searchGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun s _ =>
    PMF.bind_apply_mono_on_support _ _ fun A _ =>
      PMF.bind_apply_mono_on_support _ _ fun e _ => ?_
  split_ifs with h
  · simp
  · rw [eval_reduceNormalSearch_publicMatrix adversary A s e h, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ _ fun g _ => ?_
    simp only [PMF.pure_bind]
    rcases eq_or_ne g (encZModVec n q (topVec e)) with rfl | hg
    · simp [decodeZModVec_encZModVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
    · simp [hg]

omit [Fact (Nat.Prime q)] in
private theorem coe_toReal_game_le_one (g : Game) : (g true).toReal ≤ 1 := by
  simpa using NNReal.coe_le_coe.mpr (Game.succProbability_le_one g)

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
  set G_R := distinguishingGame
    (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0) adversary
  set G_U := distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary
  set M := PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))
  have hR := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m) noise adversary
  have hU := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m)
    (PMF.uniformOfFintype (ZMod q)) adversary
  rw [← uniformEnsemble_eq_realEnsemble, ← uniformEnsemble_eq_realEnsembleErrorSecret] at hU
  simp only [Game.coe_advantage, Game.coe_succProbability, hR, hU]
  have hδ0 : 0 ≤ (M.toOuterMeasure {A | A.det = 0}).toReal := ENNReal.toReal_nonneg
  have hδ1 := PMF.toOuterMeasure_toReal_le_one M {A | A.det = 0}
  have habs : |(G_R true).toReal - (G_U true).toReal| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [coe_toReal_game_le_one G_R, @ENNReal.toReal_nonneg (G_U true)],
     by linarith [coe_toReal_game_le_one G_U, @ENNReal.toReal_nonneg (G_R true)]⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - _)]
  nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr habs)]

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
  have hS := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (le_searchGame_reduceNormalSearch (n := n) (m := m) noise adversary)
  rw [toReal_bind_ite_apply_true] at hS
  have hδ0 : 0 ≤ ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
      {A | A.det = 0}).toReal := ENNReal.toReal_nonneg
  have hS1 := coe_toReal_game_le_one (searchGameErrorSecret n m q noise adversary)
  simp only [Game.coe_succProbability]
  nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hS1)]

/-! ### Polynomial-time Gauss–Jordan realization and PPT witnesses -/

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
      input (encList (encList encNat)) := by
  realize_ppt [decodeZModRows]

/-- `encodeNatRows` is computable in polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encodeNatRows {α : Type} {input : α ↪ List Bool}
    {rows : α → List (List ℕ)}
    (hrows : ComputableInPolyTime rows input (encList (encList encNat))) :
    ComputableInPolyTime (fun a => encodeNatRows (rows a)) input encBits :=
  (by
    have _ : ComputableInPolyTime Int.ofNat encNat encIntBin := ComputableInPolyTime.intBin_natCast
    realize_ppt : ComputableInPolyTime
      (fun a => (rows a).map (List.map Int.ofNat))
      input (encList (encList encIntBin))).encoding_comp

/-- `decodeZModVecRows` is computable in polynomial time for any binary modulus `q`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_decodeZModVecRows {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {word : α → List Bool}
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => decodeZModVecRows (q a) (word a)) input (encList encNat) := by
  realize_ppt [decodeZModVecRows]

/-- `encodeNatVec` is computable in polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encodeNatVec {α : Type} {input : α ↪ List Bool}
    {xs : α → List ℕ}
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => encodeNatVec (xs a)) input encBits :=
  (by
    have _ : ComputableInPolyTime Int.ofNat encNat encIntBin := ComputableInPolyTime.intBin_natCast
    realize_ppt : ComputableInPolyTime
      (fun a => (xs a).map Int.ofNat)
      input (encList encIntBin)).encoding_comp

private theorem intCast_emod_toNat_zmod {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (((z % (q : ℤ)).toNat : ℕ) : ZMod q) = (z : ZMod q) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), ZMod.intCast_mod]

private theorem decodeZModRows_getD_cast {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (i : Fin n) (j : Fin m) :
    (((decodeZModRows q word).getD i.val []).getD j.val 0 : ZMod q) =
      decodeMatrix n m q word i j := by
  dsimp only [decodeZModRows, decodeMatrix]
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i.val < (frames word).length
  · simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    by_cases hj : j.val < (frames ((frames word)[i.val])).length
    · simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      exact intCast_emod_toNat_zmod hq _
    · simp [List.getElem?_eq_none (not_lt.mp hj)]
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

/-- Entrywise cast of `decodeZModVecRows` agrees with `decodeZModVec`. -/
theorem decodeZModVecRows_getD_cast {n q : ℕ} (hq : 0 < q) (word : List Bool) (i : Fin n) :
    (((decodeZModVecRows q word).getD i.val 0 : ℕ) : ZMod q) = decodeZModVec n q word i := by
  dsimp only [decodeZModVecRows, decodeZModVec]
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i.val < (frames word).length
  · simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact intCast_emod_toNat_zmod hq _
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

/-- Canonical residue vectors encode identically under `encodeNatVec` and `encZModVec`. -/
theorem encodeNatVec_eq_encZModVec {n q : ℕ} [NeZero q] (xs : List ℕ)
    (v : Fin n → ZMod q) (hlen : xs.length = n) (hlt : ∀ x ∈ xs, x < q)
    (hcast : ∀ i : Fin n, (xs.getD i.val 0 : ZMod q) = v i) :
    encodeNatVec xs = encZModVec n q v := by
  have hxs : xs = List.ofFn fun i : Fin n => (v i).val := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    have hi : i < n := by simpa using hi₂
    have hmem : xs[i] < q := hlt xs[i] (List.getElem_mem hi₁)
    have hc : (xs[i] : ZMod q) = v ⟨i, hi⟩ := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁] using hcast ⟨i, hi⟩
    simp only [List.getElem_ofFn, ← hc, ZMod.val_natCast_of_lt hmem]
  dsimp only [encodeNatVec, encZModVec, Function.Embedding.coeFn_mk]
  rw [hxs, encList_eq_encList_bits_map (enc := encIntBin),
    encList_eq_encList_bits_map (enc := encZMod q), List.map_map]
  congr 1
  simp only [List.map_ofFn, Function.comp_def, encZMod, Function.Embedding.coeFn_mk,
    ZMod.cast_eq_val]
  rfl

/-- Canonical residue row tables encode identically under `encodeNatRows` and `encMatrix`. -/
theorem encodeNatRows_eq_encMatrix {m k q : ℕ} [NeZero q] (rows : List (List ℕ))
    (M : Matrix (Fin m) (Fin k) (ZMod q)) (hlen : rows.length = m)
    (hrow : ∀ row ∈ rows, row.length = k ∧ ∀ x ∈ row, x < q)
    (hcast : ∀ i : Fin m, ∀ j : Fin k, ((rows.getD i.val []).getD j.val 0 : ZMod q) = M i j) :
    encodeNatRows rows = encMatrix m k q M := by
  have hrows : rows = List.ofFn fun i : Fin m => List.ofFn fun j : Fin k => (M i j).val := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    have hi : i < m := by simpa using hi₂
    obtain ⟨hrlen, hrlt⟩ := hrow rows[i] (List.getElem_mem hi₁)
    simp only [List.getElem_ofFn]
    refine List.ext_getElem (by simp [hrlen]) fun j hj₁ hj₂ => ?_
    have hj : j < k := by simpa using hj₂
    have hmem : rows[i][j] < q := hrlt rows[i][j] (List.getElem_mem hj₁)
    have hc : (rows[i][j] : ZMod q) = M ⟨i, hi⟩ ⟨j, hj⟩ := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hj₁] using hcast ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.getElem_ofFn, ← hc, ZMod.val_natCast_of_lt hmem]
  dsimp only [encodeNatRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [hrows, encList_eq_encList_bits_map (enc := encList encIntBin),
    encList_eq_encList_bits_map (enc := encList (encZMod q)), List.map_map]
  congr 1
  simp only [List.map_ofFn, Function.comp_def]
  congr 1; funext i
  rw [encList_eq_encList_bits_map (enc := encIntBin),
    encList_eq_encList_bits_map (enc := encZMod q)]
  congr 1
  simp only [List.map_ofFn, Function.comp_def, encZMod, Function.Embedding.coeFn_mk,
    ZMod.cast_eq_val]
  rfl

/-- Build the initial Gauss–Jordan state `(true, [A | I])` of shape `n × (n + n)` with entries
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

/-- One Gauss–Jordan elimination step at column `k` on the augmented `n × (n + n)` matrix state
`(ok, M)` modulo `q`. -/
private def gaussStepRows (par : ℕ × ℕ) (acc : Bool × List (List ℕ)) (k : ℕ) :
    Bool × List (List ℕ) :=
  if !acc.1 || decide (par.2 = 0) then (false, [])
  else
    let pivots := gaussPivots par.1 k acc.2
    if pivots.isEmpty then (false, [])
    else (true, gaussElimRows par.1 par.2 k (pivots.headD 0) acc.2)

/-- Gauss–Jordan inversion of an `n × n` residue matrix modulo `q`, returning `(true, A⁻¹)` when
every column finds a pivot and `(false, [])` otherwise. -/
private def gaussInvRows (n q : ℕ) (Arows : List (List ℕ)) : Bool × List (List ℕ) :=
  let res := (List.range n).foldl (gaussStepRows (n, q)) (gaussInitRows n q Arows)
  if res.1 then (true, res.2.map fun row => row.drop n) else (false, [])

/-- Shape and residue-range invariant for the Gauss–Jordan fold state. -/
private def AugInv (n q : ℕ) (acc : Bool × List (List ℕ)) : Prop :=
  (acc.1 = false ∧ acc.2 = []) ∨
  (acc.1 = true ∧ 0 < q ∧ acc.2.length = n ∧
    ∀ row ∈ acc.2, row.length = n + n ∧ ∀ v ∈ row, v < q)

private theorem augInv_gaussInitRows (n q : ℕ) (Arows : List (List ℕ)) :
    AugInv n q (gaussInitRows n q Arows) := by
  dsimp only [gaussInitRows]
  by_cases hq : q = 0
  · simp [AugInv, hq]
  · have hqp : 0 < q := Nat.pos_of_ne_zero hq
    right
    refine ⟨by simp [hq], hqp, by simp [hq], fun row hrow => ?_⟩
    simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_map,
      List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    refine ⟨by simp, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.mod_lt _ hqp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      split_ifs
      · exact Nat.mod_lt _ hqp
      · exact hqp

private theorem augInv_gaussStepRows (n q : ℕ) (acc : Bool × List (List ℕ)) (k : ℕ) :
    AugInv n q (gaussStepRows (n, q) acc k) := by
  dsimp only [gaussStepRows]
  by_cases hbad : !acc.1 || decide (q = 0)
  · simp [AugInv, hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hq : 0 < q := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
      exact Nat.pos_of_ne_zero hbad.2
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      refine ⟨rfl, hq, by simp [gaussElimRows], fun row hrow => ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]
        refine ⟨by simp, fun v hv => ?_⟩
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.mod_lt _ hq
      · simp only [hik, ↓reduceIte]
        refine ⟨by simp, fun v hv => ?_⟩
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.mod_lt _ hq

private theorem length_enc_augInv {n q : ℕ} {acc : Bool × List (List ℕ)} (h : AugInv n q acc) :
    (encProd encBool (encList (encList encNat)) acc).length ≤
      3 + n * (2 * ((n + n) * (2 * (encNat q).length + 1)) + 1) := by
  have hprod : (encProd encBool (encList (encList encNat)) acc).length =
      3 + (encList (encList encNat) acc.2).length := by
    rw [length_encProd]
    simp [encBool]
  rw [hprod]
  rcases h with ⟨_, h2⟩ | ⟨_, _, hlen, hrows⟩
  · simp [h2]
  · refine Nat.add_le_add_left ?_ 3
    refine length_encList_le_mul (encList encNat) hlen.le fun row hrow => ?_
    obtain ⟨hrlen, hrv⟩ := hrows row hrow
    refine length_encList_le_mul encNat hrlen.le fun v hv => ?_
    simp only [encNat_apply]
    rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (hrv v hv).le

private theorem computableInPolyTime_gaussElimRows :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List ℕ) =>
        gaussElimRows p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary encNat) (encProd encUnary encUnary))
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  let encIn := encProd (encProd (encProd encUnary encNat) (encProd encUnary encUnary))
    (encList (encList encNat))
  have _ := @computableInPolyTime_powMod
  have hscaled : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List ℕ) =>
        let pivRow := p.2.getD p.1.2.2 []
        let invPiv := powMod p.1.1.2 (pivRow.getD p.1.2.1 0) (p.1.1.2 - 2)
        (List.range (p.1.1.1 + p.1.1.1)).map fun c => (pivRow.getD c 0 * invPiv) % p.1.1.2)
      encIn (encList encNat) := by
    polytime
  have hbody : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List (List ℕ)) × List ℕ =>
        let n := q.1.1.1.1
        let m := q.1.1.1.2
        let k := q.1.1.2.1
        let p := q.1.1.2.2
        let M := q.1.2
        let scaledPiv := q.2
        (List.range n).map fun i =>
          if i = k then scaledPiv
          else
            let srcRow := if i = p then M.getD k [] else M.getD i []
            let factor := srcRow.getD k 0
            (List.range (n + n)).map fun c =>
              (srcRow.getD c 0 + (m - (factor * scaledPiv.getD c 0) % m)) % m)
      (encProd encIn (encList encNat)) (encList (encList encNat)) := by
    polytime
  exact hbody.comp (ComputableInPolyTime.id'.prod hscaled)

private theorem computableInPolyTime_gaussStepRows :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (Bool × List (List ℕ))) × ℕ => gaussStepRows p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encNat) (encProd encBool (encList (encList encNat))))
        encUnary)
      (encProd encBool (encList (encList encNat))) := by
  let encPar := encProd encUnary encNat
  let encAcc := encProd encBool (encList (encList encNat))
  let encIn := encProd (encProd encPar encAcc) encUnary
  have hpiv : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (Bool × List (List ℕ))) × ℕ => gaussPivots p.1.1.1 p.2 p.1.2.2)
      encIn (encList encUnary) := by
    dsimp only [gaussPivots]
    refine ComputableInPolyTime.filterWithInput (by polytime) ?_
    polytime
  have helim : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (Bool × List (List ℕ))) × ℕ =>
        gaussElimRows p.1.1.1 p.1.1.2 p.2 ((gaussPivots p.1.1.1 p.2 p.1.2.2).headD 0) p.1.2.2)
      encIn (encList (encList encNat)) :=
    computableInPolyTime_gaussElimRows.comp
      (g := fun p : ((ℕ × ℕ) × (Bool × List (List ℕ))) × ℕ =>
        ((p.1.1, (p.2, (gaussPivots p.1.1.1 p.2 p.1.2.2).headD 0)), p.1.2.2))
      (by polytime)
  polytime [gaussStepRows]

private theorem computableInPolyTime_gaussInvRows :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => gaussInvRows p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) (encList (encList encNat)))
      (encProd encBool (encList (encList encNat))) := by
  let encPar := encProd encUnary encNat
  let encAcc := encProd encBool (encList (encList encNat))
  let encIn := encProd encPar (encList (encList encNat))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => gaussInitRows p.1.1 p.1.2 p.2) encIn encAcc := by
    polytime [gaussInitRows]
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        (List.range p.1.1).foldl (gaussStepRows p.1) (gaussInitRows p.1.1 p.1.2 p.2))
      encIn encAcc := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encA := encUnary) (encB := encAcc)
      (encL := encList encUnary) (encP := encPar)
      (par := Prod.fst) (list := fun p => List.range p.1.1)
      (init := fun p => gaussInitRows p.1.1 p.1.2 p.2) (step := gaussStepRows)
      (by polytime) (by polytime) hinit computableInPolyTime_gaussStepRows
      (fun p acc => AugInv p.1.1 p.1.2 acc)
      (fun p => augInv_gaussInitRows p.1.1 p.1.2 p.2)
      (fun p acc k _ _ => augInv_gaussStepRows p.1.1 p.1.2 acc k)
      (size := fun p => 3 + (encIn p).length *
        (2 * (((encIn p).length + (encIn p).length) * (2 * (encIn p).length + 1)) + 1))
      (PolyBounded.of_forall_le 16 3 fun p => by
        set L := (encIn p).length
        calc 3 + L * (2 * ((L + L) * (2 * L + 1)) + 1)
            = 8 * L ^ 3 + 4 * L ^ 2 + L + 3 := by ring
          _ ≤ 16 * L ^ 3 + 48 * L ^ 2 + 48 * L + 16 := by omega
          _ = 16 * (L + 1) ^ 3 := by ring)
      ?_
    intro p acc hinv
    have hn : p.1.1 ≤ (encIn p).length :=
      (by simp [encUnary_apply] : p.1.1 ≤ (encUnary p.1.1).length).trans
        ((length_le_encProd_left encUnary encNat p.1).trans
          (length_le_encProd_left encPar (encList (encList encNat)) p))
    have hq : (encNat p.1.2).length ≤ (encIn p).length :=
      (length_le_encProd_right encUnary encNat p.1).trans
        (length_le_encProd_left encPar (encList (encList encNat)) p)
    exact (length_enc_augInv hinv).trans (by gcongr)
  polytime [gaussInvRows]

/-! ### Algebraic correctness of Gauss–Jordan inversion -/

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
  have hL : leftMat n q (gaussInitRows n q Arows).2 = A := by
    ext i j
    dsimp only [leftMat, gaussInitRows]
    simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    rw [List.getElem?_append_left (by simp [j.isLt]), List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some, ZMod.natCast_mod]
    simpa [List.getD_eq_getElem?_getD] using hA i j
  have hR : rightMat n q (gaussInitRows n q Arows).2 = 1 := by
    ext i j
    dsimp only [rightMat, gaussInitRows]
    simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
      Matrix.one_apply]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some]
    by_cases hij : i = j
    · subst hij; simp [ZMod.natCast_mod]
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hval]
  refine ⟨augInv_gaussInitRows n q Arows, fun h => by simp [gaussInitRows, hq] at h,
    fun _ => ⟨by simp [hL, hR], by simp [hR], fun _ _ hr => (Nat.not_lt_zero _ hr).elim⟩⟩

private theorem det_eq_zero_of_no_pivot {A B C : Matrix (Fin n) (Fin n) (ZMod q)} {j : Fin n}
    (hCA : C * A = B) (hC : C.det ≠ 0)
    (hpre : ∀ i r : Fin n, r.val < j.val → B i r = if i = r then 1 else 0)
    (hcol : ∀ i : Fin n, j.val ≤ i.val → B i j = 0) : A.det = 0 := by
  let v : Fin n → ZMod q := fun r => if r.val < j.val then B r j else if r = j then -1 else 0
  have hvj : v j = -1 := by simp [v]
  have hBv : B *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hterm (r : Fin n) : B i r * v r =
        (if r.val < j.val then B i r * B r j else 0) +
          (if r = j then B i j * (-1) else 0) := by
      dsimp only [v]
      by_cases h1 : r.val < j.val
      · have hne : r ≠ j := fun h => by subst h; exact lt_irrefl _ h1
        simp [h1, hne]
      · by_cases h2 : r = j
        · subst h2; simp
        · simp [h1, h2]
    have hsplit : ∑ r : Fin n, B i r * v r =
        (∑ r : Fin n, if r.val < j.val then B i r * B r j else 0) + B i j * (-1) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    by_cases hi : i.val < j.val
    · have hsum : (∑ r : Fin n, if r.val < j.val then B i r * B r j else 0) = B i j := by
        rw [Finset.sum_eq_single i]
        · simp [hi, hpre i i hi]
        · intro r _ hri
          split_ifs with hr
          · simp [hpre i r hr, hri.symm]
          · rfl
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum]; ring
    · have hsum : (∑ r : Fin n, if r.val < j.val then B i r * B r j else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          split_ifs with hr
          · have hne : i ≠ r := fun h => hi (h ▸ hr)
            simp [hpre i r hr, hne]
          · rfl
      rw [hsum, hcol i (not_lt.mp hi)]; ring
  by_contra hA
  have hBu : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (by rw [← hCA, Matrix.det_mul]; exact mul_ne_zero hC hA)
  have hv0 : v = 0 := by
    calc v = (B⁻¹ * B) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hBu, Matrix.one_mulVec]
      _ = B⁻¹ *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hBv, Matrix.mulVec_zero]
  have h10 : (-1 : ZMod q) = 0 := by rw [← hvj, hv0]; rfl
  exact neg_ne_zero.mpr one_ne_zero h10

private theorem exists_unit_mul_gaussStep (B : Matrix (Fin n) (Fin n) (ZMod q)) (j p : Fin n)
    (hp : B p j ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) (ZMod q), U.det ≠ 0 ∧
      ∀ (M : Matrix (Fin n) (Fin n) (ZMod q)) (i c : Fin n),
        (U * M) i c =
          if i = j then M p c * (B p j)⁻¹
          else M (Equiv.swap j p i) c - B (Equiv.swap j p i) j * (M p c * (B p j)⁻¹) := by
  let P : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.of fun i r => if r = Equiv.swap j p i then 1 else 0
  let D : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.diagonal fun i => if i = j then (B p j)⁻¹ else 1
  let N : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.of fun i r => if r = j ∧ i ≠ j then B (Equiv.swap j p i) j else 0
  let L : Matrix (Fin n) (Fin n) (ZMod q) := 1 - N
  have hPP : P * P = 1 := by
    ext i c
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self]
    simp [eq_comm]
  have hPdet : P.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hPP).ne_zero
  have hDdet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs
    · exact inv_ne_zero hp
    · exact one_ne_zero
  have hNN : N * N = 0 := by
    ext i c
    simpa [Matrix.mul_apply] using Finset.sum_eq_zero fun r _ => by
      by_cases hr : r = j <;> simp [N, hr]
  have hLdet : L.det ≠ 0 := by
    have hinv : (1 + N) * L = 1 := by
      dsimp only [L]; rw [add_mul, one_mul, mul_sub, mul_one, hNN, sub_zero, sub_add_cancel]
    exact (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  have hPM (M : Matrix (Fin n) (Fin n) (ZMod q)) (i c : Fin n) :
      (P * M) i c = M (Equiv.swap j p i) c := by
    simp [Matrix.mul_apply, P]
  have hDPM (M : Matrix (Fin n) (Fin n) (ZMod q)) (i c : Fin n) :
      (D * (P * M)) i c = if i = j then (B p j)⁻¹ * M p c else M (Equiv.swap j p i) c := by
    rw [Matrix.diagonal_mul]
    split_ifs with hi
    · subst hi; simp [hPM]
    · simp [hPM]
  refine ⟨L * (D * P),
    (by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero hLdet (mul_ne_zero hDdet hPdet)),
    fun M i c => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hsub : (L * (D * (P * M))) i c =
      (D * (P * M)) i c - (N * (D * (P * M))) i c := by
    simp [L, Matrix.sub_mul]
  rw [hsub, hDPM, Matrix.mul_apply,
    Finset.sum_eq_single j (fun r _ hr => by simp [N, hr])
      (fun h => absurd (Finset.mem_univ j) h), hDPM]
  by_cases hi : i = j
  · subst hi; simp [N, mul_comm]
  · simp [N, hi, mul_comm]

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
    have hval : (leftMat n q M p j).val = (M.getD p.val []).getD j.val 0 := by
      simpa [leftMat] using ZMod.val_natCast_of_lt hp_lt_q
    rw [← hval]
    exact powMod_sub_two_zmod (leftMat n q M p j) hp_nz
  let scaledPiv : List ℕ := (List.range (n + n)).map fun c' =>
    ((M.getD p.val []).getD c' 0 * powMod q ((M.getD p.val []).getD j.val 0) (q - 2)) % q
  have hscaled : (scaledPiv.getD c 0 : ZMod q) =
      (((M.getD p.val []).getD c 0 : ℕ) : ZMod q) * (leftMat n q M p j)⁻¹ := by
    dsimp only [scaledPiv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some, ZMod.natCast_mod, Nat.cast_mul, hinvPiv]
  have hrow : (gaussElimRows n q j.val p.val M).getD i.val [] =
      if i.val = j.val then scaledPiv
      else
        let srcRow := if i.val = p.val then M.getD j.val [] else M.getD i.val []
        (List.range (n + n)).map fun c' =>
          (srcRow.getD c' 0 + (q - (srcRow.getD j.val 0 * scaledPiv.getD c' 0) % q)) % q := by
    dsimp only [gaussElimRows]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
      Option.getD_some]
  rw [hrow]
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte] using hscaled
  · have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hsrc : (if i.val = p.val then M.getD j.val [] else M.getD i.val []) =
        M.getD (Equiv.swap j p i).val [] := by
      by_cases hip : i = p
      · subst hip; simp [Equiv.swap_apply_right]
      · have hipv : i.val ≠ p.val := fun h => hip (Fin.ext h)
        simp [hipv, Equiv.swap_apply_of_ne_of_ne hij hip]
    simp only [hij, hijv, ↓reduceIte, hsrc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some, ← Nat.add_sub_assoc (Nat.mod_lt _ hqp).le,
      ZMod.natCast_add_sub_mod_eq_sub, Nat.cast_mul, hscaled]
    rfl

private theorem gaussPivots_headD_spec {M : List (List ℕ)} {k : ℕ} (hk : k < n)
    (hMlen : M.length = n) (hMrows : ∀ row ∈ M, row.length = n + n ∧ ∀ v ∈ row, v < q)
    (hne : (gaussPivots n k M).isEmpty = false) :
    ∃ (hp_lt : (gaussPivots n k M).headD 0 < n),
      k ≤ (gaussPivots n k M).headD 0 ∧
      (M.getD ((gaussPivots n k M).headD 0) []).getD k 0 < q ∧
      leftMat n q M ⟨(gaussPivots n k M).headD 0, hp_lt⟩ ⟨k, hk⟩ ≠ 0 := by
  have hp_mem : (gaussPivots n k M).headD 0 ∈ gaussPivots n k M := by
    cases h : gaussPivots n k M with
    | nil => simp [h] at hne
    | cons x xs => simp
  have hp_spec := List.mem_filter.mp hp_mem
  have hp_lt : (gaussPivots n k M).headD 0 < n := List.mem_range.mp hp_spec.1
  have hp_ge : k ≤ (gaussPivots n k M).headD 0 := by
    simpa using (Bool.and_eq_true_iff.mp hp_spec.2).1
  have hp_nz_nat : (M.getD ((gaussPivots n k M).headD 0) []).getD k 0 ≠ 0 := by
    simpa using (Bool.and_eq_true_iff.mp hp_spec.2).2
  set pIdx := (gaussPivots n k M).headD 0
  obtain ⟨hrlen, hrlt⟩ := hMrows (M[pIdx]'(by omega)) (List.getElem_mem _)
  have hget : (M.getD pIdx []).getD k 0 = (M[pIdx]'(by omega))[k]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pIdx < M.length),
      List.getElem?_eq_getElem (by omega : k < (M[pIdx]'(by omega)).length)]
  have hp_lt_q : (M.getD pIdx []).getD k 0 < q := hget ▸ hrlt _ (List.getElem_mem _)
  refine ⟨hp_lt, hp_ge, hp_lt_q, fun h0 => ?_⟩
  have hval := congrArg ZMod.val h0
  rw [leftMat, ZMod.val_natCast_of_lt hp_lt_q, ZMod.val_zero] at hval
  exact hp_nz_nat hval

private theorem gaussStateInv_step {A : Matrix (Fin n) (Fin n) (ZMod q)} {k : ℕ} (hk : k < n)
    {acc : Bool × List (List ℕ)} (hacc : GaussStateInv n q A k acc) :
    GaussStateInv n q A (k + 1) (gaussStepRows (n, q) acc k) := by
  have hq : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  refine ⟨augInv_gaussStepRows n q acc k, ?_, ?_⟩
  · intro hfalse
    cases ha : acc.1 with
    | false => exact hacc.2.1 ha
    | true =>
      obtain ⟨hCA, hCdet, hpre⟩ := hacc.2.2 ha
      have hemp : (gaussPivots n k acc.2).isEmpty = true := by
        by_contra h
        simp [gaussStepRows, ha, hq, Bool.eq_false_iff.mpr h] at hfalse
      refine det_eq_zero_of_no_pivot (j := ⟨k, hk⟩) hCA hCdet hpre fun i hi => ?_
      have hnotmem : i.val ∉ gaussPivots n k acc.2 := by
        rw [List.isEmpty_iff.mp hemp]
        simp
      simp only [gaussPivots, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, not_and, not_not] at hnotmem
      unfold leftMat
      rw [hnotmem i.isLt hi]
      exact Nat.cast_zero
  · intro htrue
    cases ha : acc.1 with
    | false => simp [gaussStepRows, ha] at htrue
    | true =>
      obtain ⟨hCA, hCdet, hpre⟩ := hacc.2.2 ha
      obtain ⟨_, _, hMlen, hMrows⟩ := hacc.1.resolve_left (by simp [ha])
      have hne : (gaussPivots n k acc.2).isEmpty = false := by
        by_contra h
        simp [gaussStepRows, ha, hq, Bool.eq_true_of_not_eq_false h] at htrue
      obtain ⟨hp_lt, hp_ge, hp_lt_q, hp_nz⟩ := gaussPivots_headD_spec hk hMlen hMrows hne
      let j : Fin n := ⟨k, hk⟩
      let p : Fin n := ⟨(gaussPivots n k acc.2).headD 0, hp_lt⟩
      change leftMat n q acc.2 p j ≠ 0 at hp_nz
      obtain ⟨U, hUdet, hUM⟩ := exists_unit_mul_gaussStep (leftMat n q acc.2) j p hp_nz
      have hMstep : (gaussStepRows (n, q) acc k).2 = gaussElimRows n q j.val p.val acc.2 := by
        simp [gaussStepRows, ha, hq, hne, j, p]
      have hL' : leftMat n q (gaussStepRows (n, q) acc k).2 = U * leftMat n q acc.2 := by
        ext i c
        rw [hMstep, hUM, leftMat, gaussElimRows_entry hp_lt_q hp_nz i c.val (by omega)]
        rfl
      have hR' : rightMat n q (gaussStepRows (n, q) acc k).2 = U * rightMat n q acc.2 := by
        ext i c
        rw [hMstep, hUM, rightMat, gaussElimRows_entry hp_lt_q hp_nz i (n + c.val) (by omega)]
        rfl
      refine ⟨by rw [hL', hR', Matrix.mul_assoc, hCA],
        by rw [hR', Matrix.det_mul]; exact mul_ne_zero hUdet hCdet, fun i r hr => ?_⟩
      rw [hL', hUM]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
      · have hrj : r ≠ j := fun h => by
          subst h
          exact lt_irrefl _ hrlt
        have hrp : r ≠ p := fun h => by
          have hpv : k ≤ p.val := hp_ge
          subst h
          omega
        have hpr : leftMat n q acc.2 p r = 0 := by
          rw [hpre p r hrlt, ite_eq_right hrp.symm]
        by_cases hij : i = j
        · subst hij
          simp [hpr, hrj.symm]
        · have hiff : Equiv.swap j p i = r ↔ i = r := by
            conv_lhs => rhs; rw [← Equiv.swap_apply_of_ne_of_ne hrj hrp]
            exact (Equiv.swap j p).apply_eq_iff_eq
          simp [hij, hpr, hpre _ r hrlt, hiff]
      · have hrj : r = j := Fin.ext hreq
        subst hrj
        by_cases hij : i = j
        · subst hij
          simp [mul_inv_cancel₀ hp_nz]
        · simp [hij, mul_inv_cancel₀ hp_nz]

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
    have hdet0 : A.det = 0 := hinv.2.1 hres
    exact ⟨by simp [gaussInvRows, res, hres, hdet0], fun h => (h hdet0).elim⟩
  | true =>
    obtain ⟨hCA, _, hB1⟩ := hinv.2.2 hres
    have hBid : leftMat n q res.2 = 1 := by
      ext i j; simpa [Matrix.one_apply] using hB1 i j j.isLt
    have hCA1 : rightMat n q res.2 * A = 1 := hCA.trans hBid
    have hdet : A.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hCA1).ne_zero
    have hRinv : rightMat n q res.2 = A⁻¹ := (Matrix.inv_eq_left_inv hCA1).symm
    obtain ⟨_, _, hlen, hrows⟩ := hinv.1.resolve_left (by simp [hres])
    refine ⟨by simp [gaussInvRows, res, hres, hdet],
      fun _ => ⟨by simp [gaussInvRows, res, hres, hlen], ?_, ?_⟩⟩
    · intro row hrow
      simp only [gaussInvRows, res, hres, ↓reduceIte, List.mem_map] at hrow
      obtain ⟨r, hr, rfl⟩ := hrow
      obtain ⟨hrlen, hrv⟩ := hrows r hr
      exact ⟨by simp [hrlen], fun v hv => hrv v (List.mem_of_mem_drop hv)⟩
    · intro i j
      simp only [gaussInvRows, res, hres, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem (by omega : i.val < res.2.length),
        Option.map_some, Option.getD_some, List.getElem?_drop]
      have hri : res.2[i.val]?.getD [] = res.2[i.val]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega : i.val < res.2.length), Option.getD_some]
      rw [← hRinv, rightMat]
      simp only [List.getD_eq_getElem?_getD, hri]
      rfl

end GaussCorrectness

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

private theorem computableInPolyTime_gaussInvTop {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime
      (fun a => gaussInvRows (n a) (q a) (extractTopARows (n a) (decodeZModRows (q a) (word a))))
      input (encProd encBool (encList (encList encNat))) := by
  have _ := computableInPolyTime_decodeZModRows hq hword
  have htop : ComputableInPolyTime
      (fun a => extractTopARows (n a) (decodeZModRows (q a) (word a)))
      input (encList (encList encNat)) := by
    polytime [extractTopARows]
  exact computableInPolyTime_gaussInvRows.comp ((hn.prod hq).prod htop)

/-- `prepareNormalWord` is computable in polynomial time. -/
theorem computableInPolyTime_prepareNormalWord {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => prepareNormalWord (n a) (m a) (q a) (word a))
      input (encProd encBool encBits) := by
  have _ := ComputableInPolyTime.binary_sum
  have _ := computableInPolyTime_decodeZModRows hq hword
  have _ := computableInPolyTime_gaussInvTop hn hq hword
  have hrowA : ComputableInPolyTime
      (fun p : (α × ℕ) × List ℕ =>
        let a := p.1.1
        let a2Row := p.2
        let invRows := (gaussInvRows (n a) (q a)
          (extractTopARows (n a) (decodeZModRows (q a) (word a)))).2
        (List.range (n a)).map fun j =>
          let dot := ((List.range (n a)).map fun r =>
            (a2Row.getD (r + 1) 0 * (invRows.getD r []).getD j 0) % q a).sum % q a
          (q a - dot) % q a)
      (encProd (encProd input encUnary) (encList encNat)) (encList encNat) := by
    polytime
  have htrans : ComputableInPolyTime
      (fun a => transformAugRows (n a) (m a) (q a)
        (gaussInvRows (n a) (q a) (extractTopARows (n a) (decodeZModRows (q a) (word a)))).2
        (decodeZModRows (q a) (word a)))
      input (encList (encList encNat)) := by
    let encLoop := encProd input encUnary
    have hstep : ComputableInPolyTime
        (fun p : α × ℕ =>
          let a := p.1
          let i := p.2
          let AbRows := decodeZModRows (q a) (word a)
          let invRows := (gaussInvRows (n a) (q a) (extractTopARows (n a) AbRows)).2
          let a2Row := AbRows.getD (n a + i) []
          let rowA' := (List.range (n a)).map fun j =>
            let dot := ((List.range (n a)).map fun r =>
              (a2Row.getD (r + 1) 0 * (invRows.getD r []).getD j 0) % q a).sum % q a
            (q a - dot) % q a
          let dotB := ((List.range (n a)).map fun j =>
            (rowA'.getD j 0 * (AbRows.getD j []).getD 0 0) % q a).sum % q a
          let b' := (a2Row.getD 0 0 + dotB) % q a
          b' :: rowA')
        encLoop (encList encNat) := by
      have ha2 : ComputableInPolyTime
          (fun p : α × ℕ => (decodeZModRows (q p.1) (word p.1)).getD (n p.1 + p.2) [])
          encLoop (encList encNat) := by polytime
      have hrowA' := hrowA.comp (ComputableInPolyTime.id'.prod ha2)
      polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  have henc := computableInPolyTime_encodeNatRows htrans
  polytime [prepareNormalWord]

/-- `recoverNormalSearchWord` is computable in polynomial time. -/
theorem computableInPolyTime_recoverNormalSearchWord {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {word guessWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits)
    (hguess : ComputableInPolyTime guessWord input encBits) :
    ComputableInPolyTime (fun a => recoverNormalSearchWord (n a) (q a) (word a) (guessWord a))
      input encBits := by
  have _ := ComputableInPolyTime.binary_sum
  have _ := computableInPolyTime_decodeZModRows hq hword
  have _ := computableInPolyTime_gaussInvTop hn hq hword
  have _ := computableInPolyTime_decodeZModVecRows hq hguess
  have hsec : ComputableInPolyTime
      (fun a => recoverSecretRows (n a) (q a)
        (gaussInvRows (n a) (q a) (extractTopARows (n a) (decodeZModRows (q a) (word a)))).2
        (decodeZModRows (q a) (word a)) (guessWord a))
      input (encList encNat) := by
    polytime [recoverSecretRows]
  exact computableInPolyTime_encodeNatVec hsec

private theorem extractTopARows_cast {n m q : ℕ} (hq : 0 < q) (word : List Bool) (i j : Fin n) :
    (((extractTopARows n (decodeZModRows q word)).getD i.val []).getD j.val 0 : ZMod q) =
      topBlock (fun r c => decodeMatrix (n + m) (n + 1) q word r c.succ) i j := by
  simp only [extractTopARows, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    topBlock]
  simpa [List.getD_eq_getElem?_getD] using
    decodeZModRows_getD_cast (n := n + m) (m := n + 1) hq word (Fin.castAdd m i) j.succ

private theorem transformAugRows_eq_encMatrix {n m q : ℕ} [Fact (Nat.Prime q)]
    (word : List Bool) (invRows : List (List ℕ)) (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hinv : ∀ r j : Fin n, ((invRows.getD r.val []).getD j.val 0 : ZMod q) = inv r j) :
    encodeNatRows (transformAugRows n m q invRows (decodeZModRows q word)) =
      encMatrix m (n + 1) q (transformAugmented inv (decodeMatrix (n + m) (n + 1) q word)) := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  refine encodeNatRows_eq_encMatrix _ _ (by simp [transformAugRows]) ?_ ?_
  · intro row hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ hqp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ hqp
  · intro i c
    let Ab := decodeMatrix (n + m) (n + 1) q word
    let A : Matrix (Fin (n + m)) (Fin n) (ZMod q) := fun r k => Ab r k.succ
    let b : Fin (n + m) → ZMod q := fun r => Ab r 0
    have hA' (j : Fin n) :
        (((q - ((List.range n).map fun r =>
          (((decodeZModRows q word).getD (n + i.val) []).getD (r + 1) 0 *
            (invRows.getD r []).getD j.val 0) % q).sum % q) % q : ℕ) : ZMod q) =
          (-(bottomBlock A * inv)) i j := by
      rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, List.sum_map_range, Nat.cast_sum,
        Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ZMod.natCast_mod, Nat.cast_mul, hinv r j]
      have hba := decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word
        (Fin.natAdd n i) r.succ
      simpa [bottomBlock, A, Ab, Fin.natAdd] using congrArg (· * inv r j) hba
    simp only [transformAugRows, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    refine Fin.cases ?_ (fun j => ?_) c
    · simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, transformAugmented,
        transform, Fin.cons_zero, ZMod.natCast_mod, Nat.cast_add, Pi.add_apply, Matrix.mulVec,
        dotProduct]
      rw [List.sum_map_range, Nat.cast_sum]
      congr 1
      · simpa [bottomVec, b, Ab, Fin.natAdd, List.getD_eq_getElem?_getD] using
          decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.natAdd n i) 0
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [ZMod.natCast_mod, Nat.cast_mul, List.getElem?_range j.isLt, Option.map_some,
          Option.getD_some]
        have hAj : (((q - ((List.range n).map fun r =>
            (((decodeZModRows q word)[n + i.val]?.getD [])[r + 1]?.getD 0 *
              (invRows[r]?.getD [])[j.val]?.getD 0) % q).sum % q) % q : ℕ) : ZMod q) =
            (-(bottomBlock A * inv)) i j := by
          simpa only [List.getD_eq_getElem?_getD] using hA' j
        have hb1 : ((((decodeZModRows q word)[j.val]?.getD [])[0]?.getD 0 : ℕ) : ZMod q) =
            topVec b j := by
          simpa [topVec, b, Ab, Fin.castAdd, List.getD_eq_getElem?_getD] using
            decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.castAdd m j) 0
        rw [hAj, hb1]
    · simp only [Fin.val_succ, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some, transformAugmented,
        transform, Fin.cons_succ]
      exact hA' j

private theorem recoverSecretRows_eq_encZModVec {n m q : ℕ} [Fact (Nat.Prime q)]
    (word guessWord : List Bool) (invRows : List (List ℕ)) (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hinv : ∀ r j : Fin n, ((invRows.getD r.val []).getD j.val 0 : ZMod q) = inv r j) :
    encodeNatVec (recoverSecretRows n q invRows (decodeZModRows q word) guessWord) =
      encZModVec n q (inv *ᵥ (topVec (fun r => decodeMatrix (n + m) (n + 1) q word r 0) -
        decodeZModVec n q guessWord)) := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  refine encodeNatVec_eq_encZModVec _ _ (by simp [recoverSecretRows]) ?_ ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hqp
  · intro i
    simp only [recoverSecretRows, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, ZMod.natCast_mod,
      Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [List.sum_map_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ZMod.natCast_mod, Nat.cast_mul, ← Nat.add_sub_assoc (Nat.mod_lt _ hqp).le,
      ZMod.natCast_add_sub_mod_eq_sub]
    have hi : (((invRows.getD i.val []).getD j.val 0 : ℕ) : ZMod q) = inv i j := hinv i j
    have hb1 : (((decodeZModRows q word).getD j.val []).getD 0 0 : ZMod q) =
        topVec (fun r => decodeMatrix (n + m) (n + 1) q word r 0) j := by
      simpa [topVec, Fin.castAdd] using
        decodeZModRows_getD_cast (n := n + m) (m := n + 1) hqp word (Fin.castAdd m j) 0
    have he1 := decodeZModVecRows_getD_cast (n := n) hqp guessWord j
    simp only [List.getD_eq_getElem?_getD] at hi hb1 he1
    rw [hi, hb1, he1]

/-- Unfold `reduceNormalDecision` in terms of `prepareNormalWord`. -/
theorem reduceNormalDecision_eq_prepare {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool) (word : List Bool) :
    reduceNormalDecision (n := n) (m := m) (q := q) adversary word =
      if (prepareNormalWord n m q word).1 then adversary (prepareNormalWord n m q word).2
      else pure false := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A1 := topBlock (fun i j => Ab i j.succ)
  obtain ⟨hflag, hsome⟩ := gaussInvRows_spec A1 (extractTopARows n (decodeZModRows q word))
    (extractTopARows_cast (m := m) hqp word)
  dsimp only [reduceNormalDecision, prepareNormalWord]
  rw [gaussInv?_eq]
  change (match (if A1.det = 0 then none else some A1⁻¹) with
      | none => pure false
      | some inv => adversary (encMatrix m (n + 1) q (transformAugmented inv Ab))) = _
  by_cases hdet : A1.det = 0
  · simp [hdet, hflag]
  · obtain ⟨_, _, hinvCast⟩ := hsome hdet
    have henc := transformAugRows_eq_encMatrix (m := m) word _ A1⁻¹ hinvCast
    simp [hdet, hflag, henc, Ab]

/-- Unfold `reduceNormalSearch` in terms of `prepareNormalWord` and `recoverNormalSearchWord`. -/
theorem reduceNormalSearch_eq_prepare {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool)) (word : List Bool) :
    reduceNormalSearch (n := n) (m := m) (q := q) adversary word =
      if (prepareNormalWord n m q word).1 then
        (fun guessWord => recoverNormalSearchWord n q word guessWord) <$>
          adversary (prepareNormalWord n m q word).2
      else pure [] := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A1 := topBlock (fun i j => Ab i j.succ)
  obtain ⟨hflag, hsome⟩ := gaussInvRows_spec A1 (extractTopARows n (decodeZModRows q word))
    (extractTopARows_cast (m := m) hqp word)
  dsimp only [reduceNormalSearch, prepareNormalWord, recoverNormalSearchWord]
  rw [gaussInv?_eq]
  change (match (if A1.det = 0 then none else some A1⁻¹) with
      | none => pure []
      | some inv => do
        let guessWord ← adversary (encMatrix m (n + 1) q (transformAugmented inv Ab))
        pure (encZModVec n q (inv *ᵥ (topVec (fun i => Ab i 0) - decodeZModVec n q guessWord)))) = _
  by_cases hdet : A1.det = 0
  · simp [hdet, hflag]
  · obtain ⟨_, _, hinvCast⟩ := hsome hdet
    have henc := transformAugRows_eq_encMatrix (m := m) word _ A1⁻¹ hinvCast
    have hdecTrue : decide (A1.det ≠ 0) = true := decide_eq_true hdet
    simp only [hdet, ↓reduceIte, hflag, hdecTrue, henc, bind_pure_comp]
    congr 1
    funext guessWord
    exact (recoverSecretRows_eq_encZModVec (m := m) word guessWord _ A1⁻¹ hinvCast).symm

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
  have hcond : IsPPTOn input encBool fun a =>
      if (prepareNormalWord (n a) (m a) (q a) (word a)).1 then
        adversary (κ a) (prepareNormalWord (n a) (m a) (q a) (word a)).2
      else pure false :=
    IsPPTOn.cond hprep.fst' (hadversary.preprocess hκ hprep.snd')
      (ComputableInPolyTime.const false).isPPTOn
  exact hcond.congr fun a => congrArg ProbComp.eval
    (reduceNormalDecision_eq_prepare (adversary (κ a)) (word a)).symm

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
  isPPTOn_reduceNormalDecision (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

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
  have hrec := computableInPolyTime_recoverNormalSearchWord
    (hn.comp (ComputableInPolyTime.fst input encBits))
    (hq.comp (ComputableInPolyTime.fst input encBits))
    (hword.comp (ComputableInPolyTime.fst input encBits))
    (ComputableInPolyTime.snd input encBits)
  have hrun : IsPPTOn input encBits fun a =>
      (fun guessWord => recoverNormalSearchWord (n a) (q a) (word a) guessWord) <$>
        adversary (κ a) (prepareNormalWord (n a) (m a) (q a) (word a)).2 :=
    (hadversary.preprocess hκ hprep.snd').map_with hrec
  have hcond : IsPPTOn input encBits fun a =>
      if (prepareNormalWord (n a) (m a) (q a) (word a)).1 then
        (fun guessWord => recoverNormalSearchWord (n a) (q a) (word a) guessWord) <$>
          adversary (κ a) (prepareNormalWord (n a) (m a) (q a) (word a)).2
      else pure [] :=
    IsPPTOn.cond hprep.fst' hrun (ComputableInPolyTime.const []).isPPTOn
  exact hcond.congr fun a => congrArg ProbComp.eval
    (reduceNormalSearch_eq_prepare (adversary (κ a)) (word a)).symm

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
  isPPTOn_reduceNormalSearch (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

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
    ComputableInPolyTime inferredDim encBits encUnary := by
  polytime [inferredDim]

/-- `inferredSamples` is computable in polynomial time. -/
theorem computableInPolyTime_inferredSamples :
    ComputableInPolyTime inferredSamples encBits encUnary := by
  have _ := computableInPolyTime_inferredDim
  polytime [inferredSamples]

private theorem frames_encMatrix {r c q : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod q)) :
    frames (encMatrix r c q M) =
      (List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => M i j).map (encList (encZMod q)) :=
  frames_encList (encList (encZMod q)) _

private theorem inferredDim_encMatrix {n m q : ℕ}
    (Ab : Matrix (Fin (n + m)) (Fin (n + 1)) (ZMod q)) :
    inferredDim (encMatrix (n + m) (n + 1) q Ab) = n := by
  rw [inferredDim, frames_encMatrix]
  cases h : ((List.ofFn fun i : Fin (n + m) =>
      List.ofFn fun j : Fin (n + 1) => Ab i j).map (encList (encZMod q))) with
  | nil =>
    have h0 : n + m = 0 := by
      have hlen := congrArg List.length h
      simp only [List.length_map, List.length_ofFn, List.length_nil] at hlen
      exact hlen
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | cons r rs =>
    have hpos : 0 < n + m := by
      have hlen := congrArg List.length h
      simp only [List.length_map, List.length_ofFn, List.length_cons] at hlen
      omega
    have hr : r = encList (encZMod q) (List.ofFn fun j : Fin (n + 1) => Ab ⟨0, hpos⟩ j) := by
      have h0 := congrArg (fun l => l[0]?) h
      simp only [List.getElem?_cons_zero, List.getElem?_map, List.getElem?_ofFn, hpos, ↓reduceDIte,
        Option.map_some, Option.some.injEq] at h0
      exact h0.symm
    rw [List.headD_cons, hr, frames_encList, List.length_map, List.length_ofFn, Nat.add_sub_cancel]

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

private theorem advantage_errorSecret_le_four_mul_reduceNormalDecision (n m q : ℕ)
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (adversary : List Bool → ProbComp Bool) :
    Game.advantage
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          adversary)
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary) ≤
      4 * Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary))
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary)) := by
  have hR := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m) noise adversary
  have hU := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m)
    (PMF.uniformOfFintype (ZMod q)) adversary
  rw [← uniformEnsemble_eq_realEnsemble, ← uniformEnsemble_eq_realEnsembleErrorSecret] at hU
  have hqtr := quarter_le_one_sub_singularProb n q
  have hreal : (Game.advantage
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          adversary)
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary) : ℝ) ≤
      4 * Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary))
        (distinguishingGame
          (uniformEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) 0)
          (reduceNormalDecision (n := n) (m := m) (q := q) adversary)) := by
    simp only [Game.coe_advantage, Game.coe_succProbability]
    rw [hR, hU, ← mul_sub, abs_mul,
      abs_of_nonneg (a := 1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n)
        (ZMod q))).toOuterMeasure {A | A.det = 0}).toReal) (by linarith)]
    nlinarith [abs_nonneg ((distinguishingGame (realEnsembleErrorSecret (fun _ => n)
        (fun _ => m) (fun _ => q) (fun _ => noise) 0) adversary true).toReal -
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m)
        (fun _ => q) 0) adversary true).toReal)]
  exact_mod_cast hreal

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
    IsPPT encBool (normalDecisionReduction q adversary) := by
  have _ := computableInPolyTime_inferredDim
  have _ := computableInPolyTime_inferredSamples
  exact isPPTOn_reduceNormalDecision (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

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
  have hRred :
      distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ)
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) :=
    hcongr _
  have hUred :
      distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (normalDecisionReduction q adversary κ) =
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ)
          (reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ)) :=
    hcongr _
  rw [hRred, hUred]
  exact advantage_errorSecret_le_four_mul_reduceNormalDecision (n κ) (m κ) (q κ) (noise κ)
    (adversary κ)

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

private theorem succProbability_searchGameErrorSecret_le_four_mul_reduceNormalSearch (n m q : ℕ)
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (adversary : List Bool → ProbComp (List Bool)) :
    Game.succProbability (searchGameErrorSecret n m q noise adversary) ≤
      4 * Game.succProbability
        (searchGame n (n + m) q noise
          (reduceNormalSearch (n := n) (m := m) (q := q) adversary)) := by
  have hS := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (le_searchGame_reduceNormalSearch (n := n) (m := m) noise adversary)
  rw [toReal_bind_ite_apply_true] at hS
  have hqtr := quarter_le_one_sub_singularProb n q
  have hreal : (Game.succProbability (searchGameErrorSecret n m q noise adversary) : ℝ) ≤
      4 * Game.succProbability (searchGame n (n + m) q noise
        (reduceNormalSearch (n := n) (m := m) (q := q) adversary)) := by
    simp only [Game.coe_succProbability]
    nlinarith [ENNReal.toReal_nonneg (a := searchGameErrorSecret n m q noise adversary true)]
  exact_mod_cast hreal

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
    IsPPT encBits (normalSearchReduction q adversary) := by
  have _ := computableInPolyTime_inferredDim
  have _ := computableInPolyTime_inferredSamples
  exact isPPTOn_reduceNormalSearch (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) hadversary

/-- Pointwise factor-`4` concrete search bound for `normalSearchReduction` at parameter `κ`. -/
theorem succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (adversary : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) :
    Game.succProbability (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) ≤
      4 * Game.succProbability
        (searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ)) := by
  have hcongr :
      searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (normalSearchReduction q adversary κ) =
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ)
          (reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ)) := by
    simp only [searchGame, normalSearchReduction, inferredDim_encMatrix, inferredSamples_encMatrix]
  rw [hcongr]
  exact succProbability_searchGameErrorSecret_le_four_mul_reduceNormalSearch (n κ) (m κ) (q κ)
    (noise κ) (adversary κ)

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
    (by
      intro D _
      have heq (κ : ℕ) :
          realEnsemble (fun _ => 1) (fun _ => 1 + 1) (fun _ => 2)
            (fun _ => PMF.uniformOfFintype (ZMod 2)) κ =
            uniformEnsemble (fun _ => 1) (fun _ => 1 + 1) (fun _ => 2) κ :=
        (uniformEnsemble_eq_realEnsemble (n := 1) (q := 2) (k := 1 + 1)).symm
      simp only [heq, Game.advantage_self]
      exact negligible_zero)

end Cslib.Crypto.PrimeLWE
