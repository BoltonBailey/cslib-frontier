/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `p = 2` and `p = 4` Schatten Adversary Ceilings, Binary-Trie Involution, and `PARITY_n` Tightness

This module formalizes exact algebraic Schatten-`2m` trace powers `Tr((Mᵀ * M) ^ m)` over
semirings/rings, proves complete matrix adversary upper bounds for `p = 2` and `p = 4` via
binary-trie unitary involution and division-free `S_4` block-pinching contraction, and establishes
exact `2 * n` tightness on `Cslib.parity n` for all `n ≥ 2` (with all-`m` and rank-`2n` cyclic
matchings for `n ≥ 5`, plus the `PARITY_2` Hadamard witness). General matrix upper bounds for
`m ≥ 3` (`p ≥ 6`) are not formalized here.

1. **Exact algebraic Schatten-`2m` trace powers (`schattenTracePow`, `frobeniusSq`)**:
   Defined via `Matrix.trace ((Mᵀ * M) ^ m)` on `Cslib.BitString` fibers (`parityOnes`,
   `parityZeros` using `Cslib.parity`). Proves nonnegativity, definiteness
   (`schattenTracePow m M = 0 ↔ M = 0` for `m ≥ 1`), transpose symmetry, diagonal-sign unitary
   invariance, orthogonal block-sum additivity, and `p = 2` block submodularity with explicit
   Frobenius slack.
2. **Sharpness counterexamples**:
   * Failure of `restrictRect` block submodularity for `p = 4` at `α = 2` (`2 √7 < 6`) and at
     `α = 4` (`8 < 10`, over any linearly ordered commutative semiring).
   * Exact trace power `schattenTracePow m (fun _ _ => 1) = |α| ^ m * |β| ^ m` for all-ones
     matrices.
   * Invalidation of `ADV_{S_{2m}}^{2m}` for `m ≥ 2` on `OR_n` (`n ^ m > n` for `n ≥ 2` with
     every leaf restriction `≤ 1`, over any linearly ordered commutative semiring).
3. **Binary-trie involution and complete `p = 2`, `p = 4` ceilings**:
   * Binary-trie filtration `trieX` and difference layers `trieDiff`, with telescoping
     `Γ = ∑ i, trieDiff Γ i` and diagonal `±1` unitary involution
     `schattenTracePow m (X + d) = schattenTracePow m (X - d)` for every `m : ℕ`.
   * Complete self-contained matrix ceilings at `p = 2` (`frobeniusSq Γ ≤ 2 * n * M₀`, over any
     linearly ordered commutative ring) and at `p = 4` (`schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀`).
4. **Exact `2n` tightness for `Cslib.parity n`**:
   * Explicit `2n × 2n` cyclic Hamming-distance-1 matching `parityCyclicMat` for every `n ≥ 5`
     (with `schattenTracePow m = 2 * n` for all `m ≥ 1`, `rank = 2 * n`, and unit leaf
     restrictions).
   * Explicit `2 × 2` Hadamard witness `parityTwoHadamard` on `PARITY_2` (`H₂ᵀ * H₂ = 2 • 1`,
     `2 ^ (m + 1)` trace power, and unit leaf powers).
   * Combined exact `p = 2` tightness `parity_exact_frobenius_two_mul_n` for all `n ≥ 2` (the sharp
     threshold, since `n = 1` has `frobeniusSq Γ ≤ 1`) over any linearly ordered commutative ring.

The Lean formalization and elementary `p = 2, 4` binary-trie proofs are original (compare the
seminorm counterpart `seminorm_le_mul_sum_hadamard_of_signDiag` in
`CslibFrontier/Computability/Circuit/Formula/SpectralAdversaryFormula.lean`); background on
Karchmer–Wigderson games, Khrapchenko's method, and matrix/rank formula lower bounds appears in
[KarchmerWigderson1990], [Khrapchenko1971b], [Razborov1990], and [Jukna2012].

## Main definitions

* `Cslib.Circuits.Boolean.parityOnes`,
  `Cslib.Circuits.Boolean.parityZeros`: the `true`- and `false`-fibers of `Cslib.parity n`.
* `Cslib.Circuits.Boolean.schattenTracePow`,
  `Cslib.Circuits.Boolean.frobeniusSq`: exact algebraic Schatten-`2m` trace power and squared
  Frobenius norm.
* `Cslib.Circuits.Boolean.restrictRect`,
  `Cslib.Circuits.Boolean.restrictLeaf`,
  `Cslib.Circuits.Boolean.disagreementMask`: subrectangle, leaf-rectangle, and
  coordinate-disagreement matrix restrictions.
* `Cslib.Circuits.Boolean.signDiag`: diagonal `±1` matrix indexed by a Boolean predicate.
* `Cslib.Circuits.Boolean.trieX`,
  `Cslib.Circuits.Boolean.trieDiff`: binary-trie filtration and difference layers.
* `Cslib.Circuits.Boolean.parityCyclicMat`,
  `Cslib.Circuits.Boolean.parityTwoHadamard`: cyclic matching (`n ≥ 5`) and Hadamard (`n = 2`)
  adversary matrices on `Cslib.parity n`.

## Main results

* `Cslib.Circuits.Boolean.schattenTracePow_nonneg`,
  `Cslib.Circuits.Boolean.schattenTracePow_eq_zero_iff`,
  `Cslib.Circuits.Boolean.schattenTracePow_diag_sign_mul`: core algebraic properties and
  diagonal-sign unitary invariance of `schattenTracePow`.
* `Cslib.Circuits.Boolean.frobeniusSq_block_submodular_slack`,
  `Cslib.Circuits.Boolean.frobeniusSq_block_submodular`: exact `p = 2` block submodularity
  identity with Frobenius slack `‖S₁‖_F² + ‖S₂‖_F²` and resulting inequality.
* `Cslib.Circuits.Boolean.schatten4_submodularity_counterexample`,
  `Cslib.Circuits.Boolean.schatten4_alpha4_submodularity_counterexample`: exact `p = 4`
  `restrictRect` block-submodularity violations for `α = 2` and `α = 4`.
* `Cslib.Circuits.Boolean.or_invalidation_even_schatten`: `OR_n` invalidation of
  `ADV_{S_{2m}}^{2m}` for `m ≥ 2`, `n ≥ 2`.
* `Cslib.Circuits.Boolean.sum_trieDiff_eq`,
  `Cslib.Circuits.Boolean.schattenTracePow_trie_involution`,
  `Cslib.Circuits.Boolean.frobeniusSq_eq_sum_trieDiff`: binary-trie telescoping, unitary
  involution, and exact Frobenius layer decomposition.
* `Cslib.Circuits.Boolean.frobeniusSq_le_two_mul_n_mul_max_leaf`: exact `2 * n` upper bound on the
  Frobenius (`p = 2`) adversary.
* `Cslib.Circuits.Boolean.schatten4_le_eighteen_mul_sq_mul_max_leaf`: self-contained `p = 4`
  collapse `schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀`.
* `Cslib.Circuits.Boolean.parityCyclicMat_schattenTracePow`,
  `Cslib.Circuits.Boolean.parityCyclicMat_restrictLeaf_schattenTracePow`,
  `Cslib.Circuits.Boolean.parityCyclicMat_rank`: exact `2 * n` cyclic matching witness on
  `Cslib.parity n` for all `n ≥ 5`.
* `Cslib.Circuits.Boolean.parityTwoHadamard_transpose_mul_self`,
  `Cslib.Circuits.Boolean.parityTwoHadamard_schattenTracePow`: `H₂ᵀ * H₂ = 2 • 1` orthogonality
  and exact `PARITY_2` Hadamard trace powers.
* `Cslib.Circuits.Boolean.parity_exact_frobenius_two_mul_n`: sharp combined exact `p = 2` tightness
  (`2 * n`) for all `n ≥ 2` over any linearly ordered commutative ring.

## References

* [M. Karchmer, A. Wigderson, *Monotone circuits for connectivity require super-logarithmic depth*]
  [KarchmerWigderson1990]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of Π-schemes*]
  [Khrapchenko1971b]
* [A. A. Razborov, *Applications of matrix methods to the theory of lower bounds in computational
  complexity*][Razborov1990]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString
open scoped Matrix BigOperators

/-! ### Section 1: Parity Fibers and Matrix Restrictions -/

/-- The `true`-inputs of `Cslib.parity n` (odd Hamming weight). -/
@[expose] def parityOnes (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => Cslib.parity n x = true

/-- The `false`-inputs of `Cslib.parity n` (even Hamming weight). -/
@[expose] def parityZeros (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => Cslib.parity n x = false

/-- The `1`- and `0`-fibers of `PARITY_n` are disjoint. -/
theorem disjoint_parityOnes_parityZeros (n : ℕ) :
    Disjoint (parityOnes n) (parityZeros n) := by
  rw [Finset.disjoint_left]
  simp [parityOnes, parityZeros]

/-- Entrywise restriction of a matrix `M` to rows satisfying `P` and columns satisfying `Q`. -/
@[expose] def restrictRect {α β R : Type*} [Zero R] (M : Matrix α β R)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] : Matrix α β R :=
  fun a b => if P a ∧ Q b then M a b else 0

/-- Restriction of a matrix `Γ` on `A × B` to the leaf rectangle `X_{i, c}`. -/
@[expose] def restrictLeaf {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) (c : Bool) : Matrix A B R :=
  fun a b => if a.val i = c ∧ b.val i = !c then Γ a b else 0

/-- Restriction of `Γ` to pairs `(a, b)` that disagree at coordinate `i`. -/
@[expose] def disagreementMask {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) : Matrix A B R :=
  fun a b => if a.val i ≠ b.val i then Γ a b else 0

/-- `disagreementMask Γ i` decomposes as the sum of the two leaf restrictions `X_{i, false}` and
`X_{i, true}`. -/
theorem disagreementMask_eq_add {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddZeroClass R]
    (Γ : Matrix A B R) (i : Fin n) :
    disagreementMask Γ i = restrictLeaf Γ i false + restrictLeaf Γ i true := by
  ext a b
  simp only [disagreementMask, restrictLeaf, Matrix.add_apply]
  cases ha : a.val i <;> cases hb : b.val i <;> simp

/-- Diagonal `±1` matrix indexed by a predicate `P`. -/
@[expose] def signDiag {α R : Type*} [DecidableEq α] [Ring R] (P : α → Bool) : Matrix α α R :=
  Matrix.diagonal fun a => if P a then (-1 : R) else 1

/-- Every entry of `signDiag P` squares to `1`. -/
theorem signDiag_mul_self {α R : Type*} [Fintype α] [DecidableEq α] [Ring R] (P : α → Bool) :
    signDiag (R := R) P * signDiag P = 1 := by
  rw [signDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext a
  cases P a <;> simp

/-- `signDiag P` is symmetric. -/
theorem signDiag_transpose {α R : Type*} [DecidableEq α] [Ring R] (P : α → Bool) :
    (signDiag (R := R) P)ᵀ = signDiag P := by
  simp only [signDiag, Matrix.diagonal_transpose]

/-! ### Section 2: Exact Algebraic Schatten-`2m` Trace Power -/

/-- Exact algebraic Schatten-`2m` trace power `‖M‖_{S_{2m}}^{2m} = Tr((Mᵀ * M) ^ m)`. -/
@[expose] def schattenTracePow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Semiring R] (m : ℕ) (M : Matrix α β R) : R :=
  Matrix.trace ((Mᵀ * M) ^ m)

/-- Squared Frobenius norm `‖M‖_F² = Tr(Mᵀ * M)`, i.e. `schattenTracePow 1 M`. -/
abbrev frobeniusSq {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Semiring R]
    (M : Matrix α β R) : R :=
  schattenTracePow 1 M

/-- `Tr(Aᵀ * B)` expands as the entrywise inner product `∑ a, ∑ b, A a b * B a b`. -/
private theorem trace_transpose_mul_eq_sum {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A B : Matrix α β R) :
    Matrix.trace (Aᵀ * B) = ∑ a : α, ∑ b : β, A a b * B a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- `frobeniusSq M` equals the sum of squared entries `∑ a, ∑ b, (M a b) ^ 2`. -/
theorem frobeniusSq_eq_sum_sq {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Semiring R] (M : Matrix α β R) :
    frobeniusSq M = ∑ a : α, ∑ b : β, (M a b) ^ 2 := by
  simp only [frobeniusSq, schattenTracePow, pow_one, trace_transpose_mul_eq_sum, sq]

/-- `schattenTracePow m 0 = 0` for every `m ≥ 1`. -/
theorem schattenTracePow_zero_mat {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Semiring R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (0 : Matrix α β R) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  simp [schattenTracePow, pow_succ]

/-- For `m ≥ 1`, `schattenTracePow m Mᵀ = schattenTracePow m M`. -/
theorem schattenTracePow_transpose {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] {m : ℕ} (hm : 0 < m) (M : Matrix α β R) :
    schattenTracePow m Mᵀ = schattenTracePow m M := by
  simp only [schattenTracePow, Matrix.transpose_transpose]
  exact Matrix.trace_mul_pow_comm_of_ne_zero M Mᵀ (Nat.pos_iff_ne_zero.mp hm)

/-- Nonnegativity of `Tr(Aᵀ * A)` over any linearly ordered commutative ring. -/
private theorem trace_transpose_mul_self_nonneg {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix α β R) :
    0 ≤ Matrix.trace (Aᵀ * A) := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b)

/-- `Tr(Aᵀ * A) = 0` iff `A = 0` over any linearly ordered commutative ring. -/
private theorem trace_transpose_mul_self_eq_zero_iff {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix α β R) :
    Matrix.trace (Aᵀ * A) = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  rw [trace_transpose_mul_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b)] at h
  ext a b
  exact mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => mul_self_nonneg (A a b')).mp
      (h a (Finset.mem_univ a)) b (Finset.mem_univ b)

/-- Even powers of the Gram matrix `Mᵀ * M` factor as `((Mᵀ * M) ^ k)ᵀ * (Mᵀ * M) ^ k`. -/
private theorem gram_pow_even {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] (M : Matrix α β R) (k : ℕ) :
    (Mᵀ * M) ^ (2 * k) = ((Mᵀ * M) ^ k)ᵀ * (Mᵀ * M) ^ k := by
  rw [Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose, two_mul, pow_add]

/-- Odd powers of the Gram matrix `Mᵀ * M` factor as `(M * (Mᵀ * M) ^ k)ᵀ * (M * (Mᵀ * M) ^ k)`. -/
private theorem gram_pow_odd {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] (M : Matrix α β R) (k : ℕ) :
    (Mᵀ * M) ^ (2 * k + 1) = (M * (Mᵀ * M) ^ k)ᵀ * (M * (Mᵀ * M) ^ k) := by
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, ← pow_succ', ← pow_add,
    show k + (k + 1) = 2 * k + 1 by omega]

/-- `schattenTracePow m M` is nonnegative for every `m : ℕ` over any linearly ordered commutative
ring (including `ℚ` and `ℝ`), proved elementarily without spectral decomposition. -/
theorem schattenTracePow_nonneg {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (m : ℕ) (M : Matrix α β R) :
    0 ≤ schattenTracePow m M := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [schattenTracePow, gram_pow_even]
    exact trace_transpose_mul_self_nonneg _
  · rw [schattenTracePow, gram_pow_odd]
    exact trace_transpose_mul_self_nonneg _

/-- If a symmetric matrix `G` satisfies `G ^ r = 0` for `r ≥ 1`, then `G = 0`. -/
private theorem eq_zero_of_symm_pow_eq_zero {β R : Type*} [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {G : Matrix β β R} (hG : Gᵀ = G) :
    ∀ {r : ℕ}, 0 < r → G ^ r = 0 → G = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hpow
    obtain rfl | hr2 : r = 1 ∨ 2 ≤ r := by omega
    · simpa using hpow
    · set s := (r + 1) / 2
      have hsq : (G ^ s)ᵀ * G ^ s = 0 := by
        rw [Matrix.transpose_pow, hG, ← pow_add, show s + s = r + (s + s - r) by omega,
          pow_add, hpow, Matrix.zero_mul]
      exact ih s (by omega) (by omega) <|
        (trace_transpose_mul_self_eq_zero_iff _).mp (by rw [hsq, Matrix.trace_zero])

/-- Exact definiteness: for `m ≥ 1`, `schattenTracePow m M = 0 ↔ M = 0`. -/
theorem schattenTracePow_eq_zero_iff {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {m : ℕ} (hm : 0 < m)
    (M : Matrix α β R) :
    schattenTracePow m M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ schattenTracePow_zero_mat hm⟩
  have hG : (Mᵀ * M)ᵀ = Mᵀ * M := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG0 : Mᵀ * M = 0 := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [schattenTracePow, gram_pow_even, trace_transpose_mul_self_eq_zero_iff] at h
      exact eq_zero_of_symm_pow_eq_zero hG (by omega) h
    · rw [schattenTracePow, gram_pow_odd, trace_transpose_mul_self_eq_zero_iff] at h
      refine eq_zero_of_symm_pow_eq_zero hG (Nat.succ_pos k) ?_
      rw [pow_succ', Matrix.mul_assoc, h, Matrix.mul_zero]
  exact (trace_transpose_mul_self_eq_zero_iff M).mp (by rw [hG0, Matrix.trace_zero])

/-- Conjugation invariance of matrix powers under an involutive matrix (`U * U = 1`). -/
private theorem conj_pow_of_involution {β R : Type*} [Fintype β] [DecidableEq β] [Ring R]
    {U A : Matrix β β R} (hU : U * U = 1) (m : ℕ) :
    (U * A * U) ^ m = U * (A ^ m) * U := by
  induction m with
  | zero => simp [hU]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U, hU, Matrix.one_mul]

/-- Trace invariance under conjugation by an involution `U` (`U * U = 1`). -/
private theorem trace_conj_of_involution {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    {U A : Matrix β β R} (hU : U * U = 1) :
    Matrix.trace (U * A * U) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Diagonal-sign unitary invariance of `schattenTracePow m`. -/
theorem schattenTracePow_diag_sign_mul {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (m : ℕ) (P : α → Bool) (Q : β → Bool) (M : Matrix α β R) :
    schattenTracePow m (signDiag (R := R) P * M * signDiag (R := R) Q) = schattenTracePow m M := by
  have hgram : (signDiag (R := R) P * M * signDiag (R := R) Q)ᵀ *
        (signDiag (R := R) P * M * signDiag (R := R) Q) =
      signDiag (R := R) Q * (Mᵀ * M) * signDiag (R := R) Q := by
    simp only [Matrix.transpose_mul, signDiag_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (signDiag (R := R) P), signDiag_mul_self, Matrix.one_mul]
  rw [schattenTracePow, hgram, conj_pow_of_involution (signDiag_mul_self (R := R) Q),
    trace_conj_of_involution (signDiag_mul_self (R := R) Q)]
  rfl

/-- Power of a sum of two mutually annihilating matrices (`A * B = 0`, `B * A = 0`). -/
private theorem add_pow_of_mul_zero {β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    {A B : Matrix β β R} (hAB : A * B = 0) (hBA : B * A = 0) {m : ℕ} (hm : 0 < m) :
    (A + B) ^ m = A ^ m + B ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hA : A ^ (k + 1) * B = 0 := by rw [pow_succ, Matrix.mul_assoc, hAB, Matrix.mul_zero]
    have hB : B ^ (k + 1) * A = 0 := by rw [pow_succ, Matrix.mul_assoc, hBA, Matrix.mul_zero]
    rw [pow_succ, ih, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hA, hB, add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- Orthogonal direct-sum additivity of `schattenTracePow m` when `M₀` and `M₁` have orthogonal
columns and rows (`M₀ᵀ * M₁ = 0` and `M₀ * M₁ᵀ = 0`). -/
theorem schattenTracePow_add_of_orthogonal {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [CommSemiring R] {M₀ M₁ : Matrix α β R}
    (hcol : M₀ᵀ * M₁ = 0) (hrow : M₀ * M₁ᵀ = 0)
    {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (M₀ + M₁) = schattenTracePow m M₀ + schattenTracePow m M₁ := by
  have hcol10 : M₁ᵀ * M₀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hcol
  have hrow10 : M₁ * M₀ᵀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hrow
  have hgram : (M₀ + M₁)ᵀ * (M₀ + M₁) = M₀ᵀ * M₀ + M₁ᵀ * M₁ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hcol, hcol10, add_zero, zero_add]
  have hG01 : (M₀ᵀ * M₀) * (M₁ᵀ * M₁) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₀, hrow, Matrix.zero_mul, Matrix.mul_zero]
  have hG10 : (M₁ᵀ * M₁) * (M₀ᵀ * M₀) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₁, hrow10, Matrix.zero_mul, Matrix.mul_zero]
  rw [schattenTracePow, hgram, add_pow_of_mul_zero hG01 hG10 hm, Matrix.trace_add]
  rfl

/-- The two leaf restrictions `X_{i, false}` and `X_{i, true}` are mutually orthogonal, so
`schattenTracePow m (disagreementMask Γ i)` splits additively for every `m ≥ 1`. -/
theorem schattenTracePow_disagreementMask {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommSemiring R] (Γ : Matrix A B R) (i : Fin n) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (disagreementMask Γ i) =
      schattenTracePow m (restrictLeaf Γ i false) +
        schattenTracePow m (restrictLeaf Γ i true) := by
  rw [disagreementMask_eq_add]
  refine schattenTracePow_add_of_orthogonal ?_ ?_ hm <;>
  · ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictLeaf, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun z _ => by cases z.val i <;> simp

/-! ### Section 3: Frobenius Submodularity with Exact Slack & `p ≠ 2` Sharpness -/

/-- **Exact `p = 2` Frobenius block submodularity with slack:**
For any subsets `A₁, A₂` of rows and `B₁, B₂` of columns, the submodularity gap equals the
exact nonnegative Frobenius slack `‖S₁‖_F² + ‖S₂‖_F²` on the two corner blocks
`S₁ = (A₁ \ A₂) × (B₁ \ B₂)` and `S₂ = (A₂ \ A₁) × (B₂ \ B₁)`. -/
theorem frobeniusSq_block_submodular_slack {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (M : Matrix α β R) (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∪ A₂) (fun b => b ∈ B₁ ∩ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∩ A₂) (fun b => b ∈ B₁ ∪ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ \ A₂) (fun b => b ∈ B₁ \ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂ \ A₁) (fun b => b ∈ B₂ \ B₁)) =
      frobeniusSq (restrictRect M (fun a => a ∈ A₁) (fun b => b ∈ B₁)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂) (fun b => b ∈ B₂)) := by
  simp only [frobeniusSq_eq_sum_sq, restrictRect, ← Finset.sum_add_distrib,
    Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha1 : a ∈ A₁ <;> by_cases ha2 : a ∈ A₂ <;>
    by_cases hb1 : b ∈ B₁ <;> by_cases hb2 : b ∈ B₂ <;>
    simp only [ha1, ha2, hb1, hb2, and_true, and_false, or_true, or_false,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_pow two_ne_zero,
      add_zero, zero_add]

/-- **Frobenius block submodularity inequality (`p = 2`):** -/
theorem frobeniusSq_block_submodular {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : Matrix α β R) (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∪ A₂) (fun b => b ∈ B₁ ∩ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∩ A₂) (fun b => b ∈ B₁ ∪ B₂)) ≤
      frobeniusSq (restrictRect M (fun a => a ∈ A₁) (fun b => b ∈ B₁)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂) (fun b => b ∈ B₂)) := by
  rw [← frobeniusSq_block_submodular_slack M A₁ A₂ B₁ B₂, add_assoc]
  exact le_add_of_nonneg_right
    (add_nonneg (schattenTracePow_nonneg 1 _) (schattenTracePow_nonneg 1 _))

/-- Exact Schatten-`2m` trace power of the all-ones matrix on `α × β`:
`Tr((Jᵀ * J) ^ m) = |α| ^ m * |β| ^ m` for every `m ≥ 1`. -/
theorem schattenTracePow_const_one {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (fun (_ : α) (_ : β) => (1 : R)) =
      (Fintype.card α : R) ^ m * (Fintype.card β : R) ^ m := by
  let J : Matrix α β R := fun _ _ => 1
  let Jβ : Matrix β β R := fun _ _ => 1
  have hgram : Jᵀ * J = (Fintype.card α : R) • Jβ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    simp [J, Jβ]
  have hJpow : ∀ k : ℕ, Jβ ^ (k + 1) = (Fintype.card β : R) ^ k • Jβ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul]
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply]
      simp [Jβ, pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have htrJ : Matrix.trace Jβ = (Fintype.card β : R) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp [Jβ]
  change Matrix.trace ((Jᵀ * J) ^ (k + 1)) = _
  rw [hgram, smul_pow, hJpow k, smul_smul, Matrix.trace_smul, smul_eq_mul,
    htrJ, mul_assoc, ← pow_succ]

/-- `schattenTracePow m (restrictRect (M.map f) P Q)` commutes with a semiring hom `f`. -/
private theorem schattenTracePow_restrictRect_map {α β R S : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) (M : Matrix α β R)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    schattenTracePow m (restrictRect (M.map f) P Q) =
      f (schattenTracePow m (restrictRect M P Q)) := by
  have hrect : restrictRect (M.map f) P Q = (restrictRect M P Q).map f := by
    ext a b
    simp only [restrictRect, Matrix.map_apply, apply_ite f, map_zero]
  set N := restrictRect M P Q
  have hgram : (N.map f)ᵀ * N.map f = (Nᵀ * N).map f := by
    ext i j
    rw [← Matrix.transpose_map, ← RingHom.map_matrix_mul]
    rfl
  have hpow : ((Nᵀ * N).map f) ^ m = ((Nᵀ * N) ^ m).map f :=
    (map_pow (f.mapMatrix (m := β)) (Nᵀ * N) m).symm
  rw [hrect, schattenTracePow, schattenTracePow, hgram, hpow, Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- **Sharpness of `p = 4` block submodularity (`α = 2` counterexample):**
On `M = [[1, 1, 1], [1, 0, 0], [1, 0, 0]]` with `A₁ = B₁ = {0, 1}`, `A₂ = B₂ = {0, 2}`, each
`A_j × B_j` restriction has `Tr((M_jᵀ M_j)^2) = 7` while the `(∪, ∩)` and `(∩, ∪)` restrictions
each have `Tr((·)^2) = 9`, giving `2 √7 < 3 + 3 = 6`. -/
theorem schatten4_submodularity_counterexample :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (A₁ A₂ B₁ B₂ : Finset (Fin 3)),
      Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂))) <
        Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂))) := by
  let M₀ : Matrix (Fin 3) (Fin 3) ℕ := !![1, 1, 1; 1, 0, 0; 1, 0, 0]
  let A₁ : Finset (Fin 3) := {0, 1}
  let A₂ : Finset (Fin 3) := {0, 2}
  refine ⟨M₀.map (Nat.castRingHom ℝ), A₁, A₂, A₁, A₂, ?_⟩
  simp only [schattenTracePow_restrictRect_map,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁) (· ∈ A₁)) = 7 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₂) (· ∈ A₂)) = 7 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁ ∪ A₂) (· ∈ A₁ ∩ A₂)) = 9 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁ ∩ A₂) (· ∈ A₁ ∪ A₂)) = 9 by decide,
    map_ofNat]
  rw [show Real.sqrt (9 : ℝ) = 3 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h7 : Real.sqrt (7 : ℝ) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- **Failure of `p = 4, α = 4` block submodularity on the all-ones `3 × 1` column:**
With `A₁ = {0, 1}`, `A₂ = {0, 2}`, `B₁ = B₂ = {0}`, we get `2² + 2² = 8 < 10 = 3² + 1²` over any
linearly ordered commutative semiring. -/
theorem schatten4_alpha4_submodularity_counterexample {R : Type*}
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ (M : Matrix (Fin 3) (Fin 1) R) (A₁ A₂ : Finset (Fin 3)) (B₁ B₂ : Finset (Fin 1)),
      schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂)) <
        schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂)) := by
  let M₀ : Matrix (Fin 3) (Fin 1) ℕ := fun _ _ => 1
  let A₁ : Finset (Fin 3) := {0, 1}
  let A₂ : Finset (Fin 3) := {0, 2}
  let B : Finset (Fin 1) := {0}
  refine ⟨M₀.map (Nat.castRingHom R), A₁, A₂, B, B, ?_⟩
  simp only [schattenTracePow_restrictRect_map,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁) (· ∈ B)) = 4 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₂) (· ∈ B)) = 4 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁ ∪ A₂) (· ∈ B ∩ B)) = 9 by decide,
    show schattenTracePow 2 (restrictRect M₀ (· ∈ A₁ ∩ A₂) (· ∈ B ∪ B)) = 1 by decide,
    map_ofNat, map_one]
  norm_num

/-- **Invalidation of `ADV_{S_{2m}}^{2m}` for `m ≥ 2` on `OR_n`:**
On the disjoint `OR_n` fibers `A` (weight-1 inputs) and `B = {0^n}`, the all-ones `n × 1` matrix
`Γ` has `schattenTracePow m Γ = n ^ m > n` whenever `n ≥ 2` and `m ≥ 2`, while every leaf
restriction `restrictLeaf Γ i c` has trace power at most `1`. -/
theorem or_invalidation_even_schatten {R : Type*}
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (A B : Finset (BitString n)) (Γ : Matrix A B R),
      Disjoint A B ∧
        (∀ x ∈ A, ∃ i : Fin n, x i = true) ∧
        (∀ y ∈ B, ∀ i : Fin n, y i = false) ∧
        schattenTracePow m Γ = (n : R) ^ m ∧
        (n : R) < (n : R) ^ m ∧
        ∀ (i : Fin n) (c : Bool), schattenTracePow m (restrictLeaf Γ i c) ≤ 1 := by
  let eVec : Fin n → BitString n := fun i j => decide (j = i)
  let zeroVec : BitString n := fun _ => false
  let A : Finset (BitString n) := Finset.univ.image eVec
  let B : Finset (BitString n) := {zeroVec}
  let Γ : Matrix A B R := fun _ _ => 1
  have heInj : Function.Injective eVec := fun i₁ _ h => by simpa [eVec] using congrFun h i₁
  have hcardA : Fintype.card A = n := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ heInj,
      Finset.card_univ, Fintype.card_fin]
  have hcardB : Fintype.card B = 1 := by rw [Fintype.card_coe, Finset.card_singleton]
  have hm0 : 0 < m := by omega
  refine ⟨A, B, Γ, Finset.disjoint_singleton_right.mpr fun h => by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      simpa [eVec, zeroVec] using congrFun hi i,
    fun x hx => let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; ⟨i, by simp [← hi, eVec]⟩,
    fun y hy _ => by rw [Finset.mem_singleton.mp hy],
    by simpa only [Γ, hcardA, hcardB, Nat.cast_one, one_pow, mul_one] using
        schattenTracePow_const_one (α := A) (β := B) (R := R) hm0,
    by exact_mod_cast (show n < n ^ 2 by nlinarith).trans_le (Nat.pow_le_pow_right (by omega) hm),
    fun i c => ?_⟩
  cases c
  · rw [show restrictLeaf Γ i false = 0 by
      ext a b
      simp only [restrictLeaf, Matrix.zero_apply, Finset.mem_singleton.mp b.property, zeroVec,
        Bool.not_false, Bool.false_eq_true, and_false, ↓reduceIte],
      schattenTracePow_zero_mat hm0]
    exact zero_le_one
  · have hgram : (restrictLeaf Γ i true)ᵀ * restrictLeaf Γ i true = 1 := by
      ext ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      obtain rfl := Finset.mem_singleton.mp hb₁
      obtain rfl := Finset.mem_singleton.mp hb₂
      rw [Matrix.mul_apply, Matrix.one_apply_eq,
        Finset.sum_eq_single ⟨eVec i, Finset.mem_image_of_mem eVec (Finset.mem_univ i)⟩]
      · simp only [Matrix.transpose_apply, restrictLeaf, Γ, eVec, zeroVec, decide_true,
          Bool.not_true, and_self, ↓reduceIte, mul_one]
      · rintro ⟨a, ha⟩ _ hane
        rcases Finset.mem_image.mp ha with ⟨j, _, hj⟩
        have hji : i ≠ j := fun h => hane (Subtype.ext (hj.symm.trans (congrArg eVec h.symm)))
        simp only [Matrix.transpose_apply, restrictLeaf, ← hj, eVec, decide_eq_true_eq, hji,
          false_and, ↓reduceIte, zero_mul]
      · exact fun hnot => absurd (Finset.mem_univ _) hnot
    rw [schattenTracePow, hgram, one_pow, Matrix.trace_one, hcardB, Nat.cast_one]

/-! ### Section 4: Binary-Trie Filtration, Hermitian Dilation, and Sign Cancellation -/

/-- Binary-trie filtration `X_k`: restricts `Γ` to pairs `(a, b)` that agree
on the first `n - k` coordinates `0, 1, ..., n - k - 1`. -/
@[expose] def trieX {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (k : ℕ) : Matrix A B R :=
  fun a b => if ∀ j : Fin n, j.val < n - k → a.val j = b.val j then Γ a b else 0

/-- Binary-trie difference layer `B_i`: restricts `Γ` to pairs `(a, b)` that agree on all
coordinates `< i` and disagree at coordinate `i`. -/
@[expose] def trieDiff {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) : Matrix A B R :=
  fun a b =>
    if (∀ j : Fin n, j.val < i.val → a.val j = b.val j) ∧ a.val i ≠ b.val i then Γ a b else 0

/-- Agreement on coordinates `< idx + 1` splits into prefix `< idx` and coordinate `idx`. -/
private theorem agree_lt_succ_iff {n : ℕ} (a b : BitString n) (idx : Fin n) :
    (∀ j : Fin n, j.val < idx.val + 1 → a j = b j) ↔
      (∀ j : Fin n, j.val < idx.val → a j = b j) ∧ a idx = b idx := by
  refine ⟨fun h => ⟨fun j hj => h j (by omega), h idx (Nat.lt_succ_self _)⟩, ?_⟩
  rintro ⟨hp, hb⟩ j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
  · exact hp j hlt
  · exact Fin.ext heq ▸ hb

/-- At `k = 0`, disjointness of `A` and `B` forces `trieX Γ 0 = 0`. -/
theorem trieX_zero {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    trieX Γ 0 = 0 := by
  ext a b
  simp only [trieX, Nat.sub_zero, Matrix.zero_apply, ite_eq_right_iff]
  intro heq
  exact absurd ((funext fun j => heq j j.isLt) ▸ b.property)
    (Finset.disjoint_left.mp hdisj a.property)

/-- At `k = n`, the prefix condition is vacuous, so `trieX Γ n = Γ`. -/
theorem trieX_full {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) :
    trieX Γ n = Γ := by
  ext a b
  simp [trieX]

/-- Exact filtration step: `trieX Γ (k + 1) = trieX Γ k + trieDiff Γ ⟨n - 1 - k, ...⟩`. -/
theorem trieX_succ {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddZeroClass R]
    (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    trieX Γ (k + 1) = trieX Γ k + trieDiff Γ ⟨n - 1 - k, by omega⟩ := by
  ext a b
  set idx : Fin n := ⟨n - 1 - k, by omega⟩
  have hsub : n - (k + 1) = idx.val := by simp only [idx]; omega
  have hsub' : n - k = idx.val + 1 := by simp only [idx]; omega
  simp only [trieX, trieDiff, Matrix.add_apply, hsub, hsub', agree_lt_succ_iff]
  by_cases hp : ∀ j : Fin n, j.val < idx.val → a.val j = b.val j
  · simp only [eq_true hp, true_and, ↓reduceIte]
    by_cases hb : a.val idx = b.val idx <;>
      simp only [hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
  · simp only [hp, false_and, ↓reduceIte, add_zero]

/-- **Exact binary-trie telescoping identity:** for disjoint `A, B`, `Γ = ∑ i, trieDiff Γ i`. -/
theorem sum_trieDiff_eq {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddCommMonoid R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    ∑ i : Fin n, trieDiff Γ i = Γ := by
  ext a b
  let S : Finset (Fin n) := Finset.univ.filter fun i => a.val i ≠ b.val i
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hab : a.val = b.val := funext fun i => not_not.mp fun hi => by
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    exact Finset.disjoint_left.mp hdisj a.property (hab ▸ b.property)
  let i₀ : Fin n := S.min' hSne
  have hi₀_ne : a.val i₀ ≠ b.val i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hi₀_pref : ∀ j : Fin n, j.val < i₀.val → a.val j = b.val j := fun j hj =>
    not_not.mp fun hjne => Nat.not_lt_of_ge
      (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)) hj
  rw [Matrix.sum_apply, Finset.sum_eq_single i₀]
  · exact ite_eq_left ⟨hi₀_pref, hi₀_ne⟩
  · intro i _ hine
    refine ite_eq_right fun ⟨hpref, hne_i⟩ => ?_
    rcases lt_or_gt_of_ne hine with hlt | hgt
    · exact hne_i (hi₀_pref i hlt)
    · exact hi₀_ne (hpref i₀ hgt)
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

/-- **Unitary involution step:**
Conjugating `trieX Γ k + trieDiff Γ i` (with `i = n - 1 - k`) by the coordinate-`i` diagonal
`±1` matrices flips the sign of `trieDiff Γ i` while fixing `trieX Γ k`. -/
theorem trie_sign_involution {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [CommRing R]
    (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    let idx : Fin n := ⟨n - 1 - k, by omega⟩
    signDiag (fun a : A => a.val idx) * (trieX Γ k + trieDiff Γ idx) *
        signDiag (fun b : B => b.val idx) =
      trieX Γ k - trieDiff Γ idx := by
  intro idx
  ext a b
  have hsub' : n - k = idx.val + 1 := by simp only [idx]; omega
  simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.sub_apply, trieX, trieDiff, hsub', agree_lt_succ_iff]
  by_cases hp : ∀ j : Fin n, j.val < idx.val → a.val j = b.val j
  · simp only [eq_true hp, true_and]
    rcases Bool.eq_false_or_eq_true (a.val idx) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b.val idx) with hb | hb <;>
      simp only [ha, hb, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one,
        neg_mul, mul_neg, neg_neg]
  · simp only [hp, false_and, ↓reduceIte, add_zero, sub_self, mul_zero, zero_mul]

/-- **Schatten-`2m` involution symmetry:** for every `m : ℕ` and every filtration step `k < n`,
`‖X_k + d_k‖_{S_{2m}}^{2m} = ‖X_k - d_k‖_{S_{2m}}^{2m}`. -/
theorem schattenTracePow_trie_involution {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommRing R] (m : ℕ) (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    let idx : Fin n := ⟨n - 1 - k, by omega⟩
    schattenTracePow m (trieX Γ k + trieDiff Γ idx) =
      schattenTracePow m (trieX Γ k - trieDiff Γ idx) := by
  intro idx
  rw [← trie_sign_involution Γ hk]
  exact (schattenTracePow_diag_sign_mul m _ _ _).symm

/-- Hermitian (symmetric) dilation `[[0, M], [Mᵀ, 0]]` on `α ⊕ β`. -/
private def hermDilation {α β R : Type*} [Zero R] (M : Matrix α β R) :
    Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- `hermDilation M` is symmetric. -/
private theorem hermDilation_transpose {α β R : Type*} [Zero R] (M : Matrix α β R) :
    (hermDilation M)ᵀ = hermDilation M := by
  simp [hermDilation, Matrix.fromBlocks_transpose]

/-- `hermDilation` is additive. -/
private theorem hermDilation_add {α β R : Type*} [AddZeroClass R] (A B : Matrix α β R) :
    hermDilation (A + B) = hermDilation A + hermDilation B := by
  simp [hermDilation, Matrix.fromBlocks_add]

/-- `hermDilation` respects subtraction. -/
private theorem hermDilation_sub {α β R : Type*} [SubNegZeroMonoid R] (A B : Matrix α β R) :
    hermDilation (A - B) = hermDilation A - hermDilation B := by
  ext (a | b) (a' | b') <;> simp [hermDilation]

/-- Exact 4th-power trace doubling of Hermitian dilation:
`Tr((hermDilation M)^4) = 2 * schattenTracePow 2 M`. -/
private theorem trace_hermDilation_four {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (M : Matrix α β R) :
    Matrix.trace ((hermDilation M) ^ 4) = 2 * schattenTracePow 2 M := by
  have hsq : hermDilation M * hermDilation M = Matrix.fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
    simp [hermDilation, Matrix.fromBlocks_multiply]
  have h4 : (hermDilation M) ^ 4 =
      Matrix.fromBlocks ((M * Mᵀ) ^ 2) 0 0 ((Mᵀ * M) ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq, hsq, Matrix.fromBlocks_multiply]
    simp [sq]
  rw [h4, Matrix.trace_fromBlocks, Matrix.trace_mul_pow_comm_of_ne_zero M Mᵀ two_ne_zero,
    schattenTracePow, two_mul]

/-! ### Section 5: Complete Elementary `p = 2` (`≤ 2n`) and `p = 4` (`≤ 18 n²`) Collapses -/

/-- Exact Frobenius (`p = 2`) identity: `frobeniusSq Γ = ∑ i, frobeniusSq (trieDiff Γ i)`. -/
theorem frobeniusSq_eq_sum_trieDiff {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommSemiring R] (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    frobeniusSq Γ = ∑ i : Fin n, frobeniusSq (trieDiff Γ i) := by
  have hsq := sum_trieDiff_eq (R := R) hdisj (fun a b => (Γ a b) ^ 2)
  simp only [frobeniusSq_eq_sum_sq]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa only [Matrix.sum_apply, trieDiff, apply_ite (· ^ 2), zero_pow two_ne_zero] using
    congrFun (congrFun hsq a) b

/-- **Exact `p = 2` adversary ceiling `ADV_{S_2}(A, B)² ≤ 2n`:**
For any disjoint `A, B ⊆ {0, 1}^n` and any matrix `Γ` whose leaf restrictions satisfy
`frobeniusSq (restrictLeaf Γ i c) ≤ M₀`, we have `frobeniusSq Γ ≤ 2 * n * M₀`. -/
theorem frobeniusSq_le_two_mul_n_mul_max_leaf {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) (M₀ : R)
    (hM₀ : ∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) ≤ M₀) :
    frobeniusSq Γ ≤ 2 * (n : R) * M₀ := by
  rw [frobeniusSq_eq_sum_trieDiff hdisj]
  calc
    ∑ i : Fin n, frobeniusSq (trieDiff Γ i)
        ≤ ∑ i : Fin n, frobeniusSq (disagreementMask Γ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [frobeniusSq_eq_sum_sq, trieDiff, disagreementMask]
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          by_cases hne : a.val i = b.val i
          · rw [ite_eq_right (fun h => h.2 hne), ite_eq_right (not_not.mpr hne)]
          · simp only [hne, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · rw [zero_pow two_ne_zero]
              exact sq_nonneg _
    _ ≤ ∑ _i : Fin n, (2 * M₀) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobeniusSq, schattenTracePow_disagreementMask Γ i one_pos, two_mul]
          exact add_le_add (hM₀ i false) (hM₀ i true)
    _ = 2 * (n : R) * M₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Elementary Frobenius Cauchy-Schwarz inequality over any linearly ordered commutative ring:
`(Tr(Aᵀ * B))² ≤ Tr(Aᵀ * A) * Tr(Bᵀ * B)`. -/
private theorem trace_transpose_mul_sq_le {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A B : Matrix α β R) :
    (Matrix.trace (Aᵀ * B)) ^ 2 ≤ Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B) := by
  simpa only [trace_transpose_mul_eq_sum, Fintype.sum_prod_type, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : α × β => A p.1 p.2)
      (fun p : α × β => B p.1 p.2)

/-- Exact trace expansion of `(X + Y)^4 + (X - Y)^4` for any square matrices `X, Y`. -/
private theorem trace_add_four_add_sub_four {γ R : Type*} [Fintype γ] [DecidableEq γ] [CommRing R]
    (X Y : Matrix γ γ R) :
    Matrix.trace ((X + Y) ^ 4) + Matrix.trace ((X - Y) ^ 4) =
      2 * (Matrix.trace (X ^ 4) + 4 * Matrix.trace (X ^ 2 * Y ^ 2) +
        2 * Matrix.trace (X * Y * X * Y) + Matrix.trace (Y ^ 4)) := by
  let S := X ^ 2 + Y ^ 2
  let D := X * Y + Y * X
  have hp : (X + Y) ^ 2 = S + D := by
    simp only [sq, S, D, Matrix.add_mul, Matrix.mul_add]
    rw [add_comm (X * Y) (Y * Y), add_add_add_comm, add_comm (Y * X)]
  have hm : (X - Y) ^ 2 = S - D := by
    simp only [sq, S, D, Matrix.sub_mul, Matrix.mul_sub]
    rw [sub_sub_eq_add_sub, sub_add_eq_add_sub, sub_sub, add_comm (Y * X)]
  have hS : Matrix.trace (S ^ 2) =
      Matrix.trace (X ^ 4) + 2 * Matrix.trace (X ^ 2 * Y ^ 2) + Matrix.trace (Y ^ 4) := by
    rw [sq]
    simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [show X ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add],
      show Y ^ 2 * Y ^ 2 = Y ^ 4 by rw [← pow_add], Matrix.trace_mul_comm (Y ^ 2) (X ^ 2)]
    ring
  have hD : Matrix.trace (D ^ 2) =
      2 * Matrix.trace (X * Y * X * Y) + 2 * Matrix.trace (X ^ 2 * Y ^ 2) := by
    rw [sq]
    simp only [D, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have hc1 : Matrix.trace (X * Y * (Y * X)) = Matrix.trace (X ^ 2 * Y ^ 2) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ X, sq, sq]
      simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Y * X) (X * Y), hc1, Matrix.mul_assoc Y,
      Matrix.trace_mul_comm Y, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    ring
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hp, hm, sq, sq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub]
  rw [← sq, ← sq, hS, hD]
  ring

/-- For symmetric `X, Y`, `Tr((X * Y)ᵀ * (X * Y)) = Tr(X^2 * Y^2)`. -/
private theorem trace_mul_transpose_mul_eq {γ R : Type*} [Fintype γ] [DecidableEq γ] [CommRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    Matrix.trace ((X * Y)ᵀ * (X * Y)) = Matrix.trace (X ^ 2 * Y ^ 2) := by
  rw [Matrix.transpose_mul, hX, hY, sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc X X,
    Matrix.trace_mul_comm Y, ← Matrix.mul_assoc]

/-- For symmetric `X, Y`, `Tr(X^2 * Y^2) ≥ 0`. -/
private theorem trace_sq_mul_sq_nonneg {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    0 ≤ Matrix.trace (X ^ 2 * Y ^ 2) := by
  rw [← trace_mul_transpose_mul_eq hX hY]
  exact trace_transpose_mul_self_nonneg (X * Y)

/-- For symmetric `X, Y`, `|Tr(X * Y * X * Y)| ≤ Tr(X^2 * Y^2)`. -/
private theorem abs_trace_xyxy_le {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    |Matrix.trace (X * Y * X * Y)| ≤ Matrix.trace (X ^ 2 * Y ^ 2) := by
  have hcs := trace_transpose_mul_sq_le (Y * X) (X * Y)
  have hl : (Y * X)ᵀ * (X * Y) = X * Y * X * Y := by
    rw [Matrix.transpose_mul, hX, hY]; simp only [Matrix.mul_assoc]
  rw [hl, trace_mul_transpose_mul_eq hY hX, Matrix.trace_mul_comm (Y ^ 2),
    trace_mul_transpose_mul_eq hX hY, ← sq] at hcs
  exact abs_le_of_sq_le_sq hcs (trace_sq_mul_sq_nonneg hX hY)

/-- For symmetric `X, Y`, `(Tr(X^2 * Y^2))² ≤ Tr(X^4) * Tr(Y^4)`. -/
private theorem trace_sq_mul_sq_sq_le {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (Matrix.trace (X ^ 2 * Y ^ 2)) ^ 2 ≤ Matrix.trace (X ^ 4) * Matrix.trace (Y ^ 4) := by
  have hcs := trace_transpose_mul_sq_le (X ^ 2) (Y ^ 2)
  rwa [Matrix.transpose_pow, Matrix.transpose_pow, hX, hY, ← pow_add, ← pow_add] at hcs

/-- Two-sided trace bounds for `(X + Y)^4 + (X - Y)^4` on symmetric matrices `X, Y`. -/
private theorem trace_four_add_bounds {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    2 * (Matrix.trace (X ^ 4) + Matrix.trace (Y ^ 4)) ≤
        Matrix.trace ((X + Y) ^ 4) + Matrix.trace ((X - Y) ^ 4) ∧
      Matrix.trace ((X + Y) ^ 4) + Matrix.trace ((X - Y) ^ 4) ≤
        2 * (Matrix.trace (X ^ 4) + 6 * Matrix.trace (X ^ 2 * Y ^ 2) + Matrix.trace (Y ^ 4)) := by
  rw [trace_add_four_add_sub_four X Y]
  have haux (a c e d : R) (hc : 0 ≤ c) (he : |e| ≤ c) :
      2 * (a + d) ≤ 2 * (a + 4 * c + 2 * e + d) ∧
        2 * (a + 4 * c + 2 * e + d) ≤ 2 * (a + 6 * c + d) := by
    obtain ⟨h1, h2⟩ := abs_le.mp he
    exact ⟨by linarith, by linarith⟩
  exact haux _ _ _ _ (trace_sq_mul_sq_nonneg hX hY) (abs_trace_xyxy_le hX hY)

/-- Homogeneity of `schattenTracePow m` under scalar multiplication. -/
private theorem schattenTracePow_smul {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] (m : ℕ) (c : R) (M : Matrix α β R) :
    schattenTracePow m (c • M) = c ^ (2 * m) * schattenTracePow m M := by
  simp only [schattenTracePow, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_pow, Matrix.trace_smul, smul_eq_mul, ← sq, ← pow_mul]

/-- Division-free convexity of `M ↦ schattenTracePow 2 M` over any linearly ordered commutative
ring: `‖A + B‖_{S_4}^4 ≤ 8 * (‖A‖_{S_4}^4 + ‖B‖_{S_4}^4)`. -/
private theorem schatten4_add_le {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix α β R) :
    schattenTracePow 2 (A + B) ≤ 8 * (schattenTracePow 2 A + schattenTracePow 2 B) := by
  classical
  let X := hermDilation (A + B)
  let Y := hermDilation (A - B)
  have hXYp : X + Y = (2 : R) • hermDilation A := by
    simp only [X, Y, hermDilation_add, hermDilation_sub, two_smul, add_add_sub_cancel]
  have hXYm : X - Y = (2 : R) • hermDilation B := by
    simp only [X, Y, hermDilation_add, hermDilation_sub, two_smul, add_sub_sub_cancel]
  have hle := (trace_four_add_bounds (hermDilation_transpose (A + B))
    (hermDilation_transpose (A - B))).1
  rw [hXYp, hXYm, smul_pow, smul_pow, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_hermDilation_four, trace_hermDilation_four, trace_hermDilation_four,
    trace_hermDilation_four, show (2 : R) ^ 4 = 16 by norm_num] at hle
  linarith [schattenTracePow_nonneg 2 (A - B)]

/-- Diagonal-block pinching onto pairs `(a, b)` sharing the same `r`-bit tag. -/
private def blockPinch {α β R : Type*} [Zero R] (r : ℕ)
    (tagA : α → Fin r → Bool) (tagB : β → Fin r → Bool) (M : Matrix α β R) : Matrix α β R :=
  fun a b => if tagA a = tagB b then M a b else 0

/-- **Exact `S_4` diagonal-block pinching inequality over any linearly ordered commutative ring:**
Proved by peeling one tag bit at a time via division-free `S_4` convexity and diagonal-sign
invariance. -/
private theorem schatten4_blockPinch_le {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ (r : ℕ) (tagA : α → Fin r → Bool) (tagB : β → Fin r → Bool) (M : Matrix α β R),
      schattenTracePow 2 (blockPinch r tagA tagB M) ≤ schattenTracePow 2 M
  | 0, tagA, tagB, M => by
    suffices blockPinch 0 tagA tagB M = M by rw [this]
    ext a b
    simp [blockPinch, Subsingleton.elim (tagA a) (tagB b)]
  | r + 1, tagA, tagB, M => by
    classical
    let tagA' : α → Fin r → Bool := fun a j => tagA a j.castSucc
    let tagB' : β → Fin r → Bool := fun b j => tagB b j.castSucc
    let M' := blockPinch r tagA' tagB' M
    let PA : α → Bool := fun a => tagA a (Fin.last r)
    let PB : β → Bool := fun b => tagB b (Fin.last r)
    have hstep :
        (2 : R) • blockPinch (r + 1) tagA tagB M = M' + signDiag PA * M' * signDiag PB := by
      ext a b
      have hiff : tagA a = tagB b ↔ tagA' a = tagB' b ∧ PA a = PB b :=
        ⟨fun h => ⟨funext fun j => congrFun h j.castSucc, congrFun h (Fin.last r)⟩,
          fun ⟨hp, hb⟩ => funext <| Fin.lastCases hb (congrFun hp)⟩
      simp only [blockPinch, M', signDiag, Matrix.smul_apply, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, hiff]
      by_cases hp : tagA' a = tagB' b
      · cases ha : PA a <;> cases hb : PB b <;>
          simp only [hp, true_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            mul_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg, add_neg_cancel, two_mul]
      · simp only [hp, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]
    have hconv := schatten4_add_le M' (signDiag PA * M' * signDiag PB)
    rw [← hstep, schattenTracePow_smul, schattenTracePow_diag_sign_mul,
      show (2 : R) ^ (2 * 2) = 16 by norm_num] at hconv
    linarith [schatten4_blockPinch_le r tagA' tagB' M]

/-- Each binary-trie difference layer `trieDiff Γ i` is a diagonal-block pinching of
`disagreementMask Γ i`, so `‖trieDiff Γ i‖_{S_4}^4 ≤ ‖disagreementMask Γ i‖_{S_4}^4`. -/
private theorem schatten4_trieDiff_le {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (Γ : Matrix A B R) (i : Fin n) :
    schattenTracePow 2 (trieDiff Γ i) ≤ schattenTracePow 2 (disagreementMask Γ i) := by
  let tagA : A → Fin i.val → Bool := fun a j => a.val ⟨j.val, lt_trans j.isLt i.isLt⟩
  let tagB : B → Fin i.val → Bool := fun b j => b.val ⟨j.val, lt_trans j.isLt i.isLt⟩
  have heq : trieDiff Γ i = blockPinch i.val tagA tagB (disagreementMask Γ i) := by
    ext a b
    have hiff : (∀ j : Fin n, j.val < i.val → a.val j = b.val j) ↔ tagA a = tagB b :=
      ⟨fun h => funext fun j => h ⟨j.val, lt_trans j.isLt i.isLt⟩ j.isLt,
        fun h j hj => congrFun h ⟨j.val, hj⟩⟩
    simp only [trieDiff, blockPinch, disagreementMask, hiff]
    by_cases hp : tagA a = tagB b <;> by_cases hne : a.val i ≠ b.val i <;> simp [hp, hne]
  rw [heq]
  exact schatten4_blockPinch_le i.val tagA tagB (disagreementMask Γ i)

/-- **Elementary `p = 4` 2-uniform smoothness step under involution symmetry:**
If `‖X + d‖_{S_4}^4 = ‖X - d‖_{S_4}^4`, then
`√(‖X + d‖_{S_4}^4) ≤ √(‖X‖_{S_4}^4) + 3 * √(‖d‖_{S_4}^4)`. -/
private theorem sqrt_schatten4_add_le_of_involution {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {X d : Matrix α β ℝ}
    (hinv : schattenTracePow 2 (X + d) = schattenTracePow 2 (X - d)) :
    Real.sqrt (schattenTracePow 2 (X + d)) ≤
      Real.sqrt (schattenTracePow 2 X) + 3 * Real.sqrt (schattenTracePow 2 d) := by
  classical
  let Xh := hermDilation X
  let dh := hermDilation d
  have hXh : Xhᵀ = Xh := hermDilation_transpose X
  have hdh : dhᵀ = dh := hermDilation_transpose d
  have hle := (trace_four_add_bounds hXh hdh).2
  rw [← hermDilation_add, ← hermDilation_sub, trace_hermDilation_four, trace_hermDilation_four,
    trace_hermDilation_four, trace_hermDilation_four, hinv] at hle
  have hXnn : 0 ≤ schattenTracePow 2 X := schattenTracePow_nonneg 2 X
  have hdnn : 0 ≤ schattenTracePow 2 d := schattenTracePow_nonneg 2 d
  set a := schattenTracePow 2 X
  set b := schattenTracePow 2 d
  set t := Matrix.trace (Xh ^ 2 * dh ^ 2)
  have hcs : t ≤ 2 * Real.sqrt a * Real.sqrt b := by
    refine le_of_sq_le_sq ?_
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b))
    calc t ^ 2
        ≤ Matrix.trace (Xh ^ 4) * Matrix.trace (dh ^ 4) := trace_sq_mul_sq_sq_le hXh hdh
      _ = (2 * Real.sqrt a * Real.sqrt b) ^ 2 := by
            rw [trace_hermDilation_four, trace_hermDilation_four, mul_pow, mul_pow,
              Real.sq_sqrt hXnn, Real.sq_sqrt hdnn]
            ring
  have hsq_exp :
      (Real.sqrt a + 3 * Real.sqrt b) ^ 2 = a + 6 * Real.sqrt a * Real.sqrt b + 9 * b := by
    rw [add_sq, mul_pow, Real.sq_sqrt hXnn, Real.sq_sqrt hdnn]
    ring
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (Real.sqrt_nonneg a) (mul_nonneg (by norm_num) (Real.sqrt_nonneg b)), by linarith⟩

/-- **Complete self-contained `p = 4` adversary ceiling:**
For any disjoint `A, B ⊆ {0, 1}^n` and any `Γ : Matrix A B ℝ` with
`schattenTracePow 2 (restrictLeaf Γ i c) ≤ M₀`, we have
`schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀` (equivalently `ADV_{S_4}(A, B)² ≤ 3 √2 n`). -/
theorem schatten4_le_eighteen_mul_sq_mul_max_leaf {n : ℕ} {A B : Finset (BitString n)}
    (hdisj : Disjoint A B) (Γ : Matrix A B ℝ) (M₀ : ℝ)
    (hM₀ : ∀ (i : Fin n) (c : Bool), schattenTracePow 2 (restrictLeaf Γ i c) ≤ M₀) :
    schattenTracePow 2 Γ ≤ 18 * (n : ℝ) ^ 2 * M₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← trieX_full Γ, trieX_zero hdisj, schattenTracePow_zero_mat (by decide : 0 < 2)]
    simp
  have hM₀nn : 0 ≤ M₀ :=
    (schattenTracePow_nonneg 2 (restrictLeaf Γ ⟨0, hn⟩ false)).trans (hM₀ ⟨0, hn⟩ false)
  have hlayer (i : Fin n) :
      Real.sqrt (schattenTracePow 2 (trieDiff Γ i)) ≤ Real.sqrt (2 * M₀) := by
    refine Real.sqrt_le_sqrt ?_
    have hle := schatten4_trieDiff_le Γ i
    rw [schattenTracePow_disagreementMask Γ i (by decide : 0 < 2)] at hle
    linarith [hM₀ i false, hM₀ i true]
  have htel : ∀ k ≤ n,
      Real.sqrt (schattenTracePow 2 (trieX Γ k)) ≤ 3 * (k : ℝ) * Real.sqrt (2 * M₀) := by
    intro k hk
    induction k with
    | zero => simp [trieX_zero hdisj, schattenTracePow_zero_mat (by decide : 0 < 2)]
    | succ k ih =>
      have hklt : k < n := by omega
      rw [trieX_succ Γ hklt]
      push_cast
      linarith [sqrt_schatten4_add_le_of_involution (schattenTracePow_trie_involution 2 Γ hklt),
        ih (by omega), hlayer ⟨n - 1 - k, by omega⟩]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (by simpa only [trieX_full] using htel n le_rfl) 2
  rw [Real.sq_sqrt (schattenTracePow_nonneg 2 Γ), mul_pow, mul_pow,
    Real.sq_sqrt (by linarith)] at hsq
  linarith


/-! ### Section 6: Partial Matching Matrices & Exact `2n` `PARITY_n` Tightness -/

/-- Any `{0, 1}`-valued diagonal matrix is idempotent for positive powers. -/
private theorem diagonal_ite_one_zero_pow {β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (p : β → Prop) [DecidablePred p] {m : ℕ} (hm : 0 < m) :
    (Matrix.diagonal fun b : β => if p b then (1 : R) else 0) ^ m =
      Matrix.diagonal fun b : β => if p b then (1 : R) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    ext b
    split_ifs <;> simp

/-- Indicator matrix of a partial matching indexed by `ι` with row map `eA` and column map `eB`. -/
private def matchingMatrix {ι α β R : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    [Zero R] [One R] (eA : ι → α) (eB : ι → β) : Matrix α β R :=
  fun a b => if ∃ r : ι, eA r = a ∧ eB r = b then 1 else 0

/-- If a unique matching edge `r₀` lies in leaf rectangle `X_{j, d}`, then `restrictLeaf`
collapses `matchingMatrix eA eB` to the `1`-edge matching on `(eA r₀, eB r₀)`. -/
private theorem matchingMatrix_restrictLeaf_eq_unit {n : ℕ} {A B : Finset (BitString n)}
    {ι R : Type*} [Fintype ι] [Zero R] [One R]
    {eA : ι → A} {eB : ι → B} {j : Fin n} {d : Bool} {r₀ : ι}
    (hr₀ : (eA r₀).val j = d ∧ (eB r₀).val j = !d)
    (huniq : ∀ r : ι, (eA r).val j = d ∧ (eB r).val j = !d → r = r₀) :
    restrictLeaf (matchingMatrix (R := R) eA eB) j d =
      matchingMatrix (fun _ : Unit => eA r₀) (fun _ : Unit => eB r₀) := by
  ext a b
  simp only [restrictLeaf, matchingMatrix]
  by_cases hmem : a.val j = d ∧ b.val j = !d
  · rw [ite_eq_left hmem]
    refine if_congr ⟨?_, fun ⟨_, ha, hb⟩ => ⟨r₀, ha, hb⟩⟩ rfl rfl
    rintro ⟨r, rfl, rfl⟩
    exact ⟨(), huniq r hmem ▸ rfl, huniq r hmem ▸ rfl⟩
  · exact (ite_eq_right hmem).trans
      (ite_eq_right fun ⟨_, ha, hb⟩ => hmem (ha ▸ hb ▸ hr₀)).symm

/-- For any injective `eA` and `eB`, `Mᵀ * M` is the diagonal projector onto the range of `eB`. -/
private theorem matchingMatrix_transpose_mul_self {ι α β R : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq β] [CommSemiring R]
    {eA : ι → α} {eB : ι → β} (heA : Function.Injective eA) (heB : Function.Injective eB) :
    (matchingMatrix (R := R) eA eB)ᵀ * matchingMatrix eA eB =
      Matrix.diagonal fun b => if ∃ r : ι, eB r = b then (1 : R) else 0 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matchingMatrix, Matrix.diagonal_apply]
  by_cases h1 : ∃ r : ι, eB r = b₁
  · rcases h1 with ⟨r₁, rfl⟩
    rw [Finset.sum_eq_single (eA r₁)]
    · rcases eq_or_ne (eB r₁) b₂ with rfl | h12
      · rw [ite_eq_left ⟨r₁, rfl, rfl⟩, ite_eq_left rfl, ite_eq_left ⟨r₁, rfl⟩, mul_one]
      · have hnot : ¬ ∃ r, eA r = eA r₁ ∧ eB r = b₂ := fun ⟨r, ha, hb⟩ => h12 (heA ha ▸ hb)
        rw [ite_eq_right hnot, ite_eq_right h12, mul_zero]
    · intro a _ hane
      have hnot : ¬ ∃ r, eA r = a ∧ eB r = eB r₁ := fun ⟨r, ha, hb⟩ => hane (heB hb ▸ ha).symm
      rw [ite_eq_right hnot, zero_mul]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_zero fun a _ => by
      rw [ite_eq_right fun ⟨r, _, hb⟩ => h1 ⟨r, hb⟩, zero_mul]]
    rcases eq_or_ne b₁ b₂ with rfl | h12
    · rw [ite_eq_left rfl, ite_eq_right h1]
    · rw [ite_eq_right h12]

/-- Exact Schatten-`2m` trace power of any injective partial matching is `Fintype.card ι` for all
`m ≥ 1`. -/
private theorem matchingMatrix_schattenTracePow {ι α β R : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommSemiring R] {eA : ι → α} {eB : ι → β}
    (heA : Function.Injective eA) (heB : Function.Injective eB) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (matchingMatrix (R := R) eA eB) = (Fintype.card ι : R) := by
  rw [schattenTracePow, matchingMatrix_transpose_mul_self heA heB,
    diagonal_ite_one_zero_pow _ hm, Matrix.trace_diagonal, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter (fun b : β => ∃ r : ι, eB r = b) = Finset.univ.image eB := by
    ext b; simp
  rw [hfilt, Finset.card_image_of_injective _ heB, Finset.card_univ]

/-- Exact rank of any injective partial matching over any field `F` is `Fintype.card ι`. -/
private theorem matchingMatrix_rank {ι α β F : Type*}
    [Fintype ι] [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    [Field F] {eA : ι → α} {eB : ι → β}
    (heA : Function.Injective eA) (heB : Function.Injective eB) :
    (matchingMatrix (R := F) eA eB).rank = Fintype.card ι := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  refine le_antisymm ?_ ?_
  · let P : Matrix α ι F := fun a r => if eA r = a then 1 else 0
    let Q : Matrix ι β F := fun r b => if eB r = b then 1 else 0
    have hfac : matchingMatrix (R := F) eA eB = P * Q := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [matchingMatrix, P, Q]
      by_cases h : ∃ r, eA r = a ∧ eB r = b
      · rcases h with ⟨r₀, rfl, rfl⟩
        rw [ite_eq_left ⟨r₀, rfl, rfl⟩, Finset.sum_eq_single r₀]
        · simp only [↓reduceIte, mul_one]
        · intro r _ hrne
          rw [ite_eq_right fun h' => hrne (heA h'), zero_mul]
        · exact fun hnot => absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun r _ => by
          by_cases hA : eA r = a
          · rw [ite_eq_left hA, ite_eq_right fun hB => h ⟨r, hA, hB⟩, mul_zero]
          · rw [ite_eq_right hA, zero_mul]).symm
    rw [hfac]
    exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  · have hmul := Matrix.rank_mul_le_right (matchingMatrix (R := F) eA eB)ᵀ
      (matchingMatrix (R := F) eA eB)
    rw [matchingMatrix_transpose_mul_self heA heB, Matrix.rank_diagonal,
      Fintype.card_subtype] at hmul
    have hfilt : (Finset.univ.filter fun b : β =>
        (if ∃ r : ι, eB r = b then (1 : F) else 0) ≠ 0) = Finset.univ.image eB := by
      ext b
      simp
    rwa [hfilt, Finset.card_image_of_injective _ heB, Finset.card_univ] at hmul

/-- Cyclic index shift `(i + k) mod n` on `Fin n` (for `n ≥ 1`). -/
private def cyclicShift {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩

private theorem cyclicShift_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclicShift hn i 0 = i :=
  Fin.ext (by simp [cyclicShift, Nat.mod_eq_of_lt i.isLt])

private theorem cyclicShift_add {n : ℕ} (hn : 0 < n) (i : Fin n) (a b : ℕ) :
    cyclicShift hn (cyclicShift hn i a) b = cyclicShift hn i (a + b) :=
  Fin.ext (by simp [cyclicShift, Nat.mod_add_mod, Nat.add_assoc])

private theorem cyclicShift_self {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclicShift hn i n = i :=
  Fin.ext (by simp [cyclicShift, Nat.mod_eq_of_lt i.isLt])

private theorem cyclicShift_eq_iff {n : ℕ} (hn : 0 < n) (i : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    cyclicShift hn i a = cyclicShift hn i b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hv : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val h
  have hi := i.isLt
  have hmod (x : ℕ) (hx : x < n) :
      (i.val + x) % n = i.val + x ∨ (i.val + x) % n + n = i.val + x := by
    by_cases hlt : i.val + x < n
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · exact Or.inr (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  rcases hmod a ha with ha' | ha' <;> rcases hmod b hb with hb' | hb' <;> omega

private theorem cyclicShift_ne {n : ℕ} (hn : 0 < n) (i : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    cyclicShift hn i a ≠ cyclicShift hn i b :=
  (cyclicShift_eq_iff hn i ha hb).not.mpr hab

private theorem cyclicShift_ne_self {n : ℕ} (hn : 0 < n) (i : Fin n) {a : ℕ}
    (ha0 : 0 < a) (ha : a < n) :
    cyclicShift hn i a ≠ i := by
  simpa only [cyclicShift_zero] using cyclicShift_ne hn i ha hn (by omega)

private theorem parity_of_support {n : ℕ} {x : BitString n} {s : Finset (Fin n)}
    (hs : ∀ j, x j = true ↔ j ∈ s) :
    Cslib.parity n x = decide (s.card % 2 = 1) := by
  have h : Finset.univ.filter (fun j => x j = true) = s := by
    ext j
    simp [hs]
  rw [Cslib.parity, Cslib.parityOn, h]

private def cyclicRowVec {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) : BitString n :=
  match p.2 with
  | false => fun j => decide (j = p.1)
  | true => fun j =>
      decide (j = p.1 ∨ j = cyclicShift hn p.1 1 ∨ j = cyclicShift hn p.1 2)

private def cyclicColVec {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) : BitString n :=
  match p.2 with
  | false => fun j => decide (j = p.1 ∨ j = cyclicShift hn p.1 1)
  | true => fun j => decide (j = p.1 ∨ j = cyclicShift hn p.1 2)

private theorem cyclicRowVec_mem_parityOnes {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) :
    cyclicRowVec (by omega) p ∈ parityOnes n := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  rw [parityOnes, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  cases c
  · rw [parity_of_support (s := {i}) (by simp [cyclicRowVec]), Finset.card_singleton]
    decide
  · have h01 : i ≠ cyclicShift hn0 i 1 := (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm
    have h02 : i ≠ cyclicShift hn0 i 2 := (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm
    have h12 : cyclicShift hn0 i 1 ≠ cyclicShift hn0 i 2 :=
      cyclicShift_ne hn0 i (by omega) (by omega) (by omega)
    rw [parity_of_support (s := {i, cyclicShift hn0 i 1, cyclicShift hn0 i 2})
        (by simp [cyclicRowVec]),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    decide

private theorem cyclicColVec_mem_parityZeros {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) :
    cyclicColVec (by omega) p ∈ parityZeros n := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  rw [parityZeros, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  cases c
  · rw [parity_of_support (s := {i, cyclicShift hn0 i 1}) (by simp [cyclicColVec]),
      Finset.card_pair (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm]
    decide
  · rw [parity_of_support (s := {i, cyclicShift hn0 i 2}) (by simp [cyclicColVec]),
      Finset.card_pair (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm]
    decide

private theorem cyclicRowVec_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (cyclicRowVec (n := n) (by omega)) := by
  have hn0 : 0 < n := by omega
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  have hmem (j : Fin n) := congrFun h j
  cases c₁ <;> cases c₂
  · have h0 := hmem i₁
    simp only [cyclicRowVec, decide_true, Bool.true_eq, decide_eq_true_eq] at h0
    exact Prod.ext h0 rfl
  · exfalso
    have h0 := hmem i₂
    have h1 := hmem (cyclicShift hn0 i₂ 1)
    simp only [cyclicRowVec, true_or, or_true, decide_true, decide_eq_true_eq] at h0 h1
    exact cyclicShift_ne_self hn0 i₂ (by omega) (by omega) (h1.trans h0.symm)
  · exfalso
    have h0 := hmem i₁
    have h1 := hmem (cyclicShift hn0 i₁ 1)
    simp only [cyclicRowVec, true_or, or_true, decide_true, Bool.true_eq,
      decide_eq_true_eq] at h0 h1
    exact cyclicShift_ne_self hn0 i₁ (by omega) (by omega) (h1.trans h0.symm)
  · have h0 := hmem i₁
    have h2 := hmem (cyclicShift hn0 i₁ 2)
    simp only [cyclicRowVec, true_or, or_true, decide_true, Bool.true_eq,
      decide_eq_true_eq] at h0 h2
    have hbad (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hi : i₁ = cyclicShift hn0 i₂ d) : False := by
      rw [hi, cyclicShift_add] at h2
      rcases h2 with h2 | h2 | h2 <;> first
        | exact absurd h2 (cyclicShift_ne_self hn0 i₂ (by omega) (by omega))
        | exact absurd h2 (cyclicShift_ne hn0 i₂ (by omega) (by omega) (by omega))
    rcases h0 with rfl | h1 | h1
    · rfl
    · exact absurd h1 (hbad 1 (by omega) (by omega))
    · exact absurd h1 (hbad 2 (by omega) (by omega))

private theorem cyclicColVec_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (cyclicColVec (n := n) (by omega)) := by
  have hn0 : 0 < n := by omega
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  let k : Bool → ℕ := fun c => if c then 2 else 1
  have hk (c : Bool) : 1 ≤ k c ∧ k c ≤ 2 := by cases c <;> decide
  have hcol (i : Fin n) (c : Bool) (j : Fin n) :
      cyclicColVec hn0 (i, c) j = decide (j = i ∨ j = cyclicShift hn0 i (k c)) := by
    cases c <;> rfl
  have hk1 := hk c₁
  have hk2 := hk c₂
  have h0 := congrFun h i₁
  have h1 := congrFun h (cyclicShift hn0 i₁ (k c₁))
  simp only [hcol, true_or, or_true, decide_true, Bool.true_eq, decide_eq_true_eq] at h0 h1
  rcases h0 with rfl | rfl
  · rcases h1 with h1 | h1
    · exact absurd h1 (cyclicShift_ne_self hn0 i₁ (by omega) (by omega))
    · rw [cyclicShift_eq_iff hn0 i₁ (by omega) (by omega)] at h1
      cases c₁ <;> cases c₂ <;> first | rfl | exact absurd h1 (by decide)
  · simp only [cyclicShift_add] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (cyclicShift_ne_self hn0 i₂ (by omega) (by omega))
    · exact absurd h1 (cyclicShift_ne hn0 i₂ (by omega) (by omega) (by omega))

/-- Each cyclic matching pair `(i, c)` belongs to `X_{j, d}` iff `j = cyclicShift i 1` and
`d = c`. -/
private theorem cyclicPair_mem_leaf_iff {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) (j : Fin n)
    (d : Bool) :
    (cyclicRowVec (by omega) p j = d ∧ cyclicColVec (by omega) p j = !d) ↔
      j = cyclicShift (by omega) p.1 1 ∧ d = p.2 := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  have h01 : i ≠ cyclicShift hn0 i 1 := (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm
  have h12 : cyclicShift hn0 i 1 ≠ cyclicShift hn0 i 2 :=
    cyclicShift_ne hn0 i (by omega) (by omega) (by omega)
  cases c <;> cases d <;>
    simp only [cyclicRowVec, cyclicColVec, Bool.not_false, Bool.not_true,
      decide_eq_false_iff_not, decide_eq_true_eq] <;>
    grind

/-- Row embedding `Fin n × Bool → parityOnes n` for `n ≥ 5`. -/
private def cyclicRowEmbed {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) : parityOnes n :=
  ⟨cyclicRowVec (by omega) p, cyclicRowVec_mem_parityOnes hn p⟩

/-- Column embedding `Fin n × Bool → parityZeros n` for `n ≥ 5`. -/
private def cyclicColEmbed {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) : parityZeros n :=
  ⟨cyclicColVec (by omega) p, cyclicColVec_mem_parityZeros hn p⟩

/-- Explicit `2n × 2n` cyclic Hamming-distance-1 matching matrix on `PARITY_n` (`n ≥ 5`). -/
def parityCyclicMat {n : ℕ} (hn : 5 ≤ n) (R : Type*) [Zero R] [One R] :
    Matrix (parityOnes n) (parityZeros n) R :=
  matchingMatrix (cyclicRowEmbed hn) (cyclicColEmbed hn)

/-- **Cyclic matching numerator:** For all `n ≥ 5` and all `m ≥ 1`,
`schattenTracePow m (parityCyclicMat hn R) = 2 * n`. -/
theorem parityCyclicMat_schattenTracePow {n : ℕ} (hn : 5 ≤ n) {R : Type*} [CommSemiring R]
    {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (parityCyclicMat hn R) = (2 * n : R) := by
  rw [parityCyclicMat, matchingMatrix_schattenTracePow
    (fun _ _ h => cyclicRowVec_injective hn (congrArg Subtype.val h))
    (fun _ _ h => cyclicColVec_injective hn (congrArg Subtype.val h)) hm]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Each leaf restriction `X_{j, d}` of `parityCyclicMat` is a `1`-edge matching. -/
private theorem parityCyclicMat_restrictLeaf_eq {n : ℕ} (hn : 5 ≤ n) (R : Type*) [Zero R] [One R]
    (j : Fin n) (d : Bool) :
    let i₀ : Fin n := cyclicShift (by omega) j (n - 1)
    restrictLeaf (parityCyclicMat hn R) j d =
      matchingMatrix (fun _ : Unit => cyclicRowEmbed hn (i₀, d))
        (fun _ : Unit => cyclicColEmbed hn (i₀, d)) := by
  intro i₀
  have hn0 : 0 < n := by omega
  have hshift : cyclicShift hn0 i₀ 1 = j := by
    simp only [i₀, cyclicShift_add, show n - 1 + 1 = n by omega, cyclicShift_self]
  refine matchingMatrix_restrictLeaf_eq_unit
    (hr₀ := (cyclicPair_mem_leaf_iff hn (i₀, d) j d).mpr ⟨hshift.symm, rfl⟩) fun p hmem => ?_
  rcases (cyclicPair_mem_leaf_iff hn p j d).mp hmem with ⟨hj, hd⟩
  refine Prod.ext ?_ hd.symm
  calc p.1 = cyclicShift hn0 (cyclicShift hn0 p.1 1) (n - 1) := by
          rw [cyclicShift_add, show 1 + (n - 1) = n by omega, cyclicShift_self]
    _ = i₀ := by rw [← hj]

/-- **Cyclic matching leaf denominator:** For every `n ≥ 5`, every `(j, d)`, and every
`m ≥ 1`, `schattenTracePow m (restrictLeaf (parityCyclicMat hn R) j d) = 1`. -/
theorem parityCyclicMat_restrictLeaf_schattenTracePow {n : ℕ} (hn : 5 ≤ n) {R : Type*}
    [CommSemiring R] (j : Fin n) (d : Bool) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (restrictLeaf (parityCyclicMat hn R) j d) = 1 := by
  rw [parityCyclicMat_restrictLeaf_eq]
  simpa using matchingMatrix_schattenTracePow
    (eA := fun _ : Unit => cyclicRowEmbed hn (cyclicShift (by omega) j (n - 1), d))
    (eB := fun _ : Unit => cyclicColEmbed hn (cyclicShift (by omega) j (n - 1), d))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hm

/-- **Cyclic matching field rank:** Over any field `F`, `parityCyclicMat` has rank `2n`
and every leaf restriction has rank `1`. -/
theorem parityCyclicMat_rank {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] :
    (parityCyclicMat hn F).rank = 2 * n ∧
      ∀ (j : Fin n) (d : Bool), (restrictLeaf (parityCyclicMat hn F) j d).rank = 1 := by
  refine ⟨?_, fun j d => ?_⟩
  · rw [parityCyclicMat, matchingMatrix_rank
      (fun _ _ h => cyclicRowVec_injective hn (congrArg Subtype.val h))
      (fun _ _ h => cyclicColVec_injective hn (congrArg Subtype.val h))]
    simp [mul_comm]
  · rw [parityCyclicMat_restrictLeaf_eq]
    simpa using matchingMatrix_rank (F := F)
      (eA := fun _ : Unit => cyclicRowEmbed hn (cyclicShift (by omega) j (n - 1), d))
      (eB := fun _ : Unit => cyclicColEmbed hn (cyclicShift (by omega) j (n - 1), d))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)


/-! ### Section 7: Hadamard `n = 2` Witness and Sharp Exact `p = 2` Tightness for `n ≥ 2` -/

private def bitmaskVec (n k : ℕ) : BitString n :=
  fun i => k.testBit i.val

private theorem parityOnes_two_eq :
    (Finset.univ : Finset (parityOnes 2)) =
      {⟨bitmaskVec 2 1, by decide⟩, ⟨bitmaskVec 2 2, by decide⟩} := by
  decide

private theorem parityZeros_two_cases (b : parityZeros 2) :
    b = ⟨bitmaskVec 2 0, by decide⟩ ∨ b = ⟨bitmaskVec 2 3, by decide⟩ := by
  revert b
  decide

/-- Hadamard `2 × 2` witness `H₂ = [[1, 1], [1, -1]]` on `Cslib.parity 2`. -/
@[expose] def parityTwoHadamard (R : Type*) [Ring R] : Matrix (parityOnes 2) (parityZeros 2) R :=
  fun a b =>
    if a.val = (fun i : Fin 2 => (2 : ℕ).testBit i.val) ∧
        b.val = (fun i : Fin 2 => (3 : ℕ).testBit i.val) then -1 else 1

private theorem parityTwoHadamard_apply (R : Type*) [Ring R]
    (a : parityOnes 2) (b : parityZeros 2) :
    parityTwoHadamard R a b =
      if a.val = bitmaskVec 2 2 ∧ b.val = bitmaskVec 2 3 then -1 else 1 := rfl

/-- Gram identity for the `2 × 2` Hadamard witness on `Cslib.parity 2`:
`H₂ᵀ * H₂ = 2 • 1` (over `ℝ`, both singular values are `√2`). -/
theorem parityTwoHadamard_transpose_mul_self {R : Type*} [CommRing R] :
    (parityTwoHadamard R)ᵀ * parityTwoHadamard R = (2 : R) • 1 := by
  have ha12 : bitmaskVec 2 1 ≠ bitmaskVec 2 2 := by decide
  have hb03 : bitmaskVec 2 0 ≠ bitmaskVec 2 3 := by decide
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [parityOnes_two_eq, Finset.sum_pair (by decide)]
  rcases parityZeros_two_cases b₁ with rfl | rfl <;>
    rcases parityZeros_two_cases b₂ with rfl | rfl <;>
    simp only [parityTwoHadamard_apply, ha12, hb03, Ne.symm hb03, Subtype.mk.injEq, and_self,
      and_false, false_and, ↓reduceIte, mul_one, mul_neg, neg_neg, add_neg_cancel,
      one_add_one_eq_two, mul_zero]

/-- Exact `PARITY_2` Hadamard trace powers: `H₂ᵀ * H₂ = 2 • 1`, so
`schattenTracePow m H₂ = 2 ^ (m + 1)` while every leaf rectangle has trace power `1`. -/
theorem parityTwoHadamard_schattenTracePow {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (parityTwoHadamard R) = (2 : R) ^ (m + 1) ∧
      ∀ (j : Fin 2) (c : Bool),
        schattenTracePow m (restrictLeaf (parityTwoHadamard R) j c) = 1 := by
  refine ⟨?_, fun j c => ?_⟩
  · rw [schattenTracePow, parityTwoHadamard_transpose_mul_self, smul_pow, one_pow,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      show Fintype.card (parityZeros 2) = 2 by decide, Nat.cast_ofNat, ← pow_succ]
  · obtain ⟨a₀, b₀, ha₀, hb₀⟩ : ∃ (a₀ : parityOnes 2) (b₀ : parityZeros 2),
        (∀ a : parityOnes 2, a.val j = c ↔ a = a₀) ∧
        (∀ b : parityZeros 2, b.val j = !c ↔ b = b₀) := by
      revert j c
      decide
    have hsq (a : parityOnes 2) (b : parityZeros 2) :
        parityTwoHadamard R a b * parityTwoHadamard R a b = 1 := by
      simp only [parityTwoHadamard]
      split_ifs <;> simp only [neg_mul_neg, mul_one]
    have hlg : (restrictLeaf (parityTwoHadamard R) j c)ᵀ *
        restrictLeaf (parityTwoHadamard R) j c =
        Matrix.diagonal fun b => if b = b₀ then (1 : R) else 0 := by
      ext b₁ b₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictLeaf, ha₀, hb₀,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single a₀]
      · rcases eq_or_ne b₁ b₀ with rfl | h1
        · rcases eq_or_ne b₂ b₁ with rfl | h2
          · simp only [and_self, ↓reduceIte, hsq]
          · simp only [h2, h2.symm, and_false, ↓reduceIte, mul_zero]
        · simp only [h1, and_false, ↓reduceIte, zero_mul, ite_self]
      · intro a _ hne
        simp only [hne, false_and, ↓reduceIte, zero_mul]
      · exact fun hnot => absurd (Finset.mem_univ _) hnot
    rw [schattenTracePow, hlg, diagonal_ite_one_zero_pow _ hm, Matrix.trace_diagonal,
      Finset.sum_ite_eq' Finset.univ b₀, ite_eq_left (Finset.mem_univ b₀)]

/-- Hamming-distance-1 edge row for `n ≥ 2`: `e_i` when `c = true`, `e_{(i+1) mod n}` when
`c = false`. -/
private def frobTightRow {n : ℕ} (hn : 2 ≤ n) (p : Fin n × Bool) : parityOnes n :=
  let idx : Fin n := if p.2 then p.1 else cyclicShift (by omega) p.1 1
  ⟨fun j => decide (j = idx), by
    rw [parityOnes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [parity_of_support (s := {idx}) (by simp), Finset.card_singleton]
    decide⟩

/-- Hamming-distance-1 edge column for `n ≥ 2`: `0` when `c = true`, `e_i ⊕ e_{(i+1) mod n}` when
`c = false`. -/
private def frobTightCol {n : ℕ} (hn : 2 ≤ n) (p : Fin n × Bool) : parityZeros n :=
  match p.2 with
  | true => ⟨fun _ => false, by
      rw [parityZeros, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [Cslib.parity, Cslib.parityOn]⟩⟩
  | false =>
      ⟨fun j => decide (j = p.1 ∨ j = cyclicShift (by omega) p.1 1), by
        rw [parityZeros, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [parity_of_support (s := {p.1, cyclicShift (by omega) p.1 1}) (by simp),
          Finset.card_pair (cyclicShift_ne_self (by omega) p.1 (by omega) (by omega)).symm]
        decide⟩

/-- Each `n ≥ 2` Hamming-1 pair `p = (i, c)` belongs to leaf rectangle `X_{j, d}` iff
`p = (j, d)`. -/
private theorem frobTight_mem_leaf_iff {n : ℕ} (hn : 2 ≤ n) (p : Fin n × Bool) (j : Fin n)
    (d : Bool) :
    ((frobTightRow hn p).val j = d ∧ (frobTightCol hn p).val j = !d) ↔ p = (j, d) := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  have hne : i ≠ cyclicShift hn0 i 1 := (cyclicShift_ne_self hn0 i (by omega) (by omega)).symm
  cases c <;> cases d <;>
    simp only [frobTightRow, frobTightCol, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq, Prod.mk.injEq] <;>
    grind

/-- **Sharp combined exact `p = 2` tightness (`2 * n`) for all `n ≥ 2`:**
Over any linearly ordered commutative ring `R`, every adversary matrix on `Cslib.parity n` obeys
`frobeniusSq Γ ≤ 2 * n * M₀`, and for every `n ≥ 2` (sharp, since `n = 1` has `frobeniusSq Γ ≤ 1`)
there exists an explicit `{0, 1}` matrix attaining `frobeniusSq Γ = 2 * n` with every leaf
restriction equal to `1`. -/
theorem parity_exact_frobenius_two_mul_n {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} (hn : 2 ≤ n) :
    (∀ (Γ : Matrix (parityOnes n) (parityZeros n) R) (M₀ : R),
      (∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) ≤ M₀) →
      frobeniusSq Γ ≤ 2 * (n : R) * M₀) ∧
    (∃ Γ : Matrix (parityOnes n) (parityZeros n) R,
      frobeniusSq Γ = 2 * (n : R) ∧
        ∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) = 1) := by
  refine ⟨fun Γ M₀ hM₀ =>
      frobeniusSq_le_two_mul_n_mul_max_leaf (disjoint_parityOnes_parityZeros n) Γ M₀ hM₀, ?_⟩
  let e : Fin n × Bool → parityOnes n × parityZeros n :=
    fun p => (frobTightRow hn p, frobTightCol hn p)
  have heInj : Function.Injective e := fun p₁ p₂ h => by
    have hmem := (frobTight_mem_leaf_iff hn p₁ p₁.1 p₁.2).mpr rfl
    rw [show frobTightRow hn p₁ = frobTightRow hn p₂ from congrArg Prod.fst h,
      show frobTightCol hn p₁ = frobTightCol hn p₂ from congrArg Prod.snd h] at hmem
    exact ((frobTight_mem_leaf_iff hn p₂ p₁.1 p₁.2).mp hmem).symm
  let indMat (S : Finset (parityOnes n × parityZeros n)) :
      Matrix (parityOnes n) (parityZeros n) R :=
    fun a b => if (a, b) ∈ S then 1 else 0
  have hcard (S : Finset (parityOnes n × parityZeros n)) :
      frobeniusSq (indMat S) = (S.card : R) := by
    rw [frobeniusSq_eq_sum_sq,
      ← Fintype.sum_prod_type (f := fun x : parityOnes n × parityZeros n => (indMat S x.1 x.2) ^ 2)]
    have hsq (x : parityOnes n × parityZeros n) :
        (indMat S x.1 x.2) ^ 2 = if x ∈ S then (1 : R) else 0 := by
      simp only [indMat, Prod.mk.eta]
      split_ifs <;> simp only [one_pow, zero_pow two_ne_zero]
    simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨indMat (Finset.univ.image e), ?_, fun j d => ?_⟩
  · rw [hcard, Finset.card_image_of_injective _ heInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have hleaf : restrictLeaf (indMat (Finset.univ.image e)) j d = indMat {e (j, d)} := by
      ext a b
      simp only [restrictLeaf, indMat, Finset.mem_singleton]
      by_cases h1 : (a, b) = e (j, d)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rw [ite_eq_left rfl, ite_eq_left ((frobTight_mem_leaf_iff hn (j, d) j d).mpr rfl),
          ite_eq_left (Finset.mem_image_of_mem e (Finset.mem_univ _))]
      · rw [ite_eq_right h1]
        refine ite_eq_right_iff.mpr fun h2 => ite_eq_right fun hx => ?_
        rcases Finset.mem_image.mp hx with ⟨p, _, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact h1 (congrArg e ((frobTight_mem_leaf_iff hn p j d).mp h2))
    rw [hleaf, hcard, Finset.card_singleton, Nat.cast_one]

end Cslib.Circuits.Boolean
