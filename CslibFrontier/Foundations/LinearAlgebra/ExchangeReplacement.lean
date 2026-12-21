/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Init
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.NatDegree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Positivity

/-!
# Auxiliary exchange matrices and low-degree polynomial replacement rows

Given integer parameters `Q` and `r`, let `AuxLabel Q r = (Fin Q → Fin r) × (Fin Q → Fin r)` be
the complete auxiliary label array of cardinality `D = r ^ (2 * Q)`, with elements written
`u = (u.1, u.2)`.

This module constructs the auxiliary exchange matrix `M0`, the `{0, 1, -1}`-valued measurement
matrix `measurementMatrix` (`C^B`), the mismatch-annihilating polynomials `mismatchAnnihilator`
(`φ_{u,y}(T)`), and the low-degree auxiliary replacement rows `auxReplacementRow` (`P⃗_u(T)`) from
Sections 4.1–4.3 (pp. 26–30) and the common-denominator clearing of Section 4.6 (p. 33) of the
manuscript *The Exponential Time Hypothesis is False* (`openai/math@7ef5c0cc`):

1. **Coordinate-pair swap operators and `{0, 1, -1}`-eigenbasis (Lemma 4.1, pp. 27–28):**
   - For `s : Fin Q`, `slotSwap s` exchanges `u.1 s` and `u.2 s`, with permutation matrix
     `slotSwapMatrix Q r K s` (`Π_s`); `fullSwap` exchanges `u.1` and `u.2` across all slots,
     with permutation matrix `fullSwapMatrix Q r K` (`V_0 = ∏_s Π_s`).
   - `twoW0 Q r K = ∑ s : Fin Q, (1 - slotSwapMatrix Q r K s)` and
     `W0 Q r = (1 / 2 : ℚ) • twoW0 Q r ℚ`.
   - For an interval `I = Finset.Ico A₀ (A₀ + R)`, `fI A₀ R : ℚ[X]` is the degree-`(≤ R - 1)`
     polynomial interpolating `(-1)^k` on `k ∈ I`, and `M0 Q r A₀ R` is `V_0 f_I(W_0)`.
   - The tensor-product vectors `eigenvec K β` (`ψ_β`, indexed by `β : AuxLabel Q r`) have entries
     in `{0, 1, -1}`, form a pairwise orthogonal basis of `AuxLabel Q r → ℚ`, and are simultaneous
     eigenvectors of `slotSwapMatrix`, `fullSwapMatrix`, `W0`, and `M0`, with `M0`-eigenvalue `1`
     whenever `antisymCount β ∈ Finset.Ico A₀ (A₀ + R)`.
   - Consequently, if a vector `ξ : AuxLabel Q r → ℚ` lies in the kernel of `measurementMatrix`
     (the rows `eigenvec ℚ β` with `antisymCount β ∉ Finset.Ico A₀ (A₀ + R)`), then
     `(M0 Q r A₀ R).mulVec ξ = ξ`.

2. **Mismatch support bound (Lemma 4.2, pp. 28–29):**
   - Every factor `twoW0 Q r ℚ - c • 1` alters the first component `z.1` in at most one slot
     `s : Fin Q`. Since `fI A₀ R` is a sum of products of at most `R - 1` such factors and
     `fullSwapMatrix` swaps `u.1` with `u.2`, any nonzero entry `M0 Q r A₀ R u y ≠ 0` satisfies
     `#(mismatchSet u y) ≤ R - 1`, where `mismatchSet u y = {s : Fin Q | y.1 s ≠ u.2 s}`.

3. **Auxiliary polynomial replacement rows (Lemma 4.3, pp. 29–30):**
   - With `nodePoint s = (s.1 : ℚ) + 1` and
     `mismatchAnnihilator u y = ∏ s ∈ mismatchSet u y, (1 - C (nodePoint s)⁻¹ * X)`, the row
     `auxReplacementRow Q r A₀ R u y` has degree at most `R - 1`, evaluates at `T = 0` to `δ_u`,
     and at `T = nodePoint s` depends only on `ζ` restricted to
     `auxGroup s (u.2 s) = {y | y.1 s = u.2 s}` and `(measurementMatrix Q r A₀ R ℚ).mulVec ζ`.
   - In particular, if `g ≠ u.2 s` and `ξ` is supported on `auxGroup s g` with
     `(measurementMatrix Q r A₀ R ℚ).mulVec ξ = 0`, then
     `evalAuxReplacementRow Q r A₀ R u (nodePoint s) ξ = 0`.

4. **Common denominator clearing (Lemma 4.6, p. 33):**
   - With `commonDenom Q R = (R - 1).factorial * Q.factorial`, scaling
     `auxReplacementRow Q r A₀ R u y` by `commonDenom Q R` yields the explicit integer polynomial
     `auxReplacementRowScaledInt Q r A₀ R u y : ℤ[X]`.

## Main definitions

* `Cslib.LinearAlgebra.AuxLabel`: auxiliary coordinate space `(Fin Q → Fin r) × (Fin Q → Fin r)`.
* `Cslib.LinearAlgebra.subsetSwap`, `Cslib.LinearAlgebra.slotSwap`, `Cslib.LinearAlgebra.fullSwap`:
  coordinate-pair swap involutions.
* `Cslib.LinearAlgebra.slotSwapMatrix`, `Cslib.LinearAlgebra.fullSwapMatrix`,
  `Cslib.LinearAlgebra.twoW0`, `Cslib.LinearAlgebra.W0`: swap permutation matrices and `W₀`.
* `Cslib.LinearAlgebra.fI`, `Cslib.LinearAlgebra.M0`: parity interpolant on `I` and matrix `M₀`.
* `Cslib.LinearAlgebra.eigenvecInt`, `Cslib.LinearAlgebra.eigenvec`,
  `Cslib.LinearAlgebra.measurementIndices`, `Cslib.LinearAlgebra.measurementMatrix`:
  the `{0, 1, -1}`-valued orthogonal eigenbasis and measurement matrix `C^B`.
* `Cslib.LinearAlgebra.mismatchSet`, `Cslib.LinearAlgebra.mismatchAnnihilator`,
  `Cslib.LinearAlgebra.auxReplacementRow`, `Cslib.LinearAlgebra.evalAuxReplacementRow`:
  mismatch set `E_{u,y}`, annihilator polynomial `φ_{u,y}(T)`, and replacement row `P⃗_u(T)`.
* `Cslib.LinearAlgebra.commonDenom`, `Cslib.LinearAlgebra.auxReplacementRowScaledInt`:
  common denominator `d_den = (R - 1)! Q!` and cleared integer replacement rows.

## Main results

* `Cslib.LinearAlgebra.M0_mulVec_eq_self_of_measurementMatrix_mulVec_eq_zero`:
  Lemma 4.1 kernel invariance.
* `Cslib.LinearAlgebra.card_mismatchSet_le_of_M0_ne_zero`: Lemma 4.2 mismatch support bound.
* `Cslib.LinearAlgebra.natDegree_auxReplacementRow_le`,
  `Cslib.LinearAlgebra.evalAuxReplacementRow_zero`,
  `Cslib.LinearAlgebra.evalAuxReplacementRow_nodePoint_eq_zero_of_kernel`,
  `Cslib.LinearAlgebra.evalAuxReplacementRow_nodePoint_eq_of_eq_on_auxGroup`:
  Lemma 4.3 replacement row properties.
* `Cslib.LinearAlgebra.map_auxReplacementRowScaledInt`: Lemma 4.6 common-denominator clearing.

## References

* [OpenAI2026ETH]
-/

@[expose] public section

namespace Cslib.LinearAlgebra

open Finset Matrix Polynomial

/-! ### 1. Auxiliary coordinate space and coordinate-pair swap operators -/

/-- The auxiliary coordinate space `B = ([r]^Q)²` of pairs of length-`Q` sequences in `Fin r`. -/
abbrev AuxLabel (Q r : ℕ) : Type := (Fin Q → Fin r) × (Fin Q → Fin r)

/-- The cardinality of `AuxLabel Q r` is `D = r ^ (2 * Q)`. -/
theorem card_auxLabel (Q r : ℕ) : Fintype.card (AuxLabel Q r) = r ^ (2 * Q) := by
  simp [AuxLabel, Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]

/-- Swap `u.1 s` and `u.2 s` at all coordinates `s ∈ J`, leaving `s ∉ J` unchanged. -/
def subsetSwap {Q r : ℕ} (J : Finset (Fin Q)) (u : AuxLabel Q r) : AuxLabel Q r :=
  (fun s => if s ∈ J then u.2 s else u.1 s,
   fun s => if s ∈ J then u.1 s else u.2 s)

/-- Swap `u.1 s` and `u.2 s` at a single slot `s : Fin Q` (`ϑ_s` in Section 4.2). -/
def slotSwap {Q r : ℕ} (s : Fin Q) (u : AuxLabel Q r) : AuxLabel Q r :=
  subsetSwap {s} u

/-- Swap the complete sequences `u.1` and `u.2` (`u ↦ ū`). -/
def fullSwap {Q r : ℕ} (u : AuxLabel Q r) : AuxLabel Q r :=
  subsetSwap univ u

@[simp]
theorem subsetSwap_empty {Q r : ℕ} (u : AuxLabel Q r) : subsetSwap ∅ u = u := by
  ext s <;> simp [subsetSwap]

theorem subsetSwap_subsetSwap {Q r : ℕ} (J₁ J₂ : Finset (Fin Q)) (u : AuxLabel Q r) :
    subsetSwap J₁ (subsetSwap J₂ u) = subsetSwap (symmDiff J₁ J₂) u := by
  ext s <;> by_cases h1 : s ∈ J₁ <;> by_cases h2 : s ∈ J₂ <;>
    simp [subsetSwap, mem_symmDiff, h1, h2]

@[simp]
theorem subsetSwap_self {Q r : ℕ} (J : Finset (Fin Q)) (u : AuxLabel Q r) :
    subsetSwap J (subsetSwap J u) = u := by
  rw [subsetSwap_subsetSwap, symmDiff_self, bot_eq_empty, subsetSwap_empty]

@[simp]
theorem slotSwap_self {Q r : ℕ} (s : Fin Q) (u : AuxLabel Q r) :
    slotSwap s (slotSwap s u) = u :=
  subsetSwap_self {s} u

@[simp]
theorem fullSwap_fst {Q r : ℕ} (u : AuxLabel Q r) : (fullSwap u).1 = u.2 := by
  ext s; simp [fullSwap, subsetSwap]

@[simp]
theorem fullSwap_snd {Q r : ℕ} (u : AuxLabel Q r) : (fullSwap u).2 = u.1 := by
  ext s; simp [fullSwap, subsetSwap]

@[simp]
theorem fullSwap_self {Q r : ℕ} (u : AuxLabel Q r) : fullSwap (fullSwap u) = u :=
  subsetSwap_self univ u

/-- Permutation matrix on `AuxLabel Q r` associated to `subsetSwap J`. -/
def subsetSwapMatrix (Q r : ℕ) (K : Type*) [CommRing K] (J : Finset (Fin Q)) :
    Matrix (AuxLabel Q r) (AuxLabel Q r) K :=
  fun u y => if y = subsetSwap J u then 1 else 0

/-- The single-slot exchange matrix `Π_s` on `AuxLabel Q r`. -/
def slotSwapMatrix (Q r : ℕ) (K : Type*) [CommRing K] (s : Fin Q) :
    Matrix (AuxLabel Q r) (AuxLabel Q r) K :=
  subsetSwapMatrix Q r K {s}

/-- The full-swap permutation matrix `V_0` on `AuxLabel Q r`. -/
def fullSwapMatrix (Q r : ℕ) (K : Type*) [CommRing K] :
    Matrix (AuxLabel Q r) (AuxLabel Q r) K :=
  subsetSwapMatrix Q r K univ

@[simp]
theorem subsetSwapMatrix_empty (Q r : ℕ) (K : Type*) [CommRing K] :
    subsetSwapMatrix Q r K (∅ : Finset (Fin Q)) =
      (1 : Matrix (AuxLabel Q r) (AuxLabel Q r) K) := by
  ext u y
  simp [subsetSwapMatrix, Matrix.one_apply, eq_comm]

@[simp]
theorem subsetSwapMatrix_mulVec (Q r : ℕ) (K : Type*) [CommRing K] (J : Finset (Fin Q))
    (ζ : AuxLabel Q r → K) (u : AuxLabel Q r) :
    (subsetSwapMatrix Q r K J).mulVec ζ u = ζ (subsetSwap J u) := by
  simp [Matrix.mulVec, dotProduct, subsetSwapMatrix]

@[simp]
theorem slotSwapMatrix_mulVec (Q r : ℕ) (K : Type*) [CommRing K] (s : Fin Q)
    (ζ : AuxLabel Q r → K) (u : AuxLabel Q r) :
    (slotSwapMatrix Q r K s).mulVec ζ u = ζ (slotSwap s u) :=
  subsetSwapMatrix_mulVec Q r K {s} ζ u

@[simp]
theorem fullSwapMatrix_mulVec (Q r : ℕ) (K : Type*) [CommRing K]
    (ζ : AuxLabel Q r → K) (u : AuxLabel Q r) :
    (fullSwapMatrix Q r K).mulVec ζ u = ζ (fullSwap u) :=
  subsetSwapMatrix_mulVec Q r K univ ζ u

theorem subsetSwapMatrix_mul (Q r : ℕ) (K : Type*) [CommRing K] (J₁ J₂ : Finset (Fin Q)) :
    subsetSwapMatrix Q r K J₁ * subsetSwapMatrix Q r K J₂ =
      subsetSwapMatrix Q r K (symmDiff J₁ J₂) := by
  ext u z
  simp only [Matrix.mul_apply, subsetSwapMatrix, boole_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    subsetSwap_subsetSwap, symmDiff_comm]

@[simp]
theorem subsetSwapMatrix_mul_self (Q r : ℕ) (K : Type*) [CommRing K] (J : Finset (Fin Q)) :
    subsetSwapMatrix Q r K J * subsetSwapMatrix Q r K J = 1 := by
  rw [subsetSwapMatrix_mul, symmDiff_self, bot_eq_empty, subsetSwapMatrix_empty]

@[simp]
theorem slotSwapMatrix_mul_self (Q r : ℕ) (K : Type*) [CommRing K] (s : Fin Q) :
    slotSwapMatrix Q r K s * slotSwapMatrix Q r K s = 1 :=
  subsetSwapMatrix_mul_self Q r K {s}

theorem slotSwapMatrix_comm (Q r : ℕ) (K : Type*) [CommRing K] (s t : Fin Q) :
    slotSwapMatrix Q r K s * slotSwapMatrix Q r K t =
      slotSwapMatrix Q r K t * slotSwapMatrix Q r K s := by
  simp only [slotSwapMatrix, subsetSwapMatrix_mul, symmDiff_comm]

theorem fullSwapMatrix_mul_subsetSwapMatrix (Q r : ℕ) (K : Type*) [CommRing K]
    (J : Finset (Fin Q)) :
    fullSwapMatrix Q r K * subsetSwapMatrix Q r K J = subsetSwapMatrix Q r K Jᶜ := by
  rw [fullSwapMatrix, subsetSwapMatrix_mul, show symmDiff univ J = Jᶜ by ext; simp [mem_symmDiff]]

@[simp]
theorem fullSwapMatrix_mul_apply (Q r : ℕ) (K : Type*) [CommRing K]
    (A : Matrix (AuxLabel Q r) (AuxLabel Q r) K) (u y : AuxLabel Q r) :
    (fullSwapMatrix Q r K * A) u y = A (fullSwap u) y := by
  simp [Matrix.mul_apply, fullSwapMatrix, subsetSwapMatrix, fullSwap]

/-- The integer-valued operator `2 W_0 = ∑ s : Fin Q, (I - Π_s)` (eq. 4.6). -/
def twoW0 (Q r : ℕ) (K : Type*) [CommRing K] : Matrix (AuxLabel Q r) (AuxLabel Q r) K :=
  ∑ s : Fin Q, (1 - slotSwapMatrix Q r K s)

/-- The operator `W_0 = (1/2) ∑ s : Fin Q, (I - Π_s)` over `ℚ` (eq. 4.6). -/
def W0 (Q r : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℚ :=
  (2⁻¹ : ℚ) • twoW0 Q r ℚ

theorem two_smul_W0 (Q r : ℕ) : (2 : ℚ) • W0 Q r = twoW0 Q r ℚ := by
  simp [W0, smul_smul]

/-! ### 2. Parity interpolation polynomial `f_I` and exchange matrix `M_0` -/

/-- The `j`-th polynomial factor `(-1)^(A₀ + j) ∏_{a < j} (2 X - 2 (A₀ + a))`
appearing in the numerator of `f_I(X)` (eq. 4.7 and Lemma 4.6). -/
noncomputable def fallingTermPoly (A₀ j : ℕ) : ℚ[X] :=
  C ((-1 : ℚ) ^ (A₀ + j)) * ∏ a ∈ range j, (C 2 * X - C (2 * ((A₀ : ℚ) + a)))

/-- The parity interpolation polynomial
`f_I(z) = (-1)^{A₀} ∑_{j=0}^{R-1} (-2)^j choose(z - A₀, j)` over `ℚ` (eq. 4.7). -/
noncomputable def fI (A₀ R : ℕ) : ℚ[X] :=
  ∑ j ∈ range R, C ((j.factorial : ℚ)⁻¹) * fallingTermPoly A₀ j

theorem natDegree_fallingTermPoly_le (A₀ j : ℕ) :
    (fallingTermPoly A₀ j).natDegree ≤ j := by
  nat_degree [fallingTermPoly]

/-- The parity interpolation polynomial `fI A₀ R` has degree at most `R - 1` (eq. 4.7, p. 28). -/
theorem natDegree_fI_le (A₀ R : ℕ) : (fI A₀ R).natDegree ≤ R - 1 := by
  have _ := natDegree_fallingTermPoly_le A₀
  nat_degree [fI]

/-- Product of the `j` integer matrix factors `∏_{a < j} (2 W_0 - 2 (A₀ + a) I)`. -/
def fallingProdMatrixInt (Q r A₀ j : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℤ :=
  ((List.range j).map fun a : ℕ => twoW0 Q r ℤ - (2 * ((A₀ : ℤ) + a)) • 1).prod

/-- The `j`-th integer matrix term `(-1)^(A₀ + j) ∏_{a < j} (2 W_0 - 2 (A₀ + a) I)`
from the proof of Lemma 4.6 (p. 33). -/
def fallingTermMatrixInt (Q r A₀ j : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℤ :=
  (-1 : ℤ) ^ (A₀ + j) • fallingProdMatrixInt Q r A₀ j

/-- The auxiliary exchange matrix `M_0 = V_0 f_I(W_0)` over `ℚ` (eq. 4.7). -/
def M0 (Q r A₀ R : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℚ :=
  fullSwapMatrix Q r ℚ *
    ∑ j ∈ range R,
      ((j.factorial : ℚ)⁻¹) • (fallingTermMatrixInt Q r A₀ j).map (Int.cast : ℤ → ℚ)

/-- The scaled integer exchange matrix `(R - 1)! M_0` over `ℤ` (Lemma 4.6, p. 33). -/
def M0ScaledInt (Q r A₀ R : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℤ :=
  fullSwapMatrix Q r ℤ *
    ∑ j ∈ range R, (((R - 1).factorial / j.factorial : ℕ) : ℤ) • fallingTermMatrixInt Q r A₀ j

theorem eval_fallingTermPoly_add (A₀ q j : ℕ) :
    (fallingTermPoly A₀ j).eval ((A₀ + q : ℕ) : ℚ) =
      (-1 : ℚ) ^ A₀ * (-2 : ℚ) ^ j * (j.factorial : ℚ) * (q.choose j : ℚ) := by
  have h1 :
      (∏ a ∈ range j, (C (2 : ℚ) * X - C (2 * ((A₀ : ℚ) + a))).eval ((A₀ + q : ℕ) : ℚ)) =
        ∏ a ∈ range j, ((2 : ℚ) * ((q : ℚ) - a)) :=
    prod_congr rfl fun a _ => by simp only [eval_sub, eval_mul, eval_C, eval_X, Nat.cast_add]; ring
  rw [fallingTermPoly, eval_mul, eval_C, eval_prod, h1, prod_mul_distrib, prod_const, card_range,
    ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_add,
    show (-2 : ℚ) = -1 * 2 by norm_num, mul_pow]
  ring

/-- On the interval `I = Finset.Ico A₀ (A₀ + R)`, the polynomial `fI A₀ R` evaluates to `(-1)^k`. -/
theorem eval_fI_of_mem_Ico {A₀ R k : ℕ} (hk : k ∈ Ico A₀ (A₀ + R)) :
    (fI A₀ R).eval (k : ℚ) = (-1 : ℚ) ^ k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hk).1
  have hq : q < R := by rw [mem_Ico] at hk; omega
  rw [fI, Polynomial.eval_finsetSum,
    show ∑ j ∈ range R, (C ((j.factorial : ℚ)⁻¹) * fallingTermPoly A₀ j).eval ((A₀ + q : ℕ) : ℚ) =
        ∑ j ∈ range R, (-1 : ℚ) ^ A₀ * ((-2 : ℚ) ^ j * (q.choose j : ℚ)) from
      sum_congr rfl fun j _ => by rw [eval_mul, eval_C, eval_fallingTermPoly_add]; field_simp,
    ← mul_sum,
    ← sum_subset (range_mono (by omega : q + 1 ≤ R)) fun j _ hj => by
      simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega : q < j)],
    show ∑ j ∈ range (q + 1), (-2 : ℚ) ^ j * (q.choose j : ℚ) = (-1 : ℚ) ^ q by
      simpa [show (-2 : ℚ) + 1 = -1 by norm_num] using (add_pow (-2 : ℚ) 1 q).symm,
    ← pow_add]

/-! ### 3. Explicit `{0, 1, -1}`-eigenbasis and Lemma 4.1 -/

/-- Indicator of the ordered pair `(a, b) ∈ Fin r × Fin r`. -/
def pairInd {r : ℕ} (a b x y : Fin r) : ℤ :=
  if x = a ∧ y = b then 1 else 0

/-- 1-slot orthogonal basis function on `Fin r × Fin r` with values in `{0, 1, -1}`
(Proof of Lemma 4.1, p. 28). -/
def pairBasis {r : ℕ} (α δ x y : Fin r) : ℤ :=
  if α = δ then
    pairInd α α x y
  else if α < δ then
    pairInd α δ x y + pairInd δ α x y
  else
    pairInd δ α x y - pairInd α δ x y

/-- Swap eigenvalue of `pairBasis α δ`: `-1` when `δ < α` and `+1` otherwise. -/
def pairSign {r : ℕ} (α δ : Fin r) : ℤ :=
  if δ < α then -1 else 1

/-- Squared `ℓ₂`-norm of `pairBasis α δ`: `1` on the diagonal `α = δ` and `2` off the diagonal. -/
def pairNormSq {r : ℕ} (α δ : Fin r) : ℤ :=
  if α = δ then 1 else 2

theorem pairNormSq_pos {r : ℕ} (α δ : Fin r) : 0 < pairNormSq α δ := by
  unfold pairNormSq; split_ifs <;> omega

theorem pairInd_swap {r : ℕ} (a b x y : Fin r) : pairInd a b y x = pairInd b a x y := by
  simp [pairInd, and_comm]

theorem pairBasis_swap {r : ℕ} (α δ x y : Fin r) :
    pairBasis α δ y x = pairSign α δ * pairBasis α δ x y := by
  simp only [pairBasis, pairSign, pairInd_swap]
  split_ifs <;> grind

theorem pairBasis_mem {r : ℕ} (α δ x y : Fin r) :
    pairBasis α δ x y = 0 ∨ pairBasis α δ x y = 1 ∨ pairBasis α δ x y = -1 := by
  unfold pairBasis pairInd
  split_ifs <;> omega

private theorem sum_pairInd_mul_pairInd {r : ℕ} (a b a' b' : Fin r) :
    (∑ x : Fin r, ∑ y : Fin r, pairInd a b x y * pairInd a' b' x y) =
      if a = a' ∧ b = b' then 1 else 0 := by
  rw [← Fintype.sum_prod_type
    (f := fun p : Fin r × Fin r => pairInd a b p.1 p.2 * pairInd a' b' p.1 p.2)]
  simp [pairInd, ← Prod.mk.injEq, eq_comm]

theorem sum_pairBasis_mul_pairBasis {r : ℕ} (α δ α' δ' : Fin r) :
    (∑ x : Fin r, ∑ y : Fin r, pairBasis α δ x y * pairBasis α' δ' x y) =
      if α = α' ∧ δ = δ' then pairNormSq α δ else 0 := by
  unfold pairBasis pairNormSq
  split_ifs <;>
    simp only [add_mul, mul_add, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib,
      sum_pairInd_mul_pairInd] <;>
    split_ifs <;> omega

/-- The integer-valued simultaneous eigenvector `ψ_β` on `AuxLabel Q r` (Proof of Lemma 4.1). -/
def eigenvecInt {Q r : ℕ} (β u : AuxLabel Q r) : ℤ :=
  ∏ s : Fin Q, pairBasis (β.1 s) (β.2 s) (u.1 s) (u.2 s)

/-- The simultaneous eigenvector `ψ_β` over any commutative ring `K`. -/
def eigenvec {Q r : ℕ} (K : Type*) [CommRing K] (β : AuxLabel Q r) : AuxLabel Q r → K :=
  fun u => (eigenvecInt β u : K)

/-- The number of antisymmetric factors (`j(β)`) in `eigenvec K β`, i.e., slots `s` with
`β.2 s < β.1 s`. -/
def antisymCount {Q r : ℕ} (β : AuxLabel Q r) : ℕ :=
  #{s : Fin Q | β.2 s < β.1 s}

/-- Squared `ℓ₂`-norm of `eigenvecInt β`. -/
def eigenNormSq {Q r : ℕ} (β : AuxLabel Q r) : ℤ :=
  ∏ s : Fin Q, pairNormSq (β.1 s) (β.2 s)

theorem eigenNormSq_pos {Q r : ℕ} (β : AuxLabel Q r) : 0 < eigenNormSq β :=
  prod_pos fun s _ => pairNormSq_pos (β.1 s) (β.2 s)

/-- Every entry of `eigenvecInt β` belongs to `{0, 1, -1}`. -/
theorem eigenvecInt_mem {Q r : ℕ} (β u : AuxLabel Q r) :
    eigenvecInt β u = 0 ∨ eigenvecInt β u = 1 ∨ eigenvecInt β u = -1 :=
  prod_induction (fun s => pairBasis (β.1 s) (β.2 s) (u.1 s) (u.2 s))
    (fun x : ℤ => x = 0 ∨ x = 1 ∨ x = -1)
    (fun _ _ ha hb => by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide)
    (Or.inr (Or.inl rfl)) fun s _ => pairBasis_mem (β.1 s) (β.2 s) (u.1 s) (u.2 s)

theorem abs_eigenvecInt_le_one {Q r : ℕ} (β u : AuxLabel Q r) : |eigenvecInt β u| ≤ 1 := by
  rcases eigenvecInt_mem β u with h | h | h <;> simp [h]

theorem eigenvecInt_slotSwap {Q r : ℕ} (s : Fin Q) (β u : AuxLabel Q r) :
    eigenvecInt β (slotSwap s u) = pairSign (β.1 s) (β.2 s) * eigenvecInt β u := by
  unfold eigenvecInt
  rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase univ _ (mem_univ s), ← mul_assoc]
  congr 1
  · simpa [slotSwap, subsetSwap] using pairBasis_swap (β.1 s) (β.2 s) (u.1 s) (u.2 s)
  · exact prod_congr rfl fun t ht => by simp [slotSwap, subsetSwap, ne_of_mem_erase ht]

theorem slotSwapMatrix_mulVec_eigenvec (Q r : ℕ) (K : Type*) [CommRing K]
    (s : Fin Q) (β : AuxLabel Q r) :
    (slotSwapMatrix Q r K s).mulVec (eigenvec K β) =
      (pairSign (β.1 s) (β.2 s) : K) • eigenvec K β := by
  ext u
  simp [eigenvec, eigenvecInt_slotSwap]

theorem prod_pairSign_eq_neg_one_pow_antisymCount {Q r : ℕ} (β : AuxLabel Q r) :
    (∏ s : Fin Q, pairSign (β.1 s) (β.2 s)) = (-1 : ℤ) ^ antisymCount β := by
  unfold pairSign antisymCount
  rw [prod_ite, prod_const, prod_const_one, mul_one]

theorem eigenvecInt_fullSwap {Q r : ℕ} (β u : AuxLabel Q r) :
    eigenvecInt β (fullSwap u) = (-1 : ℤ) ^ antisymCount β * eigenvecInt β u := by
  simp only [eigenvecInt, fullSwap_fst, fullSwap_snd]
  rw [prod_congr rfl fun s _ => pairBasis_swap (β.1 s) (β.2 s) (u.1 s) (u.2 s),
    prod_mul_distrib, prod_pairSign_eq_neg_one_pow_antisymCount]

theorem fullSwapMatrix_mulVec_eigenvec (Q r : ℕ) (K : Type*) [CommRing K]
    (β : AuxLabel Q r) :
    (fullSwapMatrix Q r K).mulVec (eigenvec K β) =
      ((-1 : K) ^ antisymCount β) • eigenvec K β := by
  ext u
  simp [eigenvec, eigenvecInt_fullSwap]

theorem sum_one_sub_pairSign {Q r : ℕ} (β : AuxLabel Q r) :
    (∑ s : Fin Q, (1 - pairSign (β.1 s) (β.2 s))) = 2 * (antisymCount β : ℤ) := by
  have h : ∀ s : Fin Q, 1 - pairSign (β.1 s) (β.2 s) = if β.2 s < β.1 s then 2 else 0 := fun s => by
    unfold pairSign; split_ifs <;> omega
  simp [h, antisymCount, sum_ite, mul_comm]

theorem twoW0_mulVec_eigenvec (Q r : ℕ) (K : Type*) [CommRing K] (β : AuxLabel Q r) :
    (twoW0 Q r K).mulVec (eigenvec K β) = (2 * (antisymCount β : K)) • eigenvec K β := by
  ext u
  have hZ := congrArg (Int.cast : ℤ → K) (sum_one_sub_pairSign β)
  push_cast at hZ
  simp only [twoW0, Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    slotSwapMatrix_mulVec_eigenvec, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← hZ, sum_mul, sub_mul, one_mul]

theorem W0_mulVec_eigenvec {Q r : ℕ} (β : AuxLabel Q r) :
    (W0 Q r).mulVec (eigenvec ℚ β) = (antisymCount β : ℚ) • eigenvec ℚ β := by
  rw [W0, Matrix.smul_mulVec, twoW0_mulVec_eigenvec, smul_smul]
  ring_nf

private theorem fallingProdMatrixInt_mulVec_eigenvec (Q r A₀ j : ℕ) (β : AuxLabel Q r) :
    (fallingProdMatrixInt Q r A₀ j).mulVec (eigenvec ℤ β) =
      (∏ a ∈ range j, (2 * (antisymCount β : ℤ) - 2 * ((A₀ : ℤ) + a))) • eigenvec ℤ β := by
  unfold fallingProdMatrixInt
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, twoW0_mulVec_eigenvec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, Matrix.mulVec_smul, ih, smul_smul,
      prod_range_succ, mul_comm]

theorem fallingTermMatrixInt_mulVec_eigenvec (Q r A₀ j : ℕ) (β : AuxLabel Q r) :
    (fallingTermMatrixInt Q r A₀ j).mulVec (eigenvec ℤ β) =
      ((-1 : ℤ) ^ (A₀ + j) *
          ∏ a ∈ range j, (2 * (antisymCount β : ℤ) - 2 * ((A₀ : ℤ) + a))) •
        eigenvec ℤ β := by
  unfold fallingTermMatrixInt
  rw [Matrix.smul_mulVec, fallingProdMatrixInt_mulVec_eigenvec, smul_smul]

theorem fallingTermMatrix_map_mulVec_eigenvec (Q r A₀ j : ℕ) (β : AuxLabel Q r) :
    ((fallingTermMatrixInt Q r A₀ j).map (Int.cast : ℤ → ℚ)).mulVec (eigenvec ℚ β) =
      (fallingTermPoly A₀ j).eval (antisymCount β : ℚ) • eigenvec ℚ β := by
  ext u
  have hQ := congrArg (Int.cast : ℤ → ℚ)
    (congrFun (fallingTermMatrixInt_mulVec_eigenvec Q r A₀ j β) u)
  simpa [Matrix.mulVec, dotProduct, eigenvec, fallingTermPoly, eval_prod] using hQ

theorem M0_mulVec_eigenvec {Q r A₀ R : ℕ} (β : AuxLabel Q r) :
    (M0 Q r A₀ R).mulVec (eigenvec ℚ β) =
      ((-1 : ℚ) ^ antisymCount β * (fI A₀ R).eval (antisymCount β : ℚ)) • eigenvec ℚ β := by
  simp only [M0, fI, Polynomial.eval_finsetSum, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, fallingTermMatrix_map_mulVec_eigenvec, ← sum_smul, eval_mul, eval_C,
    smul_smul, Matrix.mulVec_smul, fullSwapMatrix_mulVec_eigenvec,
    mul_comm ((-1 : ℚ) ^ antisymCount β)]

/-- When `antisymCount β ∈ Finset.Ico A₀ (A₀ + R)`, `M0 Q r A₀ R` fixes `eigenvec ℚ β`. -/
theorem M0_mulVec_eigenvec_of_mem_Ico {Q r A₀ R : ℕ} {β : AuxLabel Q r}
    (hβ : antisymCount β ∈ Ico A₀ (A₀ + R)) :
    (M0 Q r A₀ R).mulVec (eigenvec ℚ β) = eigenvec ℚ β := by
  rw [M0_mulVec_eigenvec, eval_fI_of_mem_Ico hβ, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- Orthogonality of the `{0, 1, -1}`-eigenbasis `eigenvecInt` on `AuxLabel Q r`. -/
theorem sum_eigenvecInt_mul_eigenvecInt {Q r : ℕ} (β β' : AuxLabel Q r) :
    (∑ u : AuxLabel Q r, eigenvecInt β u * eigenvecInt β' u) =
      if β = β' then eigenNormSq β else 0 := by
  let e : (Fin Q → Fin r × Fin r) ≃ AuxLabel Q r :=
    ⟨fun f => (fun s => (f s).1, fun s => (f s).2), fun u s => (u.1 s, u.2 s),
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  simp only [eigenvecInt, eigenNormSq, ← prod_mul_distrib, e, Equiv.coe_fn_mk,
    ← Fintype.prod_sum (fun s (p : Fin r × Fin r) =>
      pairBasis (β.1 s) (β.2 s) p.1 p.2 * pairBasis (β'.1 s) (β'.2 s) p.1 p.2),
    Fintype.sum_prod_type, sum_pairBasis_mul_pairBasis]
  split_ifs with h
  · simp [h]
  · obtain ⟨s, hs⟩ : ∃ s, ¬(β.1 s = β'.1 s ∧ β.2 s = β'.2 s) := by
      by_contra! hall
      exact h (Prod.ext (funext fun s => (hall s).1) (funext fun s => (hall s).2))
    exact prod_eq_zero (mem_univ s) (by simp [hs])

/-- The square matrix whose `β`-th row is `eigenvec ℚ β`. -/
def eigenMatrix (Q r : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℚ :=
  fun β u => eigenvec ℚ β u

/-- The inverse diagonal norm matrix matching `eigenMatrix Q r`. -/
def invNormDiag (Q r : ℕ) : Matrix (AuxLabel Q r) (AuxLabel Q r) ℚ :=
  diagonal (fun β => (eigenNormSq β : ℚ)⁻¹)

private theorem invNormDiag_mul_eigenMatrix_apply (Q r : ℕ) (β u : AuxLabel Q r) :
    (invNormDiag Q r * eigenMatrix Q r) β u = (eigenNormSq β : ℚ)⁻¹ * eigenvec ℚ β u := by
  simp [invNormDiag, eigenMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

theorem invNormDiag_mul_eigenMatrix_mul_transpose (Q r : ℕ) :
    (invNormDiag Q r * eigenMatrix Q r) * (eigenMatrix Q r)ᵀ = 1 := by
  ext β β'
  have horth := congrArg (Int.cast : ℤ → ℚ) (sum_eigenvecInt_mul_eigenvecInt β β')
  push_cast at horth
  rw [Matrix.mul_apply]
  simp only [invNormDiag_mul_eigenMatrix_apply, transpose_apply, eigenMatrix, eigenvec,
    mul_assoc, ← mul_sum, horth, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (Int.cast_ne_zero.mpr (eigenNormSq_pos β).ne')
  · simp

theorem transpose_eigenMatrix_mul_invNormDiag_mul_eigenMatrix (Q r : ℕ) :
    (eigenMatrix Q r)ᵀ * (invNormDiag Q r * eigenMatrix Q r) = 1 :=
  mul_eq_one_comm.1 (invNormDiag_mul_eigenMatrix_mul_transpose Q r)

/-- Orthogonal basis expansion of any vector `ξ : AuxLabel Q r → ℚ` in terms of `eigenvec ℚ β`. -/
theorem eq_sum_eigenvec (Q r : ℕ) (ξ : AuxLabel Q r → ℚ) :
    ξ = ∑ β : AuxLabel Q r,
      ((eigenNormSq β : ℚ)⁻¹ * dotProduct (eigenvec ℚ β) ξ) • eigenvec ℚ β := by
  ext u
  have h := congrFun (congrArg (·.mulVec ξ)
    (transpose_eigenMatrix_mul_invNormDiag_mul_eigenMatrix Q r)) u
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [Matrix.mulVec, dotProduct, transpose_apply, eigenMatrix,
    invNormDiag_mul_eigenMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← mul_sum] at h ⊢
  exact h.symm.trans (sum_congr rfl fun β _ => by ring)

/-- The set of basis indices `β : AuxLabel Q r` whose antisymmetric count `j(β)` lies outside the
interval `I = Finset.Ico A₀ (A₀ + R)`. -/
def measurementIndices (Q r A₀ R : ℕ) : Finset (AuxLabel Q r) :=
  univ.filter (fun β => antisymCount β ∉ Ico A₀ (A₀ + R))

/-- The number of measurement rows `#(measurementIndices Q r A₀ R)` plus the number of fixed
basis indices in `I = Finset.Ico A₀ (A₀ + R)` equals `D = r ^ (2 * Q)`. -/
theorem card_measurementIndices_add_card_mem_Ico (Q r A₀ R : ℕ) :
    #(measurementIndices Q r A₀ R) +
        #(univ.filter fun β : AuxLabel Q r => antisymCount β ∈ Ico A₀ (A₀ + R)) =
      r ^ (2 * Q) := by
  rw [measurementIndices, add_comm, card_filter_add_card_filter_not, card_univ, card_auxLabel]

/-- At each slot, the number of antisymmetric pairs `(α, δ) ∈ Fin r × Fin r` with `δ < α` satisfies
`2 * #{p : Fin r × Fin r | p.2 < p.1} + r = r ^ 2` (i.e., `r * (r - 1) / 2` pairs with eigenvalue
`-1` and `r * (r + 1) / 2` pairs with eigenvalue `+1`, Proof of Lemma 4.1, p. 28). -/
theorem two_mul_card_antisymPair_add_eq_sq (r : ℕ) :
    2 * #{p : Fin r × Fin r | p.2 < p.1} + r = r ^ 2 := by
  have hswap : #{p : Fin r × Fin r | p.2 < p.1} = #{p : Fin r × Fin r | p.1 < p.2} :=
    card_equiv (Equiv.prodComm _ _) fun p => by simp
  have hdiag : #{p : Fin r × Fin r | p.1 = p.2} = r := by
    rw [show (univ.filter fun p : Fin r × Fin r => p.1 = p.2) = (univ : Finset (Fin r)).diag by
      ext; simp [mem_diag], diag_card, card_univ, Fintype.card_fin]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r × Fin r)))
    (p := fun p : Fin r × Fin r => p.1 = p.2)
  rw [card_filter_eq_add univ (p := fun p : Fin r × Fin r => p.2 < p.1)
      (q := fun p => p.1 < p.2) (fun _ _ => ne_iff_lt_or_gt.trans or_comm)
      (fun _ _ => not_lt_of_gt),
    card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h1
  omega

/-- The `{0, 1, -1}`-valued measurement matrix `C^B` of Lemma 4.1 (p. 28), whose rows are the
transposes of `eigenvec K β` for `β ∈ measurementIndices Q r A₀ R`. -/
def measurementMatrix (Q r A₀ R : ℕ) (K : Type*) [CommRing K] :
    Matrix (measurementIndices Q r A₀ R) (AuxLabel Q r) K :=
  fun β u => eigenvec K β.val u

theorem measurementMatrix_entry_mem (Q r A₀ R : ℕ) (β : measurementIndices Q r A₀ R)
    (u : AuxLabel Q r) :
    measurementMatrix Q r A₀ R ℤ β u = 0 ∨
      measurementMatrix Q r A₀ R ℤ β u = 1 ∨
      measurementMatrix Q r A₀ R ℤ β u = -1 :=
  eigenvecInt_mem β.val u

theorem measurementMatrix_mulVec_eq_zero_iff (Q r A₀ R : ℕ) (K : Type*) [CommRing K]
    (ξ : AuxLabel Q r → K) :
    (measurementMatrix Q r A₀ R K).mulVec ξ = 0 ↔
      ∀ β : AuxLabel Q r, antisymCount β ∉ Ico A₀ (A₀ + R) → dotProduct (eigenvec K β) ξ = 0 :=
  ⟨fun h β hβ => congrFun h ⟨β, mem_filter.2 ⟨mem_univ β, hβ⟩⟩,
    fun h => funext fun ⟨β, hβ⟩ => h β (mem_filter.1 hβ).2⟩

/-- **Lemma 4.1 (Kernel invariance, p. 28)**: if `(measurementMatrix Q r A₀ R ℚ).mulVec ξ = 0`,
then `M0 Q r A₀ R` fixes `ξ`. -/
theorem M0_mulVec_eq_self_of_measurementMatrix_mulVec_eq_zero {Q r A₀ R : ℕ}
    {ξ : AuxLabel Q r → ℚ} (hker : (measurementMatrix Q r A₀ R ℚ).mulVec ξ = 0) :
    (M0 Q r A₀ R).mulVec ξ = ξ := by
  rw [measurementMatrix_mulVec_eq_zero_iff] at hker
  conv_lhs => rw [eq_sum_eigenvec Q r ξ]
  conv_rhs => rw [eq_sum_eigenvec Q r ξ]
  rw [Matrix.mulVec_sum]
  refine sum_congr rfl fun β _ => ?_
  by_cases hβ : antisymCount β ∈ Ico A₀ (A₀ + R)
  · rw [Matrix.mulVec_smul, M0_mulVec_eigenvec_of_mem_Ico hβ]
  · simp [hker β hβ]

/-! ### 4. Mismatch support bound (Lemma 4.2, pp. 28–29) -/

/-- The mismatch set `E_{u,y} = {s : Fin Q | y.1 s ≠ u.2 s}` (eq. 4.9). -/
def mismatchSet {Q r : ℕ} (u y : AuxLabel Q r) : Finset (Fin Q) :=
  univ.filter (fun s => y.1 s ≠ u.2 s)

/-- First-component disagreement set `{s : Fin Q | y.1 s ≠ z.1 s}` used to track support width
across matrix products in `f_I(W_0)`. -/
private def firstDiffSet {Q r : ℕ} (z y : AuxLabel Q r) : Finset (Fin Q) :=
  univ.filter (fun s => y.1 s ≠ z.1 s)

private theorem firstDiffSet_fullSwap {Q r : ℕ} (u y : AuxLabel Q r) :
    firstDiffSet (fullSwap u) y = mismatchSet u y := by
  ext s; simp [firstDiffSet, mismatchSet]

/-- A matrix `A` has first-component disagreement bounded by `k` on all nonzero entries. -/
private def HasFirstDiffBound (Q r : ℕ) (K : Type*) [CommRing K] (k : ℕ)
    (A : Matrix (AuxLabel Q r) (AuxLabel Q r) K) : Prop :=
  ∀ z y, A z y ≠ 0 → #(firstDiffSet z y) ≤ k

private theorem hasFirstDiffBound_one (Q r : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    HasFirstDiffBound Q r K k 1 := fun z y hne => by
  obtain rfl : z = y := by_contra fun h => hne (Matrix.one_apply_ne h)
  simp [firstDiffSet]

private theorem hasFirstDiffBound_sub {Q r : ℕ} {K : Type*} [CommRing K] {k : ℕ}
    {A B : Matrix (AuxLabel Q r) (AuxLabel Q r) K}
    (hA : HasFirstDiffBound Q r K k A) (hB : HasFirstDiffBound Q r K k B) :
    HasFirstDiffBound Q r K k (A - B) := fun z y hne =>
  (em (A z y = 0)).elim (fun hAz => hB z y fun hBz => hne (by simp [hAz, hBz])) (hA z y)

private theorem hasFirstDiffBound_smul {Q r : ℕ} {K : Type*} [CommRing K] {k : ℕ} (c : K)
    {A : Matrix (AuxLabel Q r) (AuxLabel Q r) K} (hA : HasFirstDiffBound Q r K k A) :
    HasFirstDiffBound Q r K k (c • A) :=
  fun z y hne => hA z y fun hAz => hne (by simp [hAz])

private theorem hasFirstDiffBound_sum {Q r : ℕ} {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (k : ℕ) (f : ι → Matrix (AuxLabel Q r) (AuxLabel Q r) K)
    (hf : ∀ i ∈ s, HasFirstDiffBound Q r K k (f i)) :
    HasFirstDiffBound Q r K k (∑ i ∈ s, f i) := fun z y hne =>
  let ⟨i, hi, hfi⟩ := exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.sum_apply] using hne)
  hf i hi z y hfi

private theorem hasFirstDiffBound_fallingTermMatrixInt (Q r A₀ j : ℕ) :
    HasFirstDiffBound Q r ℤ j (fallingTermMatrixInt Q r A₀ j) := by
  refine hasFirstDiffBound_smul _ ?_
  induction j with
  | zero => exact hasFirstDiffBound_one Q r ℤ 0
  | succ j ih =>
    rw [fallingProdMatrixInt, List.range_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
    have hfac : HasFirstDiffBound Q r ℤ 1 (twoW0 Q r ℤ - (2 * ((A₀ : ℤ) + j)) • 1) :=
      hasFirstDiffBound_sub
        (hasFirstDiffBound_sum univ 1 _ fun s _ => hasFirstDiffBound_sub
          (hasFirstDiffBound_one Q r ℤ 1) fun z y hne => by
            obtain rfl : y = slotSwap s z :=
              by_contra fun h => hne (by simp [slotSwapMatrix, subsetSwapMatrix,
                show y ≠ subsetSwap {s} z from h])
            exact (card_le_card (t := {s}) fun t ht => by
              simp only [firstDiffSet, slotSwap, subsetSwap, mem_filter, mem_univ, true_and,
                mem_singleton] at ht ⊢
              exact not_imp_not.mp (fun hts => by simp [hts]) ht).trans (by simp))
        (hasFirstDiffBound_smul _ (hasFirstDiffBound_one Q r ℤ 1))
    intro z y hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact (card_filter_le_add univ fun _ _ hs =>
        or_iff_not_imp_left.mpr fun h1 h2 => hs (h2.trans (not_ne_iff.mp h1))).trans
      (Nat.add_le_add (ih z w (left_ne_zero_of_mul hw)) (hfac w y (right_ne_zero_of_mul hw)))

private theorem card_mismatchSet_le_of_fullSwap_sum {Q r A₀ R : ℕ} {K : Type*} [CommRing K]
    (c : ℕ → K) (f : ℤ → K) (hf : f 0 = 0) {u y : AuxLabel Q r}
    (hne : (fullSwapMatrix Q r K * ∑ j ∈ range R,
      c j • (fallingTermMatrixInt Q r A₀ j).map f) u y ≠ 0) :
    #(mismatchSet u y) ≤ R - 1 := by
  rw [fullSwapMatrix_mul_apply] at hne
  rw [← firstDiffSet_fullSwap]
  exact hasFirstDiffBound_sum (range R) (R - 1) _ (fun j hj =>
    hasFirstDiffBound_smul _ fun z w hzw =>
      (hasFirstDiffBound_fallingTermMatrixInt Q r A₀ j z w fun h0 => hzw (by simp [h0, hf])).trans
        (Nat.le_sub_one_of_lt (mem_range.1 hj))) (fullSwap u) y hne

/-- **Lemma 4.2 (Mismatch support bound, pp. 28–29)**: if `M0 Q r A₀ R u y ≠ 0`, then
`#{s : Fin Q | y.1 s ≠ u.2 s} ≤ R - 1`. -/
theorem card_mismatchSet_le_of_M0_ne_zero {Q r A₀ R : ℕ} {u y : AuxLabel Q r}
    (hne : M0 Q r A₀ R u y ≠ 0) :
    #(mismatchSet u y) ≤ R - 1 :=
  card_mismatchSet_le_of_fullSwap_sum _ Int.cast Int.cast_zero hne

/-- Integer counterpart of Lemma 4.2 for `M0ScaledInt Q r A₀ R`. -/
theorem card_mismatchSet_le_of_M0ScaledInt_ne_zero {Q r A₀ R : ℕ} {u y : AuxLabel Q r}
    (hne : M0ScaledInt Q r A₀ R u y ≠ 0) :
    #(mismatchSet u y) ≤ R - 1 :=
  card_mismatchSet_le_of_fullSwap_sum _ id rfl (by simpa [M0ScaledInt] using hne)

/-! ### 5. Auxiliary polynomial replacement rows (Lemma 4.3, pp. 29–30) -/

/-- The 1-based evaluation node `t = s.1 + 1 ∈ {1, ..., Q}` associated to `s : Fin Q`. -/
def nodePoint {Q : ℕ} (s : Fin Q) : ℚ :=
  (s.val : ℚ) + 1

theorem nodePoint_pos {Q : ℕ} (s : Fin Q) : 0 < nodePoint s := by
  unfold nodePoint; positivity

theorem nodePoint_ne_zero {Q : ℕ} (s : Fin Q) : nodePoint s ≠ 0 :=
  (nodePoint_pos s).ne'

/-- The Lagrange mismatch annihilator polynomial
`φ_{u,y}(T) = ∏_{s ∈ E_{u,y}} (1 - T / (s.1 + 1)) ∈ ℚ[X]` (eq. 4.9). -/
noncomputable def mismatchAnnihilator {Q r : ℕ} (u y : AuxLabel Q r) : ℚ[X] :=
  ∏ s ∈ mismatchSet u y, (1 - C (nodePoint s)⁻¹ * X)

@[simp]
theorem eval_mismatchAnnihilator_zero {Q r : ℕ} (u y : AuxLabel Q r) :
    (mismatchAnnihilator u y).eval 0 = 1 := by
  simp [mismatchAnnihilator, eval_prod]

theorem eval_mismatchAnnihilator_nodePoint_of_ne {Q r : ℕ} {u y : AuxLabel Q r} {s : Fin Q}
    (hne : y.1 s ≠ u.2 s) :
    (mismatchAnnihilator u y).eval (nodePoint s) = 0 := by
  rw [mismatchAnnihilator, eval_prod]
  exact prod_eq_zero (mem_filter.2 ⟨mem_univ s, hne⟩)
    (by simp [inv_mul_cancel₀ (nodePoint_ne_zero s)])

theorem natDegree_mismatchAnnihilator_le {Q r : ℕ} (u y : AuxLabel Q r) :
    (mismatchAnnihilator u y).natDegree ≤ #(mismatchSet u y) := by
  nat_degree [mismatchAnnihilator]

/-- The auxiliary replacement polynomial row `P⃗_u(T) ∈ (AuxLabel Q r → ℚ[X])` (eq. 4.10):
`P⃗_u(T)_y = (I - M_0)[u, y] + M_0[u, y] φ_{u,y}(T)`. -/
noncomputable def auxReplacementRow (Q r A₀ R : ℕ) (u y : AuxLabel Q r) : ℚ[X] :=
  C ((1 - M0 Q r A₀ R) u y) + C (M0 Q r A₀ R u y) * mismatchAnnihilator u y

/-- Pairing `⟨P⃗_u(t), ζ⟩` of `auxReplacementRow Q r A₀ R u` with `ζ : AuxLabel Q r → ℚ`
at `T = t` (eq. 4.11). -/
noncomputable def evalAuxReplacementRow (Q r A₀ R : ℕ) (u : AuxLabel Q r) (t : ℚ)
    (ζ : AuxLabel Q r → ℚ) : ℚ :=
  ∑ y : AuxLabel Q r, (auxReplacementRow Q r A₀ R u y).eval t * ζ y

/-- The auxiliary coordinate group `S^B_{s, g} = {y : AuxLabel Q r | y.1 s = g}` (eq. 4.3). -/
def auxGroup {Q r : ℕ} (s : Fin Q) (g : Fin r) : Finset (AuxLabel Q r) :=
  univ.filter (fun y => y.1 s = g)

@[simp]
theorem mem_auxGroup {Q r : ℕ} {s : Fin Q} {g : Fin r} {y : AuxLabel Q r} :
    y ∈ auxGroup s g ↔ y.1 s = g := by
  simp [auxGroup]

theorem disjoint_auxGroup {Q r : ℕ} (s : Fin Q) {g₁ g₂ : Fin r} (hne : g₁ ≠ g₂) :
    Disjoint (auxGroup (r := r) s g₁) (auxGroup (r := r) s g₂) :=
  Finset.disjoint_left.2 fun _ h1 h2 => hne ((mem_auxGroup.1 h1).symm.trans (mem_auxGroup.1 h2))

theorem biUnion_auxGroup {Q r : ℕ} (s : Fin Q) :
    univ.biUnion (auxGroup (Q := Q) (r := r) s) = univ :=
  Finset.ext fun _ => by simp [mem_biUnion]

/-- Restriction of a vector `ζ : AuxLabel Q r → K` to `auxGroup s g`, extended by zero outside
`auxGroup s g` (Section 4.3, p. 29). -/
def auxGroupRestrict {Q r : ℕ} {K : Type*} [Zero K] (s : Fin Q) (g : Fin r)
    (ζ : AuxLabel Q r → K) : AuxLabel Q r → K :=
  fun y => if y ∈ auxGroup s g then ζ y else 0

theorem sum_auxGroupRestrict {Q r : ℕ} {K : Type*} [AddCommMonoid K] (s : Fin Q)
    (ζ : AuxLabel Q r → K) :
    (∑ g : Fin r, auxGroupRestrict s g ζ) = ζ :=
  funext fun _ => by simp [auxGroupRestrict]

/-- **Equation (4.12) (p. 29)**: the measurement vector `C^B ζ` is the sum over `g : Fin r` of the
restricted measurement vectors `C^B (ζ|_{S^B_{s, g}})`. -/
theorem sum_measurementMatrix_mulVec_auxGroupRestrict (Q r A₀ R : ℕ) (K : Type*) [CommRing K]
    (s : Fin Q) (ζ : AuxLabel Q r → K) :
    (∑ g : Fin r, (measurementMatrix Q r A₀ R K).mulVec (auxGroupRestrict s g ζ)) =
      (measurementMatrix Q r A₀ R K).mulVec ζ := by
  rw [← Matrix.mulVec_sum, sum_auxGroupRestrict]

/-- **Lemma 4.3 (Degree bound, p. 29)**: every entry of `auxReplacementRow Q r A₀ R u` has degree
at most `R - 1`. -/
theorem natDegree_auxReplacementRow_le (Q r A₀ R : ℕ) (u y : AuxLabel Q r) :
    (auxReplacementRow Q r A₀ R u y).natDegree ≤ R - 1 := by
  unfold auxReplacementRow
  by_cases hne : M0 Q r A₀ R u y = 0
  · nat_degree [hne, map_zero, zero_mul, add_zero]
  · have := (natDegree_mismatchAnnihilator_le u y).trans (card_mismatchSet_le_of_M0_ne_zero hne)
    nat_degree

/-- **Lemma 4.3 (Value at zero, p. 29)**: `P⃗_u(0) = δ_u`. -/
@[simp]
theorem eval_auxReplacementRow_zero (Q r A₀ R : ℕ) (u y : AuxLabel Q r) :
    (auxReplacementRow Q r A₀ R u y).eval 0 = if u = y then 1 else 0 := by
  unfold auxReplacementRow
  rw [eval_add, eval_mul, eval_C, eval_C, eval_mismatchAnnihilator_zero, mul_one,
    Matrix.sub_apply, Matrix.one_apply, sub_add_cancel]

/-- **Lemma 4.3 (Linear form at zero, p. 29)**: `⟨P⃗_u(0), ζ⟩ = ζ u`. -/
@[simp]
theorem evalAuxReplacementRow_zero (Q r A₀ R : ℕ) (u : AuxLabel Q r) (ζ : AuxLabel Q r → ℚ) :
    evalAuxReplacementRow Q r A₀ R u 0 ζ = ζ u := by
  simp [evalAuxReplacementRow]

/-- Equation (4.11) decomposition of `⟨P⃗_u(t), ζ⟩`. -/
theorem evalAuxReplacementRow_eq (Q r A₀ R : ℕ) (u : AuxLabel Q r) (t : ℚ)
    (ζ : AuxLabel Q r → ℚ) :
    evalAuxReplacementRow Q r A₀ R u t ζ =
      ((1 - M0 Q r A₀ R).mulVec ζ) u +
        ∑ y : AuxLabel Q r, M0 Q r A₀ R u y * (mismatchAnnihilator u y).eval t * ζ y := by
  unfold evalAuxReplacementRow auxReplacementRow
  simp only [eval_add, eval_mul, eval_C, add_mul, sum_add_distrib]
  rfl

/-- At `t = nodePoint s`, the sum in (4.11) ranges only over `y ∈ auxGroup s (u.2 s)`. -/
theorem evalAuxReplacementRow_nodePoint (Q r A₀ R : ℕ) (u : AuxLabel Q r) (s : Fin Q)
    (ζ : AuxLabel Q r → ℚ) :
    evalAuxReplacementRow Q r A₀ R u (nodePoint s) ζ =
      ((1 - M0 Q r A₀ R).mulVec ζ) u +
        ∑ y ∈ auxGroup s (u.2 s),
          M0 Q r A₀ R u y * (mismatchAnnihilator u y).eval (nodePoint s) * ζ y := by
  rw [evalAuxReplacementRow_eq]
  congr 1
  refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
  simp only [auxGroup, mem_filter, mem_univ, true_and] at hy
  rw [eval_mismatchAnnihilator_nodePoint_of_ne hy, mul_zero, zero_mul]

/-- **Lemma 4.3 (Determination by assigned group and measurements, p. 29)**: at `t = nodePoint s`,
`⟨P⃗_u(nodePoint s), ζ⟩` is uniquely determined by `ζ` on `auxGroup s (u.2 s)` and
`(measurementMatrix Q r A₀ R ℚ).mulVec ζ`. -/
theorem evalAuxReplacementRow_nodePoint_eq_of_eq_on_auxGroup
    (Q r A₀ R : ℕ) (u : AuxLabel Q r) (s : Fin Q) (ζ₁ ζ₂ : AuxLabel Q r → ℚ)
    (hgroup : ∀ y ∈ auxGroup s (u.2 s), ζ₁ y = ζ₂ y)
    (hmeas : (measurementMatrix Q r A₀ R ℚ).mulVec ζ₁ =
      (measurementMatrix Q r A₀ R ℚ).mulVec ζ₂) :
    evalAuxReplacementRow Q r A₀ R u (nodePoint s) ζ₁ =
      evalAuxReplacementRow Q r A₀ R u (nodePoint s) ζ₂ := by
  rw [evalAuxReplacementRow_nodePoint, evalAuxReplacementRow_nodePoint]
  have hdiff : ((1 - M0 Q r A₀ R).mulVec (ζ₁ - ζ₂)) u = 0 := by
    have hker : (measurementMatrix Q r A₀ R ℚ).mulVec (ζ₁ - ζ₂) = 0 := by
      rw [Matrix.mulVec_sub, hmeas, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec,
      M0_mulVec_eq_self_of_measurementMatrix_mulVec_eq_zero hker, sub_self, Pi.zero_apply]
  rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at hdiff
  rw [hdiff]
  exact congrArg _ (sum_congr rfl fun y hy => by rw [hgroup y hy])

/-- **Lemma 4.3 (Restricted kernel vanishing, p. 29)**: for `g ≠ u.2 s`, if `ξ` is supported on
`auxGroup s g` and `(measurementMatrix Q r A₀ R ℚ).mulVec ξ = 0`, then
`⟨P⃗_u(nodePoint s), ξ⟩ = 0`. -/
theorem evalAuxReplacementRow_nodePoint_eq_zero_of_kernel
    (Q r A₀ R : ℕ) (u : AuxLabel Q r) (s : Fin Q) (g : Fin r) (hg : g ≠ u.2 s)
    (ξ : AuxLabel Q r → ℚ) (hsupp : ∀ y, y ∉ auxGroup s g → ξ y = 0)
    (hker : (measurementMatrix Q r A₀ R ℚ).mulVec ξ = 0) :
    evalAuxReplacementRow Q r A₀ R u (nodePoint s) ξ = 0 :=
  (evalAuxReplacementRow_nodePoint_eq_of_eq_on_auxGroup Q r A₀ R u s ξ 0
    (fun y hy => hsupp y fun h => hg ((mem_auxGroup.1 h).symm.trans (mem_auxGroup.1 hy)))
    (by simp [hker])).trans (by simp [evalAuxReplacementRow])

/-! ### 6. Common-denominator clearing (Lemma 4.6, p. 33) -/

/-- The common denominator `d_den = (R - 1)! Q!` of Lemma 4.6 (p. 33). -/
def commonDenom (Q R : ℕ) : ℕ :=
  (R - 1).factorial * Q.factorial

theorem commonDenom_pos (Q R : ℕ) : 0 < commonDenom Q R :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- The scaled integer polynomial `Q! φ_{u,y}(T) ∈ ℤ[X]` (Lemma 4.6, p. 33). -/
noncomputable def mismatchAnnihilatorScaledInt {Q r : ℕ} (u y : AuxLabel Q r) : ℤ[X] :=
  C (∏ s ∈ (mismatchSet u y)ᶜ, ((s.val : ℤ) + 1)) *
    ∏ s ∈ mismatchSet u y, (C ((s.val : ℤ) + 1) - X)

/-- The scaled integer replacement row `d_den P⃗_u(T)` (Lemma 4.6, p. 33). -/
noncomputable def auxReplacementRowScaledInt (Q r A₀ R : ℕ) (u y : AuxLabel Q r) : ℤ[X] :=
  C ((Q.factorial : ℤ) * ((if u = y then ((R - 1).factorial : ℤ) else 0) -
      M0ScaledInt Q r A₀ R u y)) +
    C (M0ScaledInt Q r A₀ R u y) * mismatchAnnihilatorScaledInt u y

theorem map_mismatchAnnihilatorScaledInt {Q r : ℕ} (u y : AuxLabel Q r) :
    (mismatchAnnihilatorScaledInt u y).map (Int.castRingHom ℚ) =
      (Q.factorial : ℚ) • mismatchAnnihilator u y := by
  have hfac : ∀ s ∈ mismatchSet u y,
      Polynomial.map (Int.castRingHom ℚ) (C ((s.val : ℤ) + 1) - X) =
        C ((s.val : ℚ) + 1) * (1 - C (nodePoint s)⁻¹ * X) := fun s _ => by
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, eq_intCast]
    push_cast
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul,
      show ((s.val : ℚ) + 1) * (nodePoint s)⁻¹ = 1 from mul_inv_cancel₀ (nodePoint_ne_zero s),
      C_1, one_mul]
  have hcompl : (∏ s ∈ (mismatchSet u y)ᶜ, ((s.val : ℚ) + 1)) *
      (∏ s ∈ mismatchSet u y, ((s.val : ℚ) + 1)) = (Q.factorial : ℚ) := by
    rw [prod_compl_mul_prod]
    exact_mod_cast (Fin.prod_univ_eq_prod_range (· + 1) Q).trans (prod_range_add_one_eq_factorial Q)
  rw [mismatchAnnihilatorScaledInt, mismatchAnnihilator, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod, eq_intCast, prod_congr rfl hfac, prod_mul_distrib, ← map_prod C,
    ← mul_assoc, ← C_mul]
  push_cast
  rw [hcompl, Algebra.smul_def, algebraMap_eq]

theorem map_M0ScaledInt (Q r A₀ R : ℕ) :
    (M0ScaledInt Q r A₀ R).map (Int.cast : ℤ → ℚ) =
      ((R - 1).factorial : ℚ) • M0 Q r A₀ R := by
  ext u y
  simp only [M0, M0ScaledInt, Matrix.map_apply, Matrix.smul_apply, fullSwapMatrix_mul_apply,
    Matrix.sum_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hmul : (((R - 1).factorial / j.factorial : ℕ) : ℚ) * j.factorial = (R - 1).factorial := by
    exact_mod_cast Nat.div_mul_cancel
      (Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt (mem_range.1 hj)))
  rw [Int.cast_natCast, ← hmul, mul_assoc, mul_inv_cancel_left₀ (by positivity)]

/-- **Lemma 4.6 (Common-denominator clearing, p. 33)**: multiplying `auxReplacementRow Q r A₀ R u y`
by `commonDenom Q R = (R - 1)! Q!` gives the integer polynomial
`auxReplacementRowScaledInt Q r A₀ R u y`. -/
theorem map_auxReplacementRowScaledInt (Q r A₀ R : ℕ) (u y : AuxLabel Q r) :
    (auxReplacementRowScaledInt Q r A₀ R u y).map (Int.castRingHom ℚ) =
      (commonDenom Q R : ℚ) • auxReplacementRow Q r A₀ R u y := by
  have hM0 : (M0ScaledInt Q r A₀ R u y : ℚ) = ((R - 1).factorial : ℚ) * M0 Q r A₀ R u y := by
    simpa [Matrix.map_apply, Matrix.smul_apply] using
      congrFun (congrFun (map_M0ScaledInt Q r A₀ R) u) y
  rw [auxReplacementRowScaledInt, auxReplacementRow, commonDenom, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, eq_intCast, eq_intCast,
    map_mismatchAnnihilatorScaledInt, smul_add, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def, algebraMap_eq]
  congr 1
  · rw [← C_mul]
    congr 1
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_natCast,
      Int.cast_zero, hM0, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> ring
  · rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
    congr 2
    simp only [Nat.cast_mul, hM0]
    ring

end Cslib.LinearAlgebra
