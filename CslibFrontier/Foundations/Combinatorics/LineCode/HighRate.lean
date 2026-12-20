/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.LineCode.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Embedding.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.ReducedMonomial
import CslibFrontier.Foundations.FieldTheory.Finite.UnitSum
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A high-rate line-parity code

Let `K` be a field of characteristic two with `q = 2 ^ (h * m)` elements and let `ℓ ≤ 2 ^ h`.
Write every exponent `e < q` with `m` digits in base `2 ^ h`, so that the exponents of a reduced
monomial `∏ i, X i ^ e i` on `K ^ ℓ` form a digit matrix `D : Fin m → Fin ℓ → Fin (2 ^ h)`. The
code is spanned by the monomials whose digit matrix has a zero column `D j = 0`: digit `j` of
every exponent is zero. There are `retainedDimension A m = A ^ m - (A - 1) ^ m` of them, where
`A = 2 ^ (h * ℓ)`, out of `q ^ ℓ = A ^ m` points; by `HighRate.retainedDimension_rate` the
fraction tends to one as `m` grows.

Each retained monomial sums to zero on every affine line (`HighRate.sum_prod_digits_eq_zero`).
Rotating every exponent cyclically by `j + 1` digits moves the zero digit to the top, so each
rotated exponent is below `2 ^ (h * (m - 1))`, and with `ℓ ≤ 2 ^ h` coordinates their total is
below `q - 1`; the Frobenius twist `HighRate.sum_prod_add_mul_pow_eq_zero` applies. Removing the
term at the point itself, its value is the sum over the punctured line, since `-1 = 1` in
characteristic two. The retained monomials are distinct and reduced, hence linearly independent
(`Cslib.ForMathlib.FiniteField.linearIndependent_prod_pow`), so they span a line code with that
many information symbols (`LineCode.exists_card_info_eq_of_linearIndependent`).

Every codeword restricts on each line to a function of degree at most `q - 2`, so these codes are
subcodes of the lifted Reed–Solomon codes of [GuoKoppartySudan2013]; this is not formalized here.
The information set and the extension are chosen noncomputably; no efficient procedure for
finding them is claimed.

## Main definitions

* `Cslib.LineCode.HighRate.retainedDimension`: the number `A ^ m - (A - 1) ^ m`.
* `Cslib.LineCode.HighRate.packingCopies`: the number of copies used to pack source bits.

## Main results

* `Cslib.LineCode.exists_card_info_eq_of_linearIndependent`: linearly independent functions with
  line parity span a line code with `Fintype.card ι` information symbols.
* `Cslib.LineCode.HighRate.card_exists_eq_retainedDimension`,
  `Cslib.LineCode.HighRate.retainedDimension_pos`,
  `Cslib.LineCode.HighRate.retainedDimension_rate`: dimension and denominator-free rate bound.
* `Cslib.LineCode.HighRate.sum_prod_add_mul_pow_eq_zero`: monomials with small rotated degree sum
  to zero on every affine line.
* `Cslib.LineCode.HighRate.sum_prod_digits_eq_zero`: line sums of the retained monomials vanish.
* `Cslib.LineCode.HighRate.exists_lineCode`: the high-rate line code.
* `Cslib.LineCode.HighRate.le_packingCopies_mul`,
  `Cslib.LineCode.HighRate.mul_packingCopies_mul_le`,
  `Cslib.LineCode.HighRate.nonempty_embedding_packingCopies`: packing source bits into copies.

## References

* [A. Guo, S. Kopparty, M. Sudan, *New affine-invariant codes from lifting*][GuoKoppartySudan2013]
* Adapted from MassProduction/HighRate/{Code,CodePacking,DigitMonomials,LineParity,Packing,
  PolynomialSupport,Rate,Residue,Systematic}.lean and MassProduction/LowDegree.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

public section

open Cslib.ForMathlib.FiniteField (linearIndependent_prod_pow sum_eval_eq_zero_of_natDegree_lt)

namespace Cslib.LineCode

open Finset

section Systematic

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ : ℕ}

/-- If `f : ι → (Fin ℓ → K) → K` is linearly independent and every `f i` has line parity, there
is a line code on `K ^ ℓ` with exactly `Fintype.card ι` information symbols. (The code built in
the proof is spanned by the `f i`; the statement records only its size.) -/
theorem exists_card_info_eq_of_linearIndependent {ι : Type*} [Fintype ι]
    (f : ι → (Fin ℓ → K) → K) (hf : LinearIndependent K f)
    (hsum : ∀ i u v, v ≠ 0 → ∑ c ∈ (univ : Finset K).erase 0, f i (u + c • v) = f i u) :
    ∃ C : LineCode K ℓ, C.info.card = Fintype.card ι := by
  classical
  let row : (Fin ℓ → K) → ι → K := fun x i => f i x
  have hrow : Submodule.span K (Set.range row) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr hf
  obtain ⟨S, -, -, hS, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K row) (Set.empty_subset Set.univ)
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun x : S => row x) := by
    rw [← hrow, ← Set.image_eq_range, ← Set.image_univ]
    exact Submodule.span_le.mpr hS
  -- The rows of the points of `S` form a basis `B`; a codeword is a functional applied to rows.
  let B := Module.Basis.mk hli hspan
  refine ⟨{ info := S.toFinset
            extend := fun data y => B.constr K (fun x => data x) (row y)
            extend_eq := fun data u hu => ?_
            sum_extend := fun data u v hv => ?_ }, ?_⟩
  · rw [← Module.Basis.mk_apply hli hspan ⟨u, Set.mem_toFinset.mp hu⟩, Module.Basis.constr_basis]
  · have hrow_sum : row u = ∑ c ∈ (univ : Finset K).erase 0, row (u + c • v) := by
      funext i
      rw [Finset.sum_apply]
      exact (hsum i u v hv).symm
    rw [hrow_sum, map_sum]
  · rw [Set.toFinset_card, ← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]

end Systematic

namespace HighRate

/-! ### Dimension and rate -/

/-- The number `A ^ m - (A - 1) ^ m` of words of length `m` over an alphabet of `A` letters that
contain a given letter. -/
@[expose] def retainedDimension (A m : ℕ) : ℕ :=
  A ^ m - (A - 1) ^ m

/-- Exactly `retainedDimension (Fintype.card α) m` words `w : Fin m → α` contain the letter
`a`. -/
theorem card_exists_eq_retainedDimension (α : Type*) [Fintype α] [DecidableEq α] (a : α)
    (m : ℕ) :
    Fintype.card {w : Fin m → α // ∃ j, w j = a} = retainedDimension (Fintype.card α) m := by
  have hcompl := Fintype.card_subtype_compl fun w : Fin m → α => ∃ j, w j = a
  have havoid : Fintype.card {w : Fin m → α // ¬∃ j, w j = a} = (Fintype.card α - 1) ^ m := by
    simp only [not_exists]
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ b => ¬b = a)), Fintype.card_pi,
      prod_const, card_univ, Fintype.card_fin, Fintype.card_subtype_compl fun b : α => b = a,
      Fintype.card_subtype_eq]
  rw [havoid, Fintype.card_fun, Fintype.card_fin] at hcompl
  have hle : Fintype.card {w : Fin m → α // ∃ j, w j = a} ≤ Fintype.card α ^ m := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_subtype_le fun w : Fin m → α => ∃ j, w j = a
  rw [retainedDimension]
  omega

/-- The dimension `retainedDimension A m` is positive when `0 < A` and `0 < m`. -/
theorem retainedDimension_pos {A m : ℕ} (hA : 0 < A) (hm : 0 < m) : 0 < retainedDimension A m :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.sub_lt hA one_pos) hm.ne')

/-- **Rate bound.** If `0 < m` and `P * (A - 1) ≤ m`, then `retainedDimension A m` is at least a
`P / (P + 1)` fraction of `A ^ m`: `P * A ^ m ≤ (P + 1) * retainedDimension A m`. -/
theorem retainedDimension_rate (A m P : ℕ) (hm : 0 < m) (hmP : P * (A - 1) ≤ m) :
    P * A ^ m ≤ (P + 1) * retainedDimension A m := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp [zero_pow hm.ne']
  have hle : (A - 1) ^ m ≤ A ^ m := Nat.pow_le_pow_left (Nat.sub_le A 1) m
  -- Bernoulli's inequality: `(A - 1) ^ m + m * (A - 1) ^ (m - 1) ≤ A ^ m`.
  have hbern := pow_add_mul_le_add_pow (a := A - 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) m
  rw [mul_one, Nat.sub_add_cancel hA, Nat.cast_id] at hbern
  have hmiss : P * (A - 1) ^ m ≤ retainedDimension A m := by
    calc P * (A - 1) ^ m = P * (A - 1) * (A - 1) ^ (m - 1) := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ m * (A - 1) ^ (m - 1) := Nat.mul_le_mul_right _ hmP
      _ ≤ retainedDimension A m := by
          rw [retainedDimension]
          omega
  calc P * A ^ m = P * retainedDimension A m + P * (A - 1) ^ m := by
        rw [← mul_add, retainedDimension, Nat.sub_add_cancel hle]
    _ ≤ P * retainedDimension A m + retainedDimension A m := Nat.add_le_add_left hmiss _
    _ = (P + 1) * retainedDimension A m := by ring

/-! ### Monomials on affine lines -/

section Monomial

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **Frobenius twist.** Let `K` have `2 ^ (r + s)` elements. If the exponents `e i`, rotated by
`s` binary digits, have total `∑ i, (2 ^ r * (e i % 2 ^ s) + e i / 2 ^ s)` below
`Fintype.card K - 1`, then the values of the monomial `∏ i, X i ^ e i` on the affine line
`x ↦ u + x • v` sum to zero. -/
theorem sum_prod_add_mul_pow_eq_zero [CharP K 2] {ι : Type*} [Fintype ι] {r s : ℕ}
    (hK : Fintype.card K = 2 ^ (r + s)) (u v : ι → K) (e : ι → ℕ)
    (he : ∑ i, (2 ^ r * (e i % 2 ^ s) + e i / 2 ^ s) < Fintype.card K - 1) :
    ∑ x : K, ∏ i, (u i + x * v i) ^ e i = 0 := by
  -- Substitute `x = y ^ 2 ^ r`, a bijection with inverse `x ↦ x ^ 2 ^ s`.
  have hbij : Function.Bijective fun y : K => y ^ 2 ^ r := by
    refine Finite.injective_iff_bijective.mp
      (Function.LeftInverse.injective (g := fun y : K => y ^ 2 ^ s) fun y => ?_)
    change (y ^ 2 ^ r) ^ 2 ^ s = y
    rw [← pow_mul, ← pow_add, ← hK, FiniteField.pow_card]
  let P : K[X] := ∏ i, (C (u i) + C (v i) * X ^ 2 ^ r) ^ (e i % 2 ^ s) *
    (C (u i ^ 2 ^ s) + C (v i ^ 2 ^ s) * X) ^ (e i / 2 ^ s)
  have hP (y : K) : ∏ i, (u i + y ^ 2 ^ r * v i) ^ e i = P.eval y := by
    simp only [P, eval_prod, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [← Nat.mod_add_div (e i) (2 ^ s), pow_add, pow_mul, add_pow_char_pow,
      mul_pow, ← pow_mul, ← pow_add, ← hK, FiniteField.pow_card]
    ring
  have hdeg : P.natDegree ≤ ∑ i, (2 ^ r * (e i % 2 ^ s) + e i / 2 ^ s) := by
    nat_degree
    exact Finset.sum_le_sum fun _ _ => le_of_eq (by ring)
  rw [← hbij.sum_comp]
  simp only [hP]
  exact sum_eval_eq_zero_of_natDegree_lt (hdeg.trans_lt he)

end Monomial

/-! ### High-rate line code -/

section Code

variable {K : Type*} [Field K] [Fintype K] {ℓ : ℕ}

/-- Rotating an exponent `e < n ^ m` whose base-`n` digit `j` is zero by `j + 1` digits gives an
exponent below `n ^ (m - 1)`. -/
private theorem rotate_lt {n m j e : ℕ} (hj : j < m) (he : e < n ^ m)
    (hdigit : e / n ^ j % n = 0) :
    n ^ (m - (j + 1)) * (e % n ^ (j + 1)) + e / n ^ (j + 1) < n ^ (m - (j + 1)) * n ^ j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by
    simp [hn, zero_pow (by omega : m ≠ 0)] at he
  have hlow : e % n ^ (j + 1) < n ^ j := by
    rw [Nat.mod_pow_succ, hdigit, mul_zero, add_zero]
    exact Nat.mod_lt _ (by positivity)
  have hhigh : e / n ^ (j + 1) < n ^ (m - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]
    exact he
  calc _ < n ^ (m - (j + 1)) * (e % n ^ (j + 1)) + n ^ (m - (j + 1)) := by omega
    _ = n ^ (m - (j + 1)) * (e % n ^ (j + 1) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlow

/-- If the digit matrix `D` has a zero column `j` and `ℓ ≤ n`, with `2 ≤ n`, the exponents it
encodes, rotated by `j + 1` base-`n` digits, have total below `n ^ m - 1`. -/
private theorem sum_rotate_lt {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hℓ : ℓ ≤ n)
    (D : Fin m → Fin ℓ → Fin n) {j : Fin m} (hj : D j = 0) :
    ∑ i, (n ^ (m - (j + 1 : ℕ)) * ((finFunctionFinEquiv fun k => D k i : ℕ) % n ^ (j + 1 : ℕ)) +
      (finFunctionFinEquiv fun k => D k i : ℕ) / n ^ (j + 1 : ℕ)) < n ^ m - 1 := by
  set R := n ^ (m - (j + 1 : ℕ)) * n ^ (j : ℕ) with hR_def
  have hterm (i : Fin ℓ) : n ^ (m - (j + 1 : ℕ)) * ((finFunctionFinEquiv fun k => D k i : ℕ) %
      n ^ (j + 1 : ℕ)) + (finFunctionFinEquiv fun k => D k i : ℕ) / n ^ (j + 1 : ℕ) ≤ R - 1 := by
    refine Nat.le_sub_one_of_lt (rotate_lt j.isLt (finFunctionFinEquiv _).isLt ?_)
    rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply, hj]
    rfl
  have hR : n * R = n ^ m := by
    rw [hR_def, ← mul_assoc, ← pow_succ', ← pow_add]
    congr 1
    omega
  have hnR := Nat.le_mul_of_pos_right n (show 0 < R by positivity)
  calc _ ≤ ∑ _i : Fin ℓ, (R - 1) := Finset.sum_le_sum fun i _ => hterm i
    _ = ℓ * (R - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ n * (R - 1) := Nat.mul_le_mul_right _ hℓ
    _ < n ^ m - 1 := by
      rw [← hR, Nat.mul_sub_one]
      omega

/-- **Line parity of the retained monomials.** Let `K` be a field of characteristic two with
`2 ^ (h * m)` elements and `ℓ ≤ 2 ^ h`. If the digit matrix `D : Fin m → Fin ℓ → Fin (2 ^ h)` has
a zero column, the monomial with exponents `e i = ∑ k, D k i * (2 ^ h) ^ k` sums to zero on every
affine line `x ↦ u + x • v`. -/
theorem sum_prod_digits_eq_zero [CharP K 2] {h m : ℕ} (hℓ : ℓ ≤ 2 ^ h)
    (hK : Fintype.card K = 2 ^ (h * m)) (D : Fin m → Fin ℓ → Fin (2 ^ h)) {j : Fin m}
    (hj : D j = 0) (u v : Fin ℓ → K) :
    ∑ x : K, ∏ i, (u i + x * v i) ^ (finFunctionFinEquiv fun k => D k i : ℕ) = 0 := by
  have hh : h ≠ 0 := by
    rintro rfl
    have := Fintype.one_lt_card (α := K)
    rw [hK, zero_mul, pow_zero] at this
    exact lt_irrefl 1 this
  apply sum_prod_add_mul_pow_eq_zero (r := h * (m - (j + 1 : ℕ))) (s := h * (j + 1 : ℕ))
  · rw [hK, ← mul_add, Nat.sub_add_cancel j.isLt]
  · simpa only [hK, pow_mul] using sum_rotate_lt (Nat.le_self_pow hh 2) hℓ D hj

/-- **High-rate line code.** Let `K` be a field of characteristic two with `2 ^ (h * m)`
elements and `ℓ ≤ 2 ^ h`. There is a line code on `K ^ ℓ` with exactly
`retainedDimension (2 ^ (h * ℓ)) m = 2 ^ (h * ℓ * m) - (2 ^ (h * ℓ) - 1) ^ m` information
symbols, out of `Fintype.card K ^ ℓ = 2 ^ (h * ℓ * m)` points. -/
theorem exists_lineCode [DecidableEq K] [CharP K 2] (h m : ℕ) (hℓ : ℓ ≤ 2 ^ h)
    (hK : Fintype.card K = 2 ^ (h * m)) :
    ∃ C : LineCode K ℓ, C.info.card = retainedDimension (2 ^ (h * ℓ)) m := by
  classical
  -- The retained monomials, indexed by digit matrices with a zero column.
  let e : {D : Fin m → Fin ℓ → Fin (2 ^ h) // ∃ j, D j = 0} → Fin ℓ → ℕ :=
    fun D i => finFunctionFinEquiv fun k => D.val k i
  have he : Function.Injective e := fun D D' hD => Subtype.ext <| funext fun k => funext fun i =>
    congrFun (finFunctionFinEquiv.injective (Fin.ext (congrFun hD i))) k
  have hlt (D) (i) : e D i < Fintype.card K := by
    rw [hK, pow_mul]
    exact (finFunctionFinEquiv _).isLt
  obtain ⟨C, hC⟩ := exists_card_info_eq_of_linearIndependent
    (fun D (x : Fin ℓ → K) => ∏ i, x i ^ e D i) (linearIndependent_prod_pow e he hlt)
    fun D u v _ => by
      obtain ⟨j, hj⟩ := D.property
      have hline := sum_prod_digits_eq_zero hℓ hK D.val hj u v
      rw [← Finset.add_sum_erase _ _ (mem_univ 0), CharTwo.add_eq_zero] at hline
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at hline ⊢
      exact hline.symm
  refine ⟨C, hC.trans ?_⟩
  rw [card_exists_eq_retainedDimension, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    pow_mul]

end Code

/-! ### Packing source bits into copies of a code -/

/-- The number `S / (k * b) + 1` of copies of a code with `k` information symbols of `b` bits
used to store `S` source bits. -/
@[expose] def packingCopies (S k b : ℕ) : ℕ :=
  S / (k * b) + 1

/-- If `0 < k` and `0 < b`, then `packingCopies S k b` copies with `k` information symbols of `b`
bits hold `S` bits: `S ≤ packingCopies S k b * k * b`. -/
theorem le_packingCopies_mul (S k b : ℕ) (hk : 0 < k) (hb : 0 < b) :
    S ≤ packingCopies S k b * k * b := by
  rw [packingCopies, mul_assoc, add_mul, one_mul]
  exact (Nat.lt_div_mul_add (Nat.mul_pos hk hb)).le

/-- **Storage bound.** If a code with `k` information symbols has `N` symbols with
`P * N ≤ (P + 1) * k`, then `packingCopies S k b` copies of it, with `b` bits per symbol, occupy
`packingCopies S k b * N * b` bits, and
`P * (packingCopies S k b * N * b) ≤ (P + 1) * S + P * (N * b)`: the storage exceeds `(P + 1) / P`
times the `S` source bits by at most one copy. -/
theorem mul_packingCopies_mul_le (S k N b P : ℕ) (hrate : P * N ≤ (P + 1) * k) :
    P * (packingCopies S k b * N * b) ≤ (P + 1) * S + P * (N * b) := by
  calc P * (packingCopies S k b * N * b)
        = S / (k * b) * (P * N) * b + P * (N * b) := by rw [packingCopies]; ring
    _ ≤ S / (k * b) * ((P + 1) * k) * b + P * (N * b) := by gcongr
    _ = (P + 1) * (S / (k * b) * (k * b)) + P * (N * b) := by ring
    _ ≤ (P + 1) * S + P * (N * b) := by gcongr; exact Nat.div_mul_le_self S (k * b)

/-- If `I` is nonempty and `0 < b`, the `S` source bits embed into the bits of the information
symbols `I` of `packingCopies S (Fintype.card I) b` code copies. -/
theorem nonempty_embedding_packingCopies {I : Type*} [Fintype I] (S b : ℕ)
    (hI : 0 < Fintype.card I) (hb : 0 < b) :
    Nonempty (Fin S ↪ Fin (packingCopies S (Fintype.card I) b) × I × Fin b) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fin, Fintype.card_prod, mul_assoc] using
    le_packingCopies_mul S (Fintype.card I) b hI hb

end HighRate

end Cslib.LineCode
