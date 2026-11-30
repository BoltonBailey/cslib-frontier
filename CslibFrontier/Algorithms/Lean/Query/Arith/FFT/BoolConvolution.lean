/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Complex
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Linear Vector Convolution via FFT and Algebraic Reduction of Boolean Convolution

Defines polymorphic linear vector convolution `arithConv` (`(p ⋆ q)_k = ∑_{l + m = k} p_l * q_m`
for `0 ≤ k < 2n - 1`) and implements it in the arithmetic query model `FreeM (ArithQuery α)` via
zero-padded `Cslib.Query.fftMul` (`arithConvViaFFT`). Because `arithConvViaFFT` is polymorphic over
`{α : Type} [Zero α] [One α]`, padding and output extraction can only index and place `0` or `1`;
every ring addition, subtraction, and multiplication is charged as an `ArithQuery α` operation.

Separately, this module formalizes the pure algebraic step of
[Fischer and Paterson, §6, p. 16][FischerPaterson1974]: Boolean OR-AND vector convolution
`c_k = ⋁_{l + m = k} (a_l ∧ b_m)` (`boolConv`) is recovered from linear convolution of `{0, 1}`
indicator vectors over any characteristic-zero semiring by testing whether coordinate `k` is nonzero
(`arithConv_boolIndicator`, `arithConv_bool_ne_zero_iff`, `boolConv_eq_decide_arithConv_ne_zero`).

Note on cost model: `countQueries_arithConvViaFFT_le` counts `ArithQuery α` ring operations for
`arithConvViaFFT` only. Zero testing is not an operation of `ArithQuery α`, and Fischer and
Paterson's multi-tape Turing-machine bit-complexity reduction for Boolean convolution is not
formalized here; no `ArithQuery` program or running-time bound is claimed for `boolConv`.

## Main definitions

* `Cslib.Query.arithConv`: linear convolution of `p, q : Fin n → α` over `[Semiring α]`.
* `Cslib.Query.boolConv`: linear Boolean OR-AND convolution of `a, b : Fin n → Bool`.
* `Cslib.Query.fftConvExp`: exponent `k` with `2 * n - 1 ≤ 2 ^ (k + 1) ≤ 4 * n` for `0 < n`.
* `Cslib.Query.arithConvViaFFT`: polymorphic `FreeM (ArithQuery α)` program computing `arithConv`.

## Main results

* `Cslib.Query.eval_arithConvViaFFT`, `Cslib.Query.eval_arithConvViaFFT_complex`: exactness of
  `arithConvViaFFT` under `ArithQuery.honest` over `[CommRing α]` and its specialization to `ℂ`.
* `Cslib.Query.countQueries_arithConvViaFFT_le`: bound `≤ 28 * n * (Nat.log 2 n + 2)` on
  `ArithQuery α` operations under every oracle for `0 < n`.
* `Cslib.Query.arithConv_boolIndicator`, `Cslib.Query.arithConv_bool_ne_zero_iff`,
  `Cslib.Query.boolConv_eq_decide_arithConv_ne_zero`: algebraic pair-counting identity and nonzero
  characterization reducing `boolConv` to linear convolution on `{0, 1}` indicators.

## References

* [M. J. Fischer and M. S. Paterson, *String-Matching and Other Products*,
  §6, p. 16][FischerPaterson1974]
-/

public section

namespace Cslib.Query

open Cslib Cslib.FreeM Cslib.Query Polynomial

/-- Valid index set `{l : Fin n | l ≤ k ∧ k - l < n}` for coordinate `k` of `n`-dimensional
linear convolution. -/
@[expose] def convIndexSet (n : ℕ) (k : Fin (2 * n - 1)) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n => l.val ≤ k.val ∧ k.val - l.val < n

theorem mem_convIndexSet_iff {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} :
    l ∈ convIndexSet n k ↔ l.val ≤ k.val ∧ k.val - l.val < n := by
  simp [convIndexSet]

/-- Mate index `k - l : Fin n` for `l ∈ convIndexSet n k`. -/
@[expose] def convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n}
    (hl : l ∈ convIndexSet n k) : Fin n :=
  ⟨k.val - l.val, (mem_convIndexSet_iff.mp hl).2⟩

/-- Linear convolution `(p ⋆ q)_k = ∑_{l + m = k} p_l * q_m` of two `n`-dimensional vectors over a
semiring `α`. -/
@[expose] def arithConv {α : Type*} [Semiring α] {n : ℕ} (p q : Fin n → α)
    (k : Fin (2 * n - 1)) : α :=
  ∑ l : Fin n,
    if h : l.val ≤ k.val ∧ k.val - l.val < n then p l * q ⟨k.val - l.val, h.right⟩ else 0

/-- Linear Boolean OR-AND vector convolution of two `n`-dimensional Boolean vectors. -/
@[expose] def boolConv {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) : Bool :=
  decide (∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true)

theorem boolConv_eq_true_iff {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    boolConv a b k = true ↔
      ∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true := by
  simp [boolConv]

/-- Exponent `k` such that `2 * n - 1 ≤ 2 ^ (k + 1) ≤ 4 * n` for `0 < n`. -/
@[expose] def fftConvExp (n : ℕ) : ℕ :=
  Nat.clog 2 (2 * n - 1) - 1

theorem two_pow_fftConvExp_ge {n : ℕ} (hn : 0 < n) : 2 * n - 1 ≤ 2 ^ (fftConvExp n + 1) := by
  dsimp only [fftConvExp]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hclog : 1 ≤ Nat.clog 2 (2 * n - 1) := Nat.clog_pos one_lt_two (by omega)
    rw [Nat.sub_add_cancel hclog]
    exact Nat.le_pow_clog one_lt_two _

theorem two_pow_fftConvExp_le {n : ℕ} (hn : 0 < n) : 2 ^ (fftConvExp n + 1) ≤ 4 * n := by
  dsimp only [fftConvExp]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hclog : 1 ≤ Nat.clog 2 (2 * n - 1) := Nat.clog_pos one_lt_two (by omega)
    rw [Nat.sub_add_cancel hclog]
    have hlt : 2 ^ (Nat.clog 2 (2 * n - 1) - 1) < 2 * n - 1 := by
      by_contra hge
      push Not at hge
      have hle := Nat.clog_le_of_le_pow hge
      omega
    have hmul : 2 ^ Nat.clog 2 (2 * n - 1) = 2 * 2 ^ (Nat.clog 2 (2 * n - 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hclog, pow_succ']
    omega

/-- Linear convolution of `n`-dimensional vectors in `FreeM (ArithQuery α)` via zero-padded
`Cslib.Query.fftMul` of length `2 ^ (fftConvExp n + 1)`. -/
@[expose] def arithConvViaFFT {α : Type} [Zero α] [One α] (n : ℕ) (ω nInv : α)
    (p q : Fin n → α) : FreeM (ArithQuery α) (Fin (2 * n - 1) → α) := do
  let k := fftConvExp n
  let res ← fftMul k ω nInv (zeroPad (2 ^ (k + 1)) p) (zeroPad (2 ^ (k + 1)) q)
  return fun i =>
    res ⟨i.val, lt_of_lt_of_le i.isLt (two_pow_fftConvExp_ge (by have := i.isLt; omega))⟩

/-- **Exact correctness of `arithConvViaFFT`**: over any commutative ring `α`, when
`ω ^ 2 ^ fftConvExp n = -1` and `nInv * 2 ^ (fftConvExp n + 1) = 1`, `arithConvViaFFT` computes
`arithConv p q` under `ArithQuery.honest`. -/
theorem eval_arithConvViaFFT {α : Type} [CommRing α] {n : ℕ} {ω nInv : α}
    (hω : ω ^ 2 ^ fftConvExp n = -1) (hnInv : nInv * 2 ^ (fftConvExp n + 1) = 1)
    (p q : Fin n → α) :
    (arithConvViaFFT n ω nInv p q).eval ArithQuery.honest = arithConv p q := by
  classical
  funext i
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hdeg : (Polynomial.ofFn n p).natDegree + (Polynomial.ofFn n q).natDegree <
      2 ^ (fftConvExp n + 1) := by
    have h1 := Polynomial.ofFn_natDegree_lt hn p
    have h2 := Polynomial.ofFn_natDegree_lt hn q
    have hN := two_pow_fftConvExp_ge hn
    omega
  have hpad : ∀ (r : Fin n → α),
      zeroPad (2 ^ (fftConvExp n + 1)) r =
        fun j : Fin (2 ^ (fftConvExp n + 1)) => (Polynomial.ofFn n r).coeff j.val := by
    intro r
    funext j
    by_cases hj : j.val < n
    · simp [zeroPad, hj, Polynomial.ofFn_coeff_eq_val_of_lt]
    · simp [zeroPad, hj, Polynomial.ofFn_coeff_eq_zero_of_ge r (Nat.le_of_not_lt hj)]
  simp only [arithConvViaFFT, FreeM.eval_bind, FreeM.eval_pure, hpad,
    eval_fftMul_coeff hω hnInv hdeg]
  simp only [Polynomial.ofFn_eq_sum_monomial p, Finset.sum_mul, Polynomial.finsetSum_coeff,
    ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', arithConv]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hle : l.val ≤ i.val
  · by_cases hsub : i.val - l.val < n
    · simp [hle, hsub, Polynomial.ofFn_coeff_eq_val_of_lt]
    · simp [hle, hsub, Polynomial.ofFn_coeff_eq_zero_of_ge q (Nat.le_of_not_lt hsub)]
  · simp [hle]

/-- Complex instantiation of `eval_arithConvViaFFT` at `ω = complexRootPowTwo (fftConvExp n)` and
`nInv = (2 ^ (fftConvExp n + 1))⁻¹`. -/
theorem eval_arithConvViaFFT_complex {n : ℕ} (p q : Fin n → ℂ) :
    (arithConvViaFFT n (complexRootPowTwo (fftConvExp n))
      ((2 : ℂ) ^ (fftConvExp n + 1))⁻¹ p q).eval ArithQuery.honest = arithConv p q :=
  eval_arithConvViaFFT (complexRootPowTwo_pow_eq_neg_one (fftConvExp n))
    (inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)) p q

/-- `arithConvViaFFT` makes at most `28 * n * (Nat.log 2 n + 2)` `ArithQuery α` operations under
every oracle for `0 < n`. -/
theorem countQueries_arithConvViaFFT_le {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → ArithQuery α ι → ι) {n : ℕ} (hn : 0 < n)
    (ω nInv : α) (p q : Fin n → α) :
    (arithConvViaFFT n ω nInv p q).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  simp only [arithConvViaFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  exact countQueries_fftMul_le_of_le_four_mul oracle hn (two_pow_fftConvExp_le hn) _ _ _ _

/-- Exact pair-counting identity: over any semiring `α`, coordinate `k` of the linear convolution
of the `{0, 1}` indicator vectors of `a` and `b` equals the cast of the number of contributing
index pairs `(l, k - l)`. -/
theorem arithConv_boolIndicator {α : Type*} [Semiring α] {n : ℕ}
    (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    arithConv (fun l => if a l then (1 : α) else 0)
      (fun l => if b l then (1 : α) else 0) k =
      ((Finset.univ.filter fun l : Fin n =>
        ∃ hl : l ∈ convIndexSet n k, a l = true ∧ b (convMate hl) = true).card : α) := by
  rw [arithConv, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.val ≤ k.val ∧ k.val - l.val < n
  · have hmem : l ∈ convIndexSet n k := mem_convIndexSet_iff.mpr hl
    have hbeq : b ⟨k.val - l.val, hl.2⟩ = b (convMate hmem) := rfl
    by_cases hal : a l = true
    · by_cases hbl : b (convMate hmem) = true
      · simp [hl, hbeq, hal, hbl, hmem]
      · have hbf : b (convMate hmem) = false := Bool.eq_false_iff.mpr hbl
        simp [hl, hbeq, hal, hbf]
    · have haf : a l = false := Bool.eq_false_iff.mpr hal
      simp [hl, haf]
  · have hnot : l ∉ convIndexSet n k := fun hm => hl (mem_convIndexSet_iff.mp hm)
    simp [hl, hnot]

/-- Algebraic step of [Fischer and Paterson, §6, p. 16][FischerPaterson1974] (not their
Turing-machine bit-complexity theorem): over any characteristic-zero semiring `α`, coordinate `k`
of the linear convolution of the `{0, 1}` indicator vectors of `a` and `b` is nonzero if and only
if `boolConv a b k = true`. -/
theorem arithConv_bool_ne_zero_iff {α : Type*} [Semiring α] [CharZero α] {n : ℕ}
    (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    arithConv (fun l => if a l then (1 : α) else 0)
      (fun l => if b l then (1 : α) else 0) k ≠ 0 ↔
      boolConv a b k = true := by
  rw [arithConv_boolIndicator, Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff, boolConv_eq_true_iff]
  simp only [Finset.mem_univ, true_and]

/-- Integer form of the algebraic step of [Fischer and Paterson, §6, p. 16][FischerPaterson1974]
(a pure mathematical identity, not an `ArithQuery` program or running-time bound): Boolean OR-AND
convolution equals the nonzero test on integer linear convolution of `{0, 1}` indicator vectors. -/
theorem boolConv_eq_decide_arithConv_ne_zero {n : ℕ}
    (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    boolConv a b k =
      decide (arithConv (fun l => if a l then (1 : ℤ) else 0)
        (fun l => if b l then (1 : ℤ) else 0) k ≠ 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, arithConv_bool_ne_zero_iff]

end Cslib.Query
