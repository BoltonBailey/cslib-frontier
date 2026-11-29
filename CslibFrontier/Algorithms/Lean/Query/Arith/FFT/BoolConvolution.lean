/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Complex
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Integer and Boolean Vector Convolution via FFT in the Arithmetic Query Model

Following [Fischer and Paterson, §6, p. 16][FischerPaterson1974], Boolean vector convolution
`c_k = ⋁_{l + m = k} (a_l ∧ b_m)` reduces to linear integer convolution
`(p ⋆ q)_k = ∑_{l + m = k} p_l q_m` (`0 ≤ k < 2n - 1`) followed by a nonzero test. Here we
implement the integer convolution over `ℂ` via `Cslib.Query.fftMul` of length
`N = 2 ^ (k + 1) ≥ 2n - 1` (`N ≤ 4n`) using `Cslib.Query.eval_fftMul_coeff` and establish the
exact `ArithQuery ℂ` oracle-operation bound.

Note on cost model: `countQueries_arithConvViaFFT_le` and `countQueries_boolConvViaFFT_le` count
`ArithQuery ℂ` oracle operations only; the exact complex zero test `decide (res i ≠ 0)` in `pure`,
as well as preprocessing and bit costs, are outside that count.

## Main definitions

* `Cslib.Query.intArithConv`: linear arithmetic convolution of `p, q : Fin n → ℤ`.
* `Cslib.Query.boolConv`: linear Boolean vector convolution of `a, b : Fin n → Bool`.
* `Cslib.Query.arithConvViaFFT`: `FreeM (ArithQuery ℂ)` algorithm computing `intArithConv`.
* `Cslib.Query.boolConvViaFFT`: `FreeM (ArithQuery ℂ)` algorithm computing `boolConv`.

## Main results


* `Cslib.Query.eval_arithConvViaFFT`, `Cslib.Query.countQueries_arithConvViaFFT_le`:
  exactness and `28 * n * (Nat.log 2 n + 2)` query bound for integer arithmetic convolution.
* `Cslib.Query.eval_boolConvViaFFT`, `Cslib.Query.countQueries_boolConvViaFFT_le`:
  exactness and `28 * n * (Nat.log 2 n + 2)` query bound for Boolean vector convolution.

## References

* [M. J. Fischer and M. S. Paterson, *String-Matching and Other Products*,
  §6, p. 16][FischerPaterson1974]
-/

public section

namespace Cslib.Query

open Cslib Cslib.FreeM Cslib.Query Polynomial

/-- Valid index set `{l : Fin n | l ≤ k ∧ k - l < n}` for coordinate `k` of `n`-dimensional
linear convolution. -/
def convIndexSet (n : ℕ) (k : Fin (2 * n - 1)) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n => l.val ≤ k.val ∧ k.val - l.val < n

theorem mem_convIndexSet_iff {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} :
    l ∈ convIndexSet n k ↔ l.val ≤ k.val ∧ k.val - l.val < n := by
  simp [convIndexSet]

/-- Mate index `k - l : Fin n` for `l ∈ convIndexSet n k`. -/
def convMate {n : ℕ} {k : Fin (2 * n - 1)} {l : Fin n} (hl : l ∈ convIndexSet n k) : Fin n :=
  ⟨k.val - l.val, (mem_convIndexSet_iff.mp hl).2⟩

/-- Linear arithmetic convolution of two `n`-dimensional integer vectors. -/
def intArithConv {n : ℕ} (p q : Fin n → ℤ) (k : Fin (2 * n - 1)) : ℤ :=
  ∑ l : Fin n, if h : l.val ≤ k.val ∧ k.val - l.val < n then p l * q ⟨k.val - l.val, h.right⟩ else 0

/-- Linear Boolean vector convolution of two `n`-dimensional Boolean vectors. -/
def boolConv {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) : Bool :=
  decide (∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true)

theorem boolConv_eq_true_iff {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    boolConv a b k = true ↔
      ∃ (l : Fin n) (hl : l ∈ convIndexSet n k), a l = true ∧ b (convMate hl) = true := by
  simp [boolConv]

/-- Exponent `k` such that `2 * n - 1 ≤ 2 ^ (k + 1) ≤ 4 * n` for `0 < n`. -/
def fftConvExp (n : ℕ) : ℕ :=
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

/-- Linear arithmetic convolution of `n`-dimensional integer vectors via `Cslib.Query.fftMul`. -/
noncomputable def arithConvViaFFT (n : ℕ) (p q : Fin n → ℤ) :
    FreeM (ArithQuery ℂ) (Fin (2 * n - 1) → ℂ) := do
  let k := fftConvExp n
  let res ← fftMul k (complexRootPowTwo k) ((2 ^ (k + 1) : ℂ)⁻¹)
    (zeroPad (2 ^ (k + 1)) fun l => (p l : ℂ))
    (zeroPad (2 ^ (k + 1)) fun l => (q l : ℂ))
  pure fun i => if h : i.val < 2 ^ (k + 1) then res ⟨i.val, h⟩ else 0

private noncomputable def finPoly {n : ℕ} (p : Fin n → ℤ) : Polynomial ℂ :=
  ∑ l : Fin n, Polynomial.monomial l.val (p l : ℂ)

private theorem coeff_finPoly {n : ℕ} (p : Fin n → ℤ) (m : ℕ) :
    (finPoly p).coeff m = if h : m < n then (p ⟨m, h⟩ : ℂ) else 0 := by
  have hsum : (finPoly p).coeff m = ∑ l : Fin n, (Polynomial.monomial l.val (p l : ℂ)).coeff m :=
    map_sum (Polynomial.lcoeff ℂ m) _ _
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro l _ hl
      have : l.val ≠ m := fun heq => hl (Fin.ext heq)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun l _ => ?_
    have : l.val ≠ m := fun heq => h (heq ▸ l.isLt)
    simp [this]

private theorem natDegree_finPoly_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℤ) :
    (finPoly p).natDegree ≤ n - 1 :=
  Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun l _ =>
    (Polynomial.natDegree_monomial_le _).trans (by omega)

/-- `arithConvViaFFT` computes `intArithConv` under `ArithQuery.honest`. -/
theorem eval_arithConvViaFFT {n : ℕ} (p q : Fin n → ℤ) (i : Fin (2 * n - 1)) :
    (arithConvViaFFT n p q).eval ArithQuery.honest i = (intArithConv p q i : ℂ) := by
  have hn : 0 < n := by have := i.isLt; omega
  have hi : i.val < 2 ^ (fftConvExp n + 1) := lt_of_lt_of_le i.isLt (two_pow_fftConvExp_ge hn)
  have hinv : ((2 ^ (fftConvExp n + 1) : ℂ)⁻¹) * (2 ^ (fftConvExp n + 1) : ℂ) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hdeg : (finPoly p).natDegree + (finPoly q).natDegree < 2 ^ (fftConvExp n + 1) := by
    have h1 := natDegree_finPoly_le hn p
    have h2 := natDegree_finPoly_le hn q
    have hN := two_pow_fftConvExp_ge hn
    omega
  have hpad : ∀ (r : Fin n → ℤ),
      zeroPad (2 ^ (fftConvExp n + 1)) (fun l => (r l : ℂ)) =
        fun j : Fin (2 ^ (fftConvExp n + 1)) => (finPoly r).coeff j.val := by
    intro r
    funext j
    simp [zeroPad, coeff_finPoly]
  simp only [arithConvViaFFT, FreeM.eval_bind, FreeM.eval_pure, hpad,
    eval_fftMul_coeff (complexRootPowTwo_pow_eq_neg_one (fftConvExp n)) hinv hdeg,
    hi, ↓reduceDIte]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (finPoly p).coeff a * (finPoly q).coeff b) i.val]
  rw [intArithConv, Int.cast_sum]
  have hrange : ∑ l ∈ Finset.range (i.val + 1),
        (finPoly p).coeff l * (finPoly q).coeff (i.val - l) =
      ∑ l ∈ Finset.range (i.val + 1),
        if h : l < n ∧ i.val - l < n then
          (p ⟨l, h.left⟩ : ℂ) * (q ⟨i.val - l, h.right⟩ : ℂ)
        else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [coeff_finPoly]
    split_ifs <;> simp_all
  rw [hrange]
  have hfilt : ∑ l ∈ Finset.range (i.val + 1),
      (if h : l < n ∧ i.val - l < n then
        (p ⟨l, h.left⟩ : ℂ) * (q ⟨i.val - l, h.right⟩ : ℂ) else 0) =
      ∑ l ∈ (Finset.range (i.val + 1)).filter (fun l => l < n),
        if h : l < n ∧ i.val - l < n then
          (p ⟨l, h.left⟩ : ℂ) * (q ⟨i.val - l, h.right⟩ : ℂ)
        else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => by
      have hnl : ¬l < n := fun h => hl (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      simp [hnl]).symm
  rw [hfilt]
  symm
  have hfilt2 : ∑ l : Fin n,
      (if h : l.val ≤ i.val ∧ i.val - l.val < n then
        (p l : ℂ) * (q ⟨i.val - l.val, h.right⟩ : ℂ) else 0) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val ≤ i.val),
        if h : l.val ≤ i.val ∧ i.val - l.val < n then
          (p l : ℂ) * (q ⟨i.val - l.val, h.right⟩ : ℂ)
        else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => by
      have hnl : ¬l.val ≤ i.val := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hnl]).symm
  have hcast : ∀ l : Fin n,
      ((if h : l.val ≤ i.val ∧ i.val - l.val < n then
        p l * q ⟨i.val - l.val, h.right⟩ else 0 : ℤ) : ℂ) =
      if h : l.val ≤ i.val ∧ i.val - l.val < n then
        (p l : ℂ) * (q ⟨i.val - l.val, h.right⟩ : ℂ)
      else 0 := by
    intro l; split_ifs <;> simp
  simp_rw [hcast]
  rw [hfilt2]
  refine Finset.sum_bij (fun (l : Fin n) _ => l.val)
    (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hl).2; omega), l.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)⟩, rfl⟩)
    (fun l hl => by
      have hle : l.val ≤ i.val := (Finset.mem_filter.mp hl).2
      simp [hle, l.isLt])

/-- `arithConvViaFFT` makes at most `28 * n * (Nat.log 2 n + 2)` `ArithQuery ℂ` operations. -/
theorem countQueries_arithConvViaFFT_le (oracle : {ι : Type} → ArithQuery ℂ ι → ι)
    {n : ℕ} (hn : 0 < n) (p q : Fin n → ℤ) :
    (arithConvViaFFT n p q).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  simp only [arithConvViaFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  exact countQueries_fftMul_le_of_le_four_mul oracle hn (two_pow_fftConvExp_le hn) _ _ _ _

/-- Linear Boolean vector convolution reduced to `arithConvViaFFT` on `{0, 1}` vectors. -/
noncomputable def boolConvViaFFT (n : ℕ) (a b : Fin n → Bool) :
    FreeM (ArithQuery ℂ) (Fin (2 * n - 1) → Bool) := do
  let res ← arithConvViaFFT n (fun l => if a l then 1 else 0) (fun l => if b l then 1 else 0)
  pure fun i => decide (res i ≠ 0)

/-- `boolConvViaFFT` computes `boolConv` under `ArithQuery.honest`. -/
theorem eval_boolConvViaFFT {n : ℕ} (a b : Fin n → Bool) :
    (boolConvViaFFT n a b).eval ArithQuery.honest = boolConv a b := by
  classical
  funext i
  simp only [boolConvViaFFT, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_arithConvViaFFT]
  have hsum : intArithConv (fun l => if a l then (1 : ℤ) else 0)
      (fun l => if b l then (1 : ℤ) else 0) i =
      ((Finset.univ.filter fun l : Fin n =>
        ∃ hl : l ∈ convIndexSet n i, a l = true ∧ b (convMate hl) = true).card : ℤ) := by
    rw [intArithConv, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val ≤ i.val ∧ i.val - l.val < n
    · have hmem : l ∈ convIndexSet n i := mem_convIndexSet_iff.mpr hl
      have hbeq : b ⟨i.val - l.val, hl.2⟩ = b (convMate hmem) := rfl
      by_cases hal : a l = true
      · by_cases hbl : b (convMate hmem) = true
        · simp [hl, hbeq, hal, hbl, hmem]
        · have hbf : b (convMate hmem) = false := Bool.eq_false_iff.mpr hbl
          simp [hl, hbeq, hal, hbf]
      · have haf : a l = false := Bool.eq_false_iff.mpr hal
        simp [hl, haf]
    · have hnot : l ∉ convIndexSet n i := fun hm => hl (mem_convIndexSet_iff.mp hm)
      simp [hl, hnot]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hsum, Int.cast_natCast, Nat.cast_ne_zero,
    Finset.card_ne_zero, Finset.filter_nonempty_iff, boolConv_eq_true_iff]
  simp only [Finset.mem_univ, true_and]

/-- `boolConvViaFFT` makes at most `28 * n * (Nat.log 2 n + 2)` `ArithQuery ℂ` operations. -/
theorem countQueries_boolConvViaFFT_le (oracle : {ι : Type} → ArithQuery ℂ ι → ι)
    {n : ℕ} (hn : 0 < n) (a b : Fin n → Bool) :
    (boolConvViaFFT n a b).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  simp only [boolConvViaFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  exact countQueries_arithConvViaFFT_le oracle hn _ _

end Cslib.Query
