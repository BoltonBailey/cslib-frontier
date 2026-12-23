/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.PositiveChar
import CslibFrontier.Tactic.SumRing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# DFT matrix rigidity pincer and `{-1, 0, 1}` rational cyclotomic descent

Purely algebraic formalization (without `Real` or `Complex`) of rank-`1` and all-rank rigidity
bounds for discrete Fourier transform matrices `Cslib.ForMathlib.Matrix.rootDFTMatrix`:

1. **Discrete Reiman pair counting and `C_6`-spike upper bound:** Every totally regular matrix
   obeys the convex-binomial and quadratic Reiman rank-`1` rigidity lower bounds, while every
   `rootDFTMatrix K n ζ` (`3 ≤ n`) obeys a universal rank-`1` upper bound strictly below
   `(n - 1) ^ 2`.
2. **Small exact rigidities and composite separations:** Exact all-field rank-`1` rigidities at
   `n ∈ {2, 3, 4, 5}`, strict sub-Reiman separation of composite `n ∈ {4, 6}` from all totally
   regular matrices, and Pillai periodic row-folding upper bounds for composite `a * b`.
3. **All-rank Shokrollahi–Spielman–Stemann lower bound and rational descent:** The all-rank
   convex-binomial rigidity lower bound for prime `rootDFTMatrix K p ζ` over characteristic zero
   descends via the cyclotomic power basis of `ℚ(ζ_p)` to the explicit parameter-free
   `{-1, 0, 1}` rational matrix `Cslib.ForMathlib.Matrix.cyclotomicPrimeDFTSquare ℚ p`.

## Main definitions

* `Cslib.ForMathlib.Matrix.balancedChooseSum`: convex minimum of `∑ i : Fin N, (c i).choose r` at
  fixed total `U`.
* `Cslib.ForMathlib.Matrix.sssChooseSum`: Shokrollahi–Spielman–Stemann convex-binomial sum for an
  `n × n` matrix
  with `s` modified entries at rank `r`.
* `Cslib.ForMathlib.Matrix.cyclotomicBasisCoeff`: `{-1, 0, 1}` coefficient of `ζ ^ e` in the power
  basis
  `1, ζ, …, ζ ^ (p - 2)` modulo `Φ_p`.
* `Cslib.ForMathlib.Matrix.cyclotomicPrimeDFT`: computable `{-1, 0, 1}` Galois power-basis expansion
  of prime
  `DFT_p`.
* `Cslib.ForMathlib.Matrix.cyclotomicPrimeDFTSquare`: square `((p - 1) * p) × ((p - 1) * p)`
  `{-1, 0, 1}` matrix
  tiling `p - 1` horizontal copies of `cyclotomicPrimeDFT`.

## Main results

* `Cslib.ForMathlib.Matrix.IsTotallyRegular.choose_two_sub_rigidity_one_le`: discrete Reiman
  rank-`1` lower bound
  for totally regular matrices.
* `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_le_spike`: universal `C_6`-spike rank-`1`
  upper bound for
  `rootDFTMatrix`.
* `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_two`,
  `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_three`,
  `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_five`,
  `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_four_lt_totallyRegular`,
  `Cslib.ForMathlib.Matrix.rigidity_one_rootDFTMatrix_six_lt_totallyRegular`: exact rank-`1`
  rigidities at
  `n ∈ {2, 3, 4, 5}` and strict sub-Reiman composite separation at `n ∈ {4, 6}`.
* `Cslib.ForMathlib.Matrix.rigidity_rootDFTMatrix_mul_le_pillai`: Pillai composite periodic
  row-folding bound.
* `Cslib.ForMathlib.Matrix.rootDFTMatrix_prime_choose_rigidity_lb`: all-rank
  Shokrollahi–Spielman–Stemann
  convex-binomial lower bound for prime `rootDFTMatrix`.
* `Cslib.ForMathlib.Matrix.cyclotomicPrimeDFTSquare_choose_rigidity_lb`: unconditional all-rank
  rigidity lower
  bound for `cyclotomicPrimeDFTSquare ℚ p`.

## Implementation notes

* The convex-binomial sums `Cslib.ForMathlib.Matrix.balancedChooseSum` and
  `Cslib.ForMathlib.Matrix.sssChooseSum` are `@[expose]`
  `abbrev`s so statements avoid inline `let` bindings while remaining definitionally identical to
  the expanded arithmetic expressions.
* Linear-rank (`r = Θ(p)`) Valiant rigidity for prime `DFT_p` remains open.

## References

* M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix rigidity*, Inform.
  Process. Lett. 64(6):283–285, 1997 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped BigOperators

/-- Minimum of `∑ i : Fin N, (c i).choose r` over `N` nonnegative integers summing to `U`,
attained by distributing `U` evenly between `U / N` and `U / N + 1`. -/
abbrev balancedChooseSum (N U r : ℕ) : ℕ :=
  (N - U % N) * (U / N).choose r + (U % N) * (U / N + 1).choose r

/-- Shokrollahi–Spielman–Stemann convex-binomial sum for an `n × n` matrix with `s` modified
entries at rank `r`: `(n - s % n) * C(n - s / n, r + 1) + (s % n) * C(n - s / n - 1, r + 1)`. -/
abbrev sssChooseSum (n s r : ℕ) : ℕ :=
  (n - s % n) * (n - s / n).choose (r + 1) + (s % n) * (n - s / n - 1).choose (r + 1)

section ReimanAndCounting

private theorem choose_succ_supporting_line (x q r : ℕ) :
    ((q.choose (r + 1) : ℕ) : ℤ) + ((x : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ) ≤
      ((x.choose (r + 1) : ℕ) : ℤ) := by
  have hbounds : ∀ a d : ℕ,
      (d : ℤ) * a.choose r ≤ ((a + d).choose (r + 1) : ℤ) - a.choose (r + 1) ∧
      ((a + d).choose (r + 1) : ℤ) - a.choose (r + 1) ≤ (d : ℤ) * (a + d).choose r := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Nat.choose_succ_succ (a + d) r]
      have hlo : (a.choose r : ℤ) ≤ ((a + d).choose r : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_add_right a d))
      have hhi : ((a + d).choose r : ℤ) ≤ ((a + d + 1).choose r : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_succ (a + d)))
      have hmul_hi := mul_le_mul_of_nonneg_left hhi (Int.natCast_nonneg d)
      push_cast
      exact ⟨by linarith only [ih.left, hlo], by linarith only [ih.right, hhi, hmul_hi]⟩
  rcases le_total q x with hqx | hxq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqx
    have h := (hbounds q d).left
    push_cast at h ⊢
    linarith only [h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxq
    have h := (hbounds x d).right
    push_cast at h ⊢
    linarith only [h]

private theorem convex_sum_choose_succ_lb {N : ℕ} (c : Fin N → ℕ) (r U : ℕ)
    (hU : ∑ i : Fin N, c i = U) :
    balancedChooseSum N U (r + 1) ≤ ∑ i : Fin N, (c i).choose (r + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hU0 : U = 0 := by simpa using hU.symm
    subst hU0
    simp [balancedChooseSum]
  · dsimp only [balancedChooseSum]
    set q := U / N
    have hrem_le : U % N ≤ N := (Nat.mod_lt U hNpos).le
    have hsum_z : ∑ i : Fin N,
        ((q.choose (r + 1) : ℤ) + ((c i : ℤ) - q) * q.choose r) ≤
        ∑ i : Fin N, ((c i).choose (r + 1) : ℤ) :=
      Finset.sum_le_sum fun i _ => choose_succ_supporting_line (c i) q r
    have hlhs : ∑ i : Fin N,
        ((q.choose (r + 1) : ℤ) + ((c i : ℤ) - q) * q.choose r) =
        (((N - U % N) * q.choose (r + 1) + U % N * (q + 1).choose (r + 1) : ℕ) : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, hU,
        Nat.choose_succ_succ q r, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub hrem_le]
      have hdiv_z : (N : ℤ) * q + (U % N : ℕ) = U := by exact_mod_cast Nat.div_add_mod U N
      linear_combination (q.choose r : ℤ) * hdiv_z.symm
    rw [hlhs, ← Nat.cast_sum] at hsum_z
    exact Int.ofNat_le.mp hsum_z

private theorem sum_clean_choose_le_of_isTotallyRegular {K : Type*} [Field K] [DecidableEq K]
    {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) (hB : B.rank ≤ r) :
    (∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1)) ≤
      r * n.choose (r + 1) := by
  classical
  -- Double-count `(i, J)` with `|J| = r + 1` where `A` and `B` agree on `{i} × J`.
  have hrow : ∀ i : Fin m,
      ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1) =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
          if ∀ j ∈ J, A i j = B i j then 1 else 0 := fun i => by
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext J
    simp [Finset.subset_iff, and_comm]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  -- Each `(r + 1)`-subset of columns agrees in at most `r` rows, else `B` has a nonsingular
  -- `(r + 1) × (r + 1)` submatrix contradicting `B.rank ≤ r`.
  have hcol_bound : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
      (∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0) ≤ r := by
    intro J hJ
    have hsum_card : (Finset.univ.filter fun i : Fin m => ∀ j ∈ J, A i j = B i j).card =
        ∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0 := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    rw [← hsum_card]
    by_contra hgt
    push Not at hgt
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hgt
    let eI : Fin (r + 1) ≃ {i : Fin m // i ∈ I} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI_card])
    let eJ : Fin (r + 1) ≃ {j : Fin n // j ∈ J} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).right])
    let f : Fin (r + 1) → Fin m := fun a => (eI a).val
    let g : Fin (r + 1) → Fin n := fun b => (eJ b).val
    have hsub_eq : B.submatrix f g = A.submatrix f g := Matrix.ext fun a b =>
      ((Finset.mem_filter.mp (hI_sub (eI a).property)).right (g b) (eJ b).property).symm
    have hdet : (B.submatrix f g).det ≠ 0 := hsub_eq ▸ hA (r + 1) f g
      (Subtype.val_injective.comp eI.injective) (Subtype.val_injective.comp eJ.injective)
    have hrk_eq := (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin (r + 1))
    have hrk_le := (Matrix.rank_submatrix_le_of_finite_width B f g).trans hB
    omega
  exact (Finset.sum_le_sum hcol_bound).trans_eq <| by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]

private theorem sum_clean_add_diffCount {α : Type*} [DecidableEq α] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) α) :
    (∑ i : Fin m, (Finset.univ.filter fun j : Fin n => A i j = B i j).card) + diffCount A B =
      m * n := by
  rw [diffCount_eq_sum, ← Finset.sum_add_distrib]
  simp only [ne_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, smul_eq_mul]

end ReimanAndCounting

section AllFieldRigidity

variable {K : Type*} [Field K]

/-- Discrete Reiman pair bound and quadratic rank-`1` rigidity bound for every totally regular
`m × n` matrix over any field `K`. -/
theorem IsTotallyRegular.choose_two_sub_rigidity_one_le {m n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    balancedChooseSum n (m * n - A.rigidity 1) 2 ≤ m.choose 2 ∧
      (m * n - A.rigidity 1) * (m * n - A.rigidity 1 - n) ≤ n * m * (m - 1) := by
  classical
  set u := m * n - A.rigidity 1
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq A 1
  have hBt_rank : Bᵀ.rank ≤ 1 := (Matrix.rank_transpose B).trans_le hBrank
  have hdiff_t : diffCount Aᵀ Bᵀ = A.rigidity 1 := by
    rw [← hBdiff, diffCount_eq_sum, diffCount_eq_sum]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  -- Apply discrete convexity to the column clean-entry counts of `A` vs `B`.
  let c : Fin n → ℕ := fun j => (Finset.univ.filter fun i : Fin m => Aᵀ j i = Bᵀ j i).card
  have hU_eq : ∑ j : Fin n, c j = u := by
    have hsum := sum_clean_add_diffCount Aᵀ Bᵀ
    rw [hdiff_t, mul_comm n m] at hsum
    dsimp only [u, c]
    omega
  have hreiman : balancedChooseSum n u 2 ≤ m.choose 2 :=
    (convex_sum_choose_succ_lb c 1 u hU_eq).trans
      ((sum_clean_choose_le_of_isTotallyRegular hA.transpose hBt_rank).trans_eq (one_mul _))
  refine ⟨hreiman, ?_⟩
  -- Deduce the quadratic inequality `u * (u - n) ≤ n * m * (m - 1)` from `2 * n * hreiman`.
  by_cases hun : u < n
  · rw [Nat.sub_eq_zero_of_le hun.le, mul_zero]
    exact Nat.zero_le _
  · push Not at hun
    have hmul : 2 * n * balancedChooseSum n u 2 ≤ n * m * (m - 1) := by
      refine (Nat.mul_le_mul_left (2 * n) hreiman).trans_eq ?_
      calc 2 * n * m.choose 2 = n * (2 * m.choose 2) := by ring
        _ = n * m * (m - 1) := by rw [Nat.two_mul_choose_two m, mul_assoc]
    dsimp only [balancedChooseSum] at hmul
    set q := u / n
    set rem := u % n
    have hq1 : 1 ≤ q := Nat.div_pos hun hn
    have hrem_le : rem ≤ n := (Nat.mod_lt u hn).le
    have hdiv : n * q + rem = u := Nat.div_add_mod u n
    have hlhs : u * (u - n) + rem * (n - rem) =
        2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) := by
      have h1 : 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) =
          n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
        calc 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2)
            = n * ((n - rem) * (2 * q.choose 2) + rem * (2 * (q + 1).choose 2)) := by ring
          _ = n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
              rw [Nat.two_mul_choose_two q, Nat.two_mul_choose_two (q + 1), Nat.add_sub_cancel]
      rw [h1]
      set q' := q - 1
      set r' := n - rem
      have hq_eq : q = q' + 1 := by omega
      have hn_eq : n = r' + rem := by omega
      have hu_eq : u = n * q + rem := hdiv.symm
      have hun_eq : u - n = n * q' + rem := by
        rw [hu_eq, hq_eq, mul_add_one]
        omega
      rw [hun_eq, hu_eq, hq_eq, hn_eq]
      ring
    omega

private theorem le_rigidity_one_of_reiman {n c : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyRegular)
    (hc : n * n * (n - 1) < (n * n - (c - 1)) * (n * n - (c - 1) - n)) :
    c ≤ A.rigidity 1 := by
  have hlb := (IsTotallyRegular.choose_two_sub_rigidity_one_le hn hA).right
  by_contra hlt
  have hle : n * n - (c - 1) ≤ n * n - A.rigidity 1 := by omega
  have hprod : (n * n - (c - 1)) * (n * n - (c - 1) - n) ≤
      (n * n - A.rigidity 1) * (n * n - A.rigidity 1 - n) :=
    Nat.mul_le_mul hle (by omega)
  omega

/-- Universal `C_6`-spike rank-`1` rigidity upper bound for `rootDFTMatrix K n ζ` for every `3 ≤ n`
(strictly below `(n - 1) ^ 2`). -/
theorem rigidity_one_rootDFTMatrix_le_spike {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) ∧
    (rootDFTMatrix K n ζ).rigidity 1 ≤ n ^ 2 - 3 * n + 3 := by
  classical
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  -- Construct the rank-1 spike approximation `B = u ⊗ v` with `u (n - 1) = ζ` and `u i = 1` else.
  let u : Fin n → K := fun i => if i.val = n - 1 then ζ else 1
  let v : Fin n → K := fun j =>
    if j.val = 0 ∨ 1 < Nat.gcd j.val n then 1 else ζ ^ ((n - 1) * j.val + (n - 1))
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := Matrix.rank_vecMulVec_le u v
  let A := rootDFTMatrix K n ζ
  -- Column `j = 0`: `A` and `B` agree on every row except `n - 1`.
  have hcol0 : n - 1 ≤
      (Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩).card := by
    have hsub : (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n)) ⊆
        Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩ := by
      intro i hi
      have hi_ne : i.val ≠ n - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [A, B, u, v, hi_ne, Matrix.vecMulVec_apply]
    simpa [Finset.card_erase_of_mem] using Finset.card_le_card hsub
  -- Column `j ≥ 1`: agree in at least `gcd(j, n)` rows when `gcd > 1`, or 2 rows when `gcd = 1`.
  have hcol_pos : ∀ j : Fin n, 1 ≤ j.val →
      max 2 (Nat.gcd j.val n) ≤ (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    intro j hj1
    have hj0 : j.val ≠ 0 := by omega
    by_cases hgcd : 1 < Nat.gcd j.val n
    · -- Non-coprime column: all `d = gcd(j, n)` multiples of `t = n / d` satisfy `ζ ^ (i * j) = 1`.
      let d := Nat.gcd j.val n
      rw [Nat.max_eq_right (by omega : 2 ≤ d)]
      let t := n / d
      have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right j.val n
      have hd_dvd_j : d ∣ j.val := Nat.gcd_dvd_left j.val n
      have hdt : d * t = n := Nat.mul_div_cancel' hd_dvd_n
      have hd_lt : d < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd_j) j.isLt
      have ht2 : 2 ≤ t := Nat.lt_of_mul_lt_mul_left <| by
        rw [mul_one, hdt]
        exact hd_lt
      have hs_bound : ∀ s : Fin d, s.val * t < n - 1 := fun s => by
        have hle : (s.val + 1) * t ≤ d * t := Nat.mul_le_mul_right t s.isLt
        rw [add_mul, one_mul, hdt] at hle
        omega
      let embd : Fin d → Fin n := fun s => ⟨s.val * t, (hs_bound s).trans_le (Nat.sub_le n 1)⟩
      have hsub : Finset.univ.image embd ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        intro i hi
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
        have hst_ne : s.val * t ≠ n - 1 := ne_of_lt (hs_bound s)
        obtain ⟨qj, hqj⟩ := hd_dvd_j
        have hpow1 : ζ ^ ((s.val * t) * j.val) = 1 := by
          have hmul_n : (s.val * t) * j.val = n * (s.val * qj) := by
            rw [hqj, ← hdt]
            ring
          rw [hmul_n, pow_mul, hζn, one_pow]
        simp [A, B, u, v, embd, hst_ne, hgcd, hpow1, Matrix.vecMulVec_apply]
      have hinj : Function.Injective embd := fun s₁ s₂ h =>
        Fin.ext (Nat.mul_right_cancel (by omega : 0 < t) (congrArg Fin.val h))
      simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card hsub
    · -- Coprime column: `B` matches row `i₁ = n - 1` and the unique inverse row `i₂ ≠ i₁`.
      have hgcd1 : Nat.gcd j.val n = 1 := by
        have := Nat.gcd_pos_of_pos_right j.val (by omega : 0 < n)
        omega
      rw [hgcd1, Nat.max_eq_left (by omega)]
      have : NeZero n := ⟨by omega⟩
      let i₁ : Fin n := ⟨n - 1, by omega⟩
      let target : ℕ := (n - 1) * j.val + (n - 1)
      let uj : (ZMod n)ˣ := ZMod.unitOfCoprime j.val hgcd1
      let xz : ZMod n := (target : ZMod n) * ↑uj⁻¹
      let i₂ : Fin n := ⟨xz.val, xz.val_lt⟩
      have hxz_mul : ((xz.val * j.val : ℕ) : ZMod n) = (target : ZMod n) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime j.val hgcd1]
        dsimp only [xz, uj]
        rw [mul_assoc, Units.inv_mul, mul_one]
      have hmod_eq : (xz.val * j.val) % n = target % n := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hxz_mul
      have hi₂_ne : xz.val ≠ n - 1 := fun heq => by
        have h0 : ((n - 1 : ℕ) : ZMod n) = 0 := by
          have h := hxz_mul
          rw [heq] at h
          dsimp only [target] at h
          rw [Nat.cast_add] at h
          exact left_eq_add.mp h
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n - 1) n).mp h0)
        omega
      have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hi₂_ne (congrArg Fin.val h.symm)
      have hvj : v j = ζ ^ target := by simp only [v, hj0, hgcd, or_self, ↓reduceIte, target]
      have hi₁_clean : A i₁ j = B i₁ j := by
        simp only [A, B, rootDFTMatrix_apply, Matrix.vecMulVec_apply, u, i₁, ↓reduceIte, hvj,
          ← pow_succ']
        rw [show target + 1 = (n - 1) * j.val + n by omega, pow_add, hζn, mul_one]
      have hi₂_clean : A i₂ j = B i₂ j := by
        simp only [A, B, rootDFTMatrix_apply, Matrix.vecMulVec_apply, u, i₂, hi₂_ne, ↓reduceIte,
          hvj, one_mul]
        rw [pow_eq_pow_mod (xz.val * j.val) hζn, hmod_eq, ← pow_eq_pow_mod target hζn]
      have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        simp [Finset.insert_subset_iff, hi₁_clean, hi₂_clean]
      simpa only [Finset.card_pair hi₁_ne_i₂] using Finset.card_le_card hsub
  -- Sum clean entries across all columns to obtain both upper bounds.
  have hclean_sum : (n - 1) + ∑ m ∈ Finset.Ico 1 n, max 2 (Nat.gcd m n) ≤
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    let colClean : ℕ → ℕ := fun m =>
      if hm : m < n then
        (Finset.univ.filter fun i : Fin n => A i ⟨m, hm⟩ = B i ⟨m, hm⟩).card
      else 0
    have hcol_eq : ∀ j : Fin n,
        (Finset.univ.filter fun i : Fin n => A i j = B i j).card = colClean j.val := fun j => by
      simp [colClean, j.isLt]
    simp_rw [hcol_eq]
    rw [Fin.sum_univ_eq_sum_range colClean n,
      show Finset.range n = insert 0 (Finset.Ico 1 n) by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega,
      Finset.sum_insert (by simp)]
    simp only [colClean, show 0 < n by omega, ↓reduceDIte]
    refine Nat.add_le_add hcol0 (Finset.sum_le_sum fun m hm => ?_)
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
    simpa only [hmn, ↓reduceDIte] using hcol_pos ⟨m, hmn⟩ hm1
  have hclean_row_col :
      (∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card) + diffCount A B =
        n ^ 2 := by
    rw [show ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => A i j = B i j).card by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm, sq]
    exact sum_clean_add_diffCount A B
  have hfirst : A.rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) := by
    refine (rigidity_le hBrank).trans ?_
    omega
  have hsum_ge : 2 * (n - 1) ≤ ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n) :=
    (by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm] :
        2 * (n - 1) = ∑ _ ∈ Finset.Ico 1 n, 2).trans_le
      (Finset.sum_le_sum fun j _ => le_max_left 2 (Nat.gcd j n))
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hn2 : 3 * n ≤ n ^ 2 + 3 := by
    rw [sq]
    have := Nat.mul_le_mul_right n hn
    omega
  omega

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 2 ζ`. -/
theorem rigidity_one_rootDFTMatrix_two {ζ : K} (hζ : IsPrimitiveRoot ζ 2) :
    (rootDFTMatrix K 2 ζ).rigidity 1 = 1 := by
  have hub : (rootDFTMatrix K 2 ζ).rigidity 1 ≤ 1 := by
    have h1 := rigidity_le_sq_sub (rootDFTMatrix K 2 ζ) 1
    rw [Fintype.card_fin] at h1
    exact h1.trans (by decide)
  have hreg : (rootDFTMatrix K 2 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inl rfl)) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 3 ζ`. -/
theorem rigidity_one_rootDFTMatrix_three {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    (rootDFTMatrix K 3 ζ).rigidity 1 = 3 := by
  have hub : (rootDFTMatrix K 3 ζ).rigidity 1 ≤ 3 :=
    (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).right
  have hreg : (rootDFTMatrix K 3 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inl rfl))) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 5 ζ`. -/
theorem rigidity_one_rootDFTMatrix_five {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    (rootDFTMatrix K 5 ζ).rigidity 1 = 13 := by
  have hub0 := (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).left
  have hval : 5 ^ 2 - ((5 - 1) + ∑ j ∈ Finset.Ico 1 5, max 2 (Nat.gcd j 5)) = 13 := by decide
  rw [hval] at hub0
  have hreg : (rootDFTMatrix K 5 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inr rfl))) hζ
  exact le_antisymm hub0 (le_rigidity_one_of_reiman (by omega) hreg (by decide))

private theorem rigidity_one_rootDFTMatrix_le_of_exp {n : ℕ} {ζ : K}
    (hζ : ζ ^ n = 1) (u_exp v_exp : Fin n → ℕ) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (u_exp p.fst + v_exp p.snd) % n ≠ (p.fst.val * p.snd.val) % n).card := by
  classical
  let u : Fin n → K := fun i => ζ ^ (u_exp i)
  let v : Fin n → K := fun j => ζ ^ (v_exp j)
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := Matrix.rank_vecMulVec_le u v
  refine (rigidity_le hBrank).trans ?_
  rw [diffCount_eq_card_filter]
  refine Finset.card_le_card fun p hp => ?_
  have hne : rootDFTMatrix K n ζ p.fst p.snd ≠ B p.fst p.snd := (Finset.mem_filter.mp hp).right
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun hmod => hne ?_⟩
  simp only [rootDFTMatrix_apply, B, Matrix.vecMulVec_apply, u, v, ← pow_add]
  rw [pow_eq_pow_mod (p.fst.val * p.snd.val) hζ, ← hmod,
    ← pow_eq_pow_mod (u_exp p.fst + v_exp p.snd) hζ]

/-- Exact rank-`1` rigidity `6` of composite `rootDFTMatrix K 4 ζ`, strictly below the universal
threshold `7` of every `4 × 4` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_four_lt_totallyRegular {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) :
    (rootDFTMatrix K 4 ζ).rigidity 1 = 6 ∧
      ∀ A : Matrix (Fin 4) (Fin 4) K, A.IsTotallyRegular → 7 ≤ A.rigidity 1 := by
  classical
  refine ⟨le_antisymm ?_ ?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · -- Upper bound `≤ 6` via an explicit rank-`1` exponent pattern modulo `4`.
    have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one ![0, 0, 0, 2] ![0, 1, 0, 3]
    have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        ((![0, 0, 0, 2] : Fin 4 → ℕ) p.fst + (![0, 1, 0, 3] : Fin 4 → ℕ) p.snd) % 4 ≠
          (p.fst.val * p.snd.val) % 4).card = 6 := by decide
    exact hub.trans_eq hc
  · -- Lower bound `≥ 6`: consecutive columns of `DFT_4` can agree with a rank-`1` matrix in
    -- at most `5` entries combined (pairs `(0, 1)` and `(2, 3)` give at most `10` clean entries).
    rw [le_rigidity_iff]
    intro B hBrank
    set D := rootDFTMatrix K 4 ζ
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hpow_inj : Function.Injective (fun i : Fin 4 => ζ ^ i.val) := fun i₁ i₂ heq =>
      Fin.ext (hζ.pow_inj i₁.isLt i₂.isLt heq)
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin 4 → K, ∀ i j : Fin 4, B i j = u i * v j := by
      rcases Nat.eq_zero_or_pos B.rank with hr0 | hrpos
      · exact ⟨0, 0, fun i j => by simp [Matrix.rank_eq_zero_iff.mp hr0]⟩
      · have hr1 : B.rank = 1 := by omega
        obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
        refine ⟨fun i => C i ⟨0, hrpos⟩, fun j => M ⟨0, hrpos⟩ j, fun i j => ?_⟩
        conv_lhs => rw [hCM]
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hrpos⟩]
        · intro t _ htz
          have := t.isLt
          exact absurd (Fin.ext (by omega : t.val = 0)) htz
        · exact fun hz => absurd (Finset.mem_univ _) hz
    let S : Fin 4 → Finset (Fin 4) := fun j =>
      Finset.univ.filter fun i : Fin 4 => D i j = B i j
    have hpair_le_five : ∀ j j' : Fin 4, j'.val = j.val + 1 → (S j).card + (S j').card ≤ 5 := by
      intro j j' hj'
      have hinter : (S j ∩ S j').card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
        have hmem (i : Fin 4) (hi : i ∈ S j ∩ S j') :
            D i j = u i * v j ∧ D i j' = u i * v j' := by
          rw [← huv i j, ← huv i j']
          exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hi).left).right,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hi).right).right⟩
        obtain ⟨h1j, h1j'⟩ := hmem i₁ hi₁
        obtain ⟨h2j, h2j'⟩ := hmem i₂ hi₂
        have hcross : D i₁ j' * D i₂ j = D i₁ j * D i₂ j' := by
          rw [h1j', h2j, h1j, h2j']
          ring
        simp only [D, rootDFTMatrix_apply, hj', ← pow_add] at hcross
        rw [show i₁.val * (j.val + 1) + i₂.val * j.val = (i₁.val + i₂.val) * j.val + i₁.val by ring,
          show i₁.val * j.val + i₂.val * (j.val + 1) = (i₁.val + i₂.val) * j.val + i₂.val by ring,
          pow_add, pow_add] at hcross
        exact hpow_inj (mul_left_cancel₀ (pow_ne_zero _ hζ0) hcross)
      have hunion : (S j ∪ S j').card ≤ 4 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have := Finset.card_union_add_card_inter (S j) (S j')
      omega
    have h01 := hpair_le_five 0 1 rfl
    have h23 := hpair_le_five 2 3 rfl
    have hsum_clean : (∑ j : Fin 4, (S j).card) ≤ 10 := by
      rw [Fin.sum_univ_four]
      omega
    have htotal : (∑ j : Fin 4, (S j).card) + diffCount D B = 16 := by
      rw [show (∑ j : Fin 4, (S j).card) = ∑ i : Fin 4,
          (Finset.univ.filter fun j : Fin 4 => D i j = B i j).card by
        simp_rw [S, Finset.card_filter]
        exact Finset.sum_comm]
      exact sum_clean_add_diffCount D B
    omega

/-- Rank-`1` rigidity at most `18` of composite `rootDFTMatrix K 6 ζ`, strictly below the universal
threshold `20` of every `6 × 6` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_six_lt_totallyRegular {ζ : K}
    (hζ : IsPrimitiveRoot ζ 6) :
    (rootDFTMatrix K 6 ζ).rigidity 1 ≤ 18 ∧
      ∀ A : Matrix (Fin 6) (Fin 6) K, A.IsTotallyRegular → 20 ≤ A.rigidity 1 := by
  refine ⟨?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one
      ![0, 0, 0, 0, 0, 2] ![0, 3, 2, 0, 0, 5]
    have hc : (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
        ((![0, 0, 0, 0, 0, 2] : Fin 6 → ℕ) p.fst +
          (![0, 3, 2, 0, 0, 5] : Fin 6 → ℕ) p.snd) % 6 ≠
          (p.fst.val * p.snd.val) % 6).card = 18 := by decide
    exact hub.trans_eq hc

/-- Composite periodic-row folding upper bound on rank-`a` rigidity of `rootDFTMatrix K (a * b) ζ`.
-/
theorem rigidity_rootDFTMatrix_mul_le_pillai {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) {ζ : K} (hζ : IsPrimitiveRoot ζ (a * b)) :
    (rootDFTMatrix K (a * b) ζ).rigidity a ≤
      (a * b) ^ 2 - a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b := by
  classical
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  -- Fold every row `i` periodically onto `i % a` via a rank-`≤ a` factorization `B = P * Q`.
  let P : Matrix (Fin (a * b)) (Fin a) K :=
    Matrix.of fun i r => if i.val % a = r.val then 1 else 0
  let Q : Matrix (Fin a) (Fin (a * b)) K :=
    Matrix.of fun r j => ζ ^ (r.val * j.val)
  let B : Matrix (Fin (a * b)) (Fin (a * b)) K := P * Q
  have hBrank : B.rank ≤ a :=
    (Matrix.rank_mul_le_left P Q).trans
      ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_fin a))
  have hB_apply : ∀ i j : Fin (a * b), B i j = ζ ^ ((i.val % a) * j.val) := fun i j => by
    dsimp only [B]
    rw [Matrix.mul_apply]
    let r0 : Fin a := ⟨i.val % a, Nat.mod_lt i.val ha⟩
    rw [Finset.sum_eq_single r0]
    · simp [P, Q, r0]
    · intro r _ hr
      have hne : i.val % a ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [P, hne]
    · intro hr
      exact absurd (Finset.mem_univ r0) hr
  let A := rootDFTMatrix K (a * b) ζ
  -- Row `i` agrees with `B` on all `a * gcd(i / a, b)` columns divisible by `b / gcd(i / a, b)`.
  have hrow_clean : ∀ i : Fin (a * b),
      a * Nat.gcd (i.val / a) b ≤
        (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card := by
    intro i
    let q := i.val / a
    let g := Nat.gcd q b
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right q b
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q b
    let d := b / g
    have hdg : d * g = b := Nat.div_mul_cancel hg_dvd_b
    have hd_pos : 0 < d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_b) (Nat.gcd_pos_of_pos_right q (by omega))
    let emb : Fin (a * g) → Fin (a * b) := fun m => ⟨d * m.val, by
      calc d * m.val < d * (a * g) := Nat.mul_lt_mul_of_pos_left m.isLt hd_pos
        _ = a * (d * g) := by ring
        _ = a * b := by rw [hdg]⟩
    have hsub : Finset.univ.image emb ⊆
        Finset.univ.filter fun j : Fin (a * b) => A i j = B i j := by
      intro j hj
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hB_apply]
      simp only [A, rootDFTMatrix_apply, emb]
      obtain ⟨qq, hqq⟩ := hg_dvd_q
      have hexp : i.val * (d * m.val) = (a * b) * (qq * m.val) + (i.val % a) * (d * m.val) := by
        have h1 : (a * (g * qq) + i.val % a) * (d * m.val) =
            (a * (d * g)) * (qq * m.val) + (i.val % a) * (d * m.val) := by ring
        rw [hdg] at h1
        conv_lhs => rw [← Nat.div_add_mod i.val a]
        rwa [show i.val / a = g * qq from hqq]
      rw [hexp, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hinj : Function.Injective emb := fun m₁ m₂ h =>
      Fin.ext (Nat.mul_left_cancel hd_pos (congrArg Fin.val h))
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hsub
  -- Group the row sum by quotient `q = i / a ∈ Fin b` and remainder `i % a ∈ Fin a`.
  have hsum_rows : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b =
      ∑ i : Fin (a * b), a * Nat.gcd (i.val / a) b := by
    let e_qr : Fin b × Fin a ≃ Fin (a * b) := finProdFinEquiv.trans (finCongr (mul_comm b a))
    rw [← Equiv.sum_comp e_qr]
    have hdiv_qr : ∀ qr : Fin b × Fin a, (e_qr qr).val / a = qr.fst.val := fun qr => by
      simp only [e_qr, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt qr.snd.isLt, zero_add]
    simp_rw [hdiv_qr]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin b, (∑ _ : Fin a, a * Nat.gcd q.val b) = a ^ 2 * Nat.gcd q.val b :=
      fun q => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun q => Nat.gcd q b) b]
  have hclean_total : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b ≤
      ∑ i : Fin (a * b), (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card :=
    hsum_rows.trans_le (Finset.sum_le_sum fun i _ => hrow_clean i)
  have hadd := sum_clean_add_diffCount A B
  rw [← sq] at hadd
  refine (rigidity_le hBrank).trans ?_
  dsimp only [A] at hadd hclean_total
  omega

end AllFieldRigidity

section CharZeroAndRationalDescent

/-- All-rank Shokrollahi–Spielman–Stemann convex-binomial rigidity lower bound for prime
`rootDFTMatrix K p ζ` across all `r < p` over any characteristic-zero field `K`
(after Shokrollahi, Spielman, and Stemann, 1997; exact locator not verified offline). -/
theorem rootDFTMatrix_prime_choose_rigidity_lb {K : Type*} [Field K] [CharZero K]
    {p r : ℕ} (hp : p.Prime) (hrp : r < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    sssChooseSum p ((rootDFTMatrix K p ζ).rigidity r) r ≤ r * p.choose (r + 1) := by
  classical
  set s := (rootDFTMatrix K p ζ).rigidity r
  have _ : r < p := hrp
  have hreg : (rootDFTMatrix K p ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_of_prime hp hζ
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq (rootDFTMatrix K p ζ) r
  let c : Fin p → ℕ := fun i =>
    (Finset.univ.filter fun j : Fin p => rootDFTMatrix K p ζ i j = B i j).card
  have hs_le : s ≤ p * p := by
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix K p ζ) r
  have hU_eq : ∑ i : Fin p, c i = p * p - s := by
    have hsum := sum_clean_add_diffCount (rootDFTMatrix K p ζ) B
    rw [hBdiff] at hsum
    dsimp only [c, s] at hsum ⊢
    omega
  -- Combine discrete convexity on clean counts with total-regularity double counting.
  have hchain : balancedChooseSum p (p * p - s) (r + 1) ≤ r * p.choose (r + 1) :=
    (convex_sum_choose_succ_lb c r (p * p - s) hU_eq).trans
      (sum_clean_choose_le_of_isTotallyRegular hreg hBrank)
  -- Rewrite `(p * p - s) / p` and `(p * p - s) % p` in terms of `s / p` and `s % p`.
  have hp_pos : 0 < p := hp.pos
  have hs_div := Nat.div_add_mod s p
  dsimp only [sssChooseSum]
  dsimp only [balancedChooseSum] at hchain
  by_cases hrem0 : s % p = 0
  · have hU_val : p * p - s = (p - s / p) * p := by
      have hs_eq : s = s / p * p := by
        rw [mul_comm, ← Nat.add_zero (p * (s / p)), ← hrem0, hs_div]
      conv_lhs => rw [hs_eq]
      rw [Nat.sub_mul]
    rw [hU_val, Nat.mul_mod_left, Nat.mul_div_left _ hp_pos] at hchain
    rw [hrem0]
    simpa only [Nat.sub_zero, zero_mul, add_zero] using hchain
  · have hrem_lt : s % p < p := Nat.mod_lt s hp_pos
    have hqp_lt : s / p < p := Nat.div_lt_of_lt_mul
      (lt_of_le_of_ne hs_le fun heq => hrem0 (by rw [heq, Nat.mul_mod_right]))
    have hU_val : (p - s % p) + p * (p - s / p - 1) = p * p - s := by
      have hp_sum : (p - s / p - 1) + s / p + 1 = p := by omega
      have h1 : p * (p - s / p - 1) + p * (s / p) + p = p * p := by
        calc p * (p - s / p - 1) + p * (s / p) + p =
              p * ((p - s / p - 1) + (s / p) + 1) := by ring
          _ = p * p := by rw [hp_sum]
      omega
    have hpm_lt : p - s % p < p := by omega
    have hU_mod : (p * p - s) % p = p - s % p := by
      rw [← hU_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpm_lt]
    have hU_div : (p * p - s) / p = p - s / p - 1 := by
      rw [← hU_val, Nat.add_mul_div_left _ _ hp_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hpm_lt), zero_add]
    rw [hU_mod, hU_div, Nat.sub_sub_self hrem_lt.le,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hqp_lt), add_comm] at hchain
    exact hchain

/-- `{-1, 0, 1}` coefficient of `ζ ^ e` at coordinate `s` in the power basis `1, ζ, …, ζ ^ (p - 2)`
modulo the cyclotomic relation `1 + ζ + … + ζ ^ (p - 1) = 0`. -/
@[expose] def cyclotomicBasisCoeff (R : Type*) [CommRing R] (p s e : ℕ) : R :=
  if e = p - 1 then -1 else if e = s then 1 else 0

/-- Computable `{-1, 0, 1}`-entry Galois power-basis expansion of prime `DFT_p` over any ring `R`,
representing `(i, j) ↦ ζ ^ ((i * j) % p)` in the basis `1, ζ, …, ζ ^ (p - 2)` modulo `Φ_p`. -/
@[expose] def cyclotomicPrimeDFT (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin (p - 1) × Fin p) (Fin p) R :=
  Matrix.of fun si j => cyclotomicBasisCoeff R p si.fst.val ((si.snd.val * j.val) % p)

/-- Square `((p - 1) * p) × ((p - 1) * p)` `{-1, 0, 1}` matrix tiling `p - 1` horizontal copies of
`cyclotomicPrimeDFT R p`. -/
@[expose] def cyclotomicPrimeDFTSquare (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin ((p - 1) * p)) (Fin ((p - 1) * p)) R :=
  Matrix.of fun row col =>
    cyclotomicBasisCoeff R p (row.val / p) (((row.val % p) * (col.val % p)) % p)

/-- Power-basis reconstruction: contracting `cyclotomicPrimeDFT ℚ p` with `(1, ζ, …, ζ ^ (p - 2))`
recovers `rootDFTMatrix L p ζ` in any field `L` with a `p`-th root of unity satisfying
`∑ s < p, ζ ^ s = 0`. -/
private theorem cyclotomicPrimeDFT_expand {L : Type*} [Field L] {p : ℕ} (hp : p.Prime)
    {ζ : L} (hζp : ζ ^ p = 1) (hgeom0 : ∑ s ∈ Finset.range p, ζ ^ s = 0) (i j : Fin p) :
    ∑ s : Fin (p - 1), (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val =
      rootDFTMatrix L p ζ i j := by
  rw [rootDFTMatrix_apply, pow_eq_pow_mod (i.val * j.val) hζp]
  set e := (i.val * j.val) % p with he_def
  have he_lt : e < p := Nat.mod_lt _ hp.pos
  by_cases hep : e = p - 1
  · have hterm : ∀ s : Fin (p - 1),
        (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val = -(ζ ^ s.val) := fun s => by
      simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, ← he_def, hep]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun s => ζ ^ s) (p - 1)]
    rw [← Nat.sub_add_cancel hp.one_le, Finset.sum_range_succ] at hgeom0
    rw [hep]
    linear_combination -hgeom0
  · have he_lt1 : e < p - 1 := by omega
    let s0 : Fin (p - 1) := ⟨e, he_lt1⟩
    rw [Finset.sum_eq_single s0]
    · simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, s0, ← he_def, hep]
    · intro s _ hs0
      have hes : e ≠ s.val := fun h => hs0 (Fin.ext h.symm)
      simp [cyclotomicPrimeDFT, cyclotomicBasisCoeff, ← he_def, hep, hes]
    · exact fun hs0 => absurd (Finset.mem_univ s0) hs0

/-- Unconditional all-rank rigidity lower bound for the explicit `{-1, 0, 1}` rational matrix
`cyclotomicPrimeDFTSquare ℚ p` via Chebotarev descent from `ℚ(ζ_p)`. -/
theorem cyclotomicPrimeDFTSquare_choose_rigidity_lb {p r : ℕ} (hp : p.Prime) (hrp : r < p) :
    ∃ s₀ : ℕ, s₀ ≤ p ^ 2 ∧
      (p - 1) * s₀ ≤ (cyclotomicPrimeDFTSquare ℚ p).rigidity r ∧
      sssChooseSum p s₀ r ≤ r * p.choose (r + 1) := by
  classical
  -- Adjoin a primitive `p`-th root of unity `ζ` to `ℚ` via `primeCyclotomicRat p`.
  have : Fact (Irreducible (primeCyclotomicRat p)) := ⟨irreducible_primeCyclotomicRat hp⟩
  let L := AdjoinRoot (primeCyclotomicRat p)
  have hchar0 : CharZero L := ⟨fun _ _ hab => Nat.cast_injective <|
    (AdjoinRoot.of (primeCyclotomicRat p)).injective (by simpa only [map_natCast] using hab)⟩
  let ζ : L := AdjoinRoot.root (primeCyclotomicRat p)
  have hgeom0 : ∑ s ∈ Finset.range p, ζ ^ s = 0 := by
    have hr : Polynomial.eval₂RingHom (AdjoinRoot.of (primeCyclotomicRat p)) ζ
        (∑ s ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ s) = 0 :=
      AdjoinRoot.eval₂_root (primeCyclotomicRat p)
    simpa only [map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow] using hr
  have hζp : ζ ^ p = 1 :=
    sub_eq_zero.mp (by simpa only [hgeom0, mul_zero] using (mul_geom_sum ζ p).symm)
  have hζ_ne1 : ζ ≠ 1 := fun h1 => Nat.cast_ne_zero.mpr hp.ne_zero <| by
    simpa only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      hgeom0
  have : Fact p.Prime := ⟨hp⟩
  have hζ_prim : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζp hζ_ne1)
  let s₀ := (rootDFTMatrix L p ζ).rigidity r
  have hs₀_le : s₀ ≤ p ^ 2 := by
    rw [sq]
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix L p ζ) r
  -- Descend rank-`≤ r` approximations over `ℚ` to `L` to lower-bound `cyclotomicPrimeDFT ℚ p`.
  have hrect_lb : ∀ B : Matrix (Fin (p - 1) × Fin p) (Fin p) ℚ, B.rank ≤ r →
      s₀ ≤ diffCount (cyclotomicPrimeDFT ℚ p) B := by
    intro B hBrank
    obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
    let C' : Matrix (Fin p) (Fin B.rank) L :=
      Matrix.of fun i t => ∑ s : Fin (p - 1), (C (s, i) t : L) * ζ ^ s.val
    let M' : Matrix (Fin B.rank) (Fin p) L := M.map (Rat.castHom L)
    let B' : Matrix (Fin p) (Fin p) L := C' * M'
    have hB'_rank : B'.rank ≤ r :=
      ((Matrix.rank_mul_le_left C' M').trans
        ((Matrix.rank_le_card_width C').trans_eq (Fintype.card_fin B.rank))).trans hBrank
    have hB'_apply : ∀ i j : Fin p, B' i j = ∑ s : Fin (p - 1), (B (s, i) j : L) * ζ ^ s.val :=
      fun i j => by
        dsimp only [B', C', M']
        rw [Matrix.mul_apply]
        have hbij (s : Fin (p - 1)) : B (s, i) j = ∑ t : Fin B.rank, C (s, i) t * M t j := by
          conv_lhs => rw [hCM]
          rw [Matrix.mul_apply]
        sum_ring [Matrix.of_apply, Matrix.map_apply, Rat.coe_castHom, hbij, Rat.cast_sum,
          Rat.cast_mul]
    have hs₀_le_B' : s₀ ≤ diffCount (rootDFTMatrix L p ζ) B' := rigidity_le hB'_rank
    rw [diffCount_eq_card_filter] at hs₀_le_B' ⊢
    have hdirty_fiber :
        (Finset.univ.filter fun ij : Fin p × Fin p =>
          rootDFTMatrix L p ζ ij.fst ij.snd ≠ B' ij.fst ij.snd).card ≤
        ∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun ij _ => ?_
      split_ifs with heq
      · refine Finset.card_pos.mpr <| by_contra fun hempty => heq ?_
        rw [← cyclotomicPrimeDFT_expand hp hζp hgeom0, hB'_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hclean : cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd = B (s, ij.fst) ij.snd :=
          by_contra fun hds => hempty ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩⟩
        rw [hclean]
      · exact Nat.zero_le _
    have hsum_eq :
        (∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card) =
        (Finset.univ.filter fun sij : (Fin (p - 1) × Fin p) × Fin p =>
          cyclotomicPrimeDFT ℚ p sij.fst sij.snd ≠ B sij.fst sij.snd).card := by
      sum_ring [Finset.card_filter, Fintype.sum_prod_type]
    exact hs₀_le_B'.trans (hdirty_fiber.trans_eq hsum_eq)
  -- Sum the rectangular lower bound across the `p - 1` horizontal blocks of the square tiling.
  refine ⟨s₀, hs₀_le, le_rigidity_iff.mpr fun Bsq hBsq => ?_,
    rootDFTMatrix_prime_choose_rigidity_lb hp hrp hζ_prim⟩
  let e_sp : Fin (p - 1) × Fin p ≃ Fin ((p - 1) * p) := finProdFinEquiv
  have hsub_block : ∀ t : Fin (p - 1),
      (cyclotomicPrimeDFTSquare ℚ p).submatrix e_sp (fun j : Fin p => e_sp (t, j)) =
        cyclotomicPrimeDFT ℚ p := fun t => by
    ext si j
    simp only [Matrix.submatrix_apply, cyclotomicPrimeDFTSquare, cyclotomicPrimeDFT,
      Matrix.of_apply, e_sp, finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt si.snd.isLt, Nat.mod_eq_of_lt j.isLt, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt si.snd.isLt, zero_add]
  have hsum_blocks :
      diffCount (cyclotomicPrimeDFTSquare ℚ p) Bsq =
      ∑ t : Fin (p - 1), diffCount (cyclotomicPrimeDFT ℚ p)
        (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) := by
    simp_rw [diffCount_eq_card_filter, Finset.card_filter]
    let e_all : (Fin (p - 1) × ((Fin (p - 1) × Fin p) × Fin p)) ≃
        (Fin ((p - 1) * p) × Fin ((p - 1) * p)) :=
      { toFun := fun ⟨t, si, j⟩ => (e_sp si, e_sp (t, j))
        invFun := fun rc => ((e_sp.symm rc.snd).fst, (e_sp.symm rc.fst, (e_sp.symm rc.snd).snd))
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun _ => by simp }
    rw [← Equiv.sum_comp e_all, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun sij _ => ?_
    have hcell := congr_fun₂ (hsub_block t) sij.fst sij.snd
    simp only [e_all, Equiv.coe_fn_mk, Matrix.submatrix_apply] at hcell ⊢
    simp only [hcell]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hsum_blocks]
  exact (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] :
      (p - 1) * s₀ = ∑ _ : Fin (p - 1), s₀).trans_le
    (Finset.sum_le_sum fun t _ =>
      hrect_lb _ ((Matrix.rank_submatrix_le_of_finite_width Bsq _ _).trans hBsq))

end CharZeroAndRationalDescent

end Cslib.ForMathlib.Matrix
