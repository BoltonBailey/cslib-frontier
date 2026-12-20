/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed-cube dictionaries and the Klee–Minty lower bound for Dantzig's rule

This module defines the two-parameter perturbed-cube linear program (`avisChvatalMatrix α n`,
`avisChvatalRhs β n`, `avisChvatalObj α n`) and its closed-form vertex dictionary family
(`AvisChvatal.dict α β n N`) for general `α, β` over any linearly ordered field, and specializes it
at `(α, β) = (10, 100)` to prove that the simplex method with Dantzig's largest-coefficient rule
(`CslibFrontier.Algorithms.Lean.Simplex.Dantzig`) makes exactly `2 ^ n - 1` pivots on the
`n`-dimensional Klee–Minty program ([KleeMinty1972]; [Chvatal1983], Chapter 4; [AvisChvatal1978]),
started from its slack dictionary.

## The programs

With `0`-based indices and parameters `α, β : K`, the `n`-dimensional perturbed-cube program is

  maximize `∑_{j<n} α ^ (n - 1 - j) * x_j`
  subject to `2 * ∑_{j<i} α ^ (i - j) * x_j + x_i ≤ β ^ i` for `i < n`, and `x ≥ 0`

(`avisChvatalMatrix`, `avisChvatalRhs`, `avisChvatalObj`). Specializing to `α = 10` and `β = 100`
yields the Klee–Minty program (`kleeMintyMatrix`, `kleeMintyRhs`, `kleeMintyObj`); [Chvatal1983]
writes it with `1`-based indices, `10 ^ (n - j)` and `100 ^ (i - 1)`. For `n ≥ 1` its optimum is
`100 ^ (n - 1)`, attained at `x = (0, …, 0, 100 ^ (n - 1))`.

## Proof

The variables are those of `slackDictionary`: `x_k` and its slack `w_k` form pair `k`. Every vertex
`N < 2 ^ n` has closed-form dictionary `AvisChvatal.dict α β n N`: `x_k` is basic iff bits `k` and
`k + 1` of `N` differ (the reflected binary Gray code of `N`), and the row constants, coefficients
and reduced costs are explicit functions of the bits of `N`. Whenever bit `j` of `N` is `0`:

* pivoting on pair `j` yields `AvisChvatal.dict α β n (AvisChvatal.toggle N j)`
  (`AvisChvatal.pivot_dict_toggle`), where `toggle N j := N ^^^ (2 ^ (j + 1) - 1)`;
* whenever `0 < α` and `2 * α < β`, strict positivity of `rowConst α β (toggle N j) (pair i)` gives
  the ratio test (`AvisChvatal.blandLeaving_dict`) and feasibility (`AvisChvatal.feasible_dict`).

For Dantzig's rule at `(α, β) = (10, 100)`, `j` is the lowest zero bit of `N < 2 ^ n - 1`, so
`toggle N j = N + 1` and Dantzig's rule visits all `2 ^ n` vertices `0, 1, …, 2 ^ n - 1` in order
(`KleeMinty.dantzigEntering_dict`, `KleeMinty.pivot_dict`, `KleeMinty.dantzigRun_dict`). The
objective strictly increases along the run and the `2 ^ n` bases are pairwise distinct.

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.avisChvatalMatrix`,
  `Cslib.Algorithms.Lean.Simplex.avisChvatalRhs`,
  `Cslib.Algorithms.Lean.Simplex.avisChvatalObj`: the parametric perturbed-cube program.
* `Cslib.Algorithms.Lean.Simplex.AvisChvatal.dict`: the parametric dictionary at vertex `N`.
* `Cslib.Algorithms.Lean.Simplex.kleeMintyMatrix`, `Cslib.Algorithms.Lean.Simplex.kleeMintyRhs`,
  `Cslib.Algorithms.Lean.Simplex.kleeMintyObj`: the Klee–Minty program (`α = 10`, `β = 100`).
* `Cslib.Algorithms.Lean.Simplex.KleeMinty.dict`: the Klee–Minty dictionary at vertex `N`.

## Main results

* `AvisChvatal.pivot_dict_toggle`, `AvisChvatal.blandLeaving_dict`, `AvisChvatal.feasible_dict`,
  `AvisChvatal.slackDictionary_avisChvatal`, `AvisChvatal.objConst_dict_top`,
  `AvisChvatal.eq_of_dict_basis_eq`: general perturbed-cube pivot, ratio test, feasibility, and
  basis injectivity.
* `dantzigRun_kleeMinty`: **Klee–Minty.** After `f < 2 ^ n - 1` pivots Dantzig's rule is at the
  dictionary of vertex `f`, and it stops at an optimal dictionary after exactly `2 ^ n - 1` pivots.
* `exists_dantzigRun_kleeMinty_eq_outOfFuel_iff`: a run with `f` pivots of fuel runs out of fuel
  iff `f < 2 ^ n - 1`.
* `isGreatest_kleeMinty`: the optimum of the `(n + 1)`-dimensional program is `100 ^ n`.
* `KleeMinty.objConst_dict_lt_of_lt`, `KleeMinty.eq_of_dict_basis_eq`: the visited vertices have
  strictly increasing objective values and pairwise distinct bases.

## Limitations

The lower bound counts pivots of Dantzig's entering rule with the smallest-index ratio test; no
machine-level running time is certified. The companion module
`CslibFrontier.Algorithms.Lean.Simplex.AvisChvatal` proves the exponential lower bound for Bland's
rule on the same dictionary family.

## References

* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Finset Matrix

/-- The constraint matrix of the `n`-dimensional Avis–Chvátal program ([AvisChvatal1978]):
`2 * α ^ (i - j)` below the diagonal, `1` on it, and `0` above it. At `α = 10` this is
definitionally `kleeMintyMatrix n`. -/
@[expose] def avisChvatalMatrix {K : Type*} [Field K] (α : K) (n : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if (j : ℕ) < i then 2 * α ^ ((i : ℕ) - j) else if (j : ℕ) = i then 1 else 0

/-- The right-hand side `β ^ i` of the `n`-dimensional generalized Avis–Chvátal program.
At `β = 1` this is the all-ones vector `fun _ => 1`; at `β = 100` it is `kleeMintyRhs n`. -/
@[expose] def avisChvatalRhs {K : Type*} [Field K] (β : K) (n : ℕ) : Fin n → K :=
  fun i => β ^ (i : ℕ)

/-- The objective `α ^ (n - 1 - j)` of the `n`-dimensional Avis–Chvátal program.
At `α = 10` this is definitionally `kleeMintyObj n`. -/
@[expose] def avisChvatalObj {K : Type*} [Field K] (α : K) (n : ℕ) : Fin n → K :=
  fun j => α ^ (n - 1 - j)

/-- The constraint matrix of the `n`-dimensional Klee–Minty program ([Chvatal1983], Chapter 4):
`2 * 10 ^ (i - j)` below the diagonal, `1` on it and `0` above it. -/
@[expose] def kleeMintyMatrix {K : Type*} [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  avisChvatalMatrix 10 n

/-- The right-hand side `100 ^ i` of the `n`-dimensional Klee–Minty program. -/
@[expose] def kleeMintyRhs {K : Type*} [Field K] (n : ℕ) : Fin n → K :=
  avisChvatalRhs 100 n

/-- The objective `10 ^ (n - 1 - j)` of the `n`-dimensional Klee–Minty program. -/
@[expose] def kleeMintyObj {K : Type*} [Field K] (n : ℕ) : Fin n → K :=
  avisChvatalObj 10 n

namespace KleeMinty

variable {K : Type*} [Field K]

/-- `-1` if bit `k` of `N` is set, `1` otherwise. -/
@[expose] def bitSign (N k : ℕ) : K := if N.testBit k then -1 else 1

/-- Pair `k` is flipped at vertex `N` when bits `k` and `k + 1` of `N` differ. -/
@[expose] def flipped (N k : ℕ) : Bool := N.testBit k ^^ N.testBit (k + 1)

variable {n : ℕ}

/-- The pair of a variable: `x_k` and the slack `w_k` form pair `k`. -/
@[expose] def pair : Fin (n + n) → Fin n := Fin.append id id

/-- Whether a variable is an original variable `x_k` rather than a slack `w_k`. -/
@[expose] def isX : Fin (n + n) → Bool := Fin.append (fun _ => true) (fun _ => false)

/-- The variable of pair `k` that is an original variable iff `b`. -/
@[expose] def var (k : Fin n) (b : Bool) : Fin (n + n) :=
  if b then Fin.castAdd n k else Fin.natAdd n k

/-- `v` is basic at vertex `N`: `x_k` is basic iff pair `k` is flipped. -/
@[expose] def Basic (N : ℕ) (v : Fin (n + n)) : Prop := isX v = flipped N (pair v)

instance (N : ℕ) : DecidablePred (Basic (n := n) N) :=
  fun v => inferInstanceAs (Decidable (isX v = flipped N (pair v)))

/-! ### Bits, signs, and variable pairs -/

/-- Sign of bit `k + 1` of `N`: negates `bitSign N k` iff pair `k` is flipped. -/
theorem bitSign_succ (N k : ℕ) :
    (bitSign N (k + 1) : K) = if flipped N k then -bitSign N k else bitSign N k := by
  unfold bitSign flipped
  cases N.testBit k <;> cases N.testBit (k + 1) <;> simp

private theorem bitSign_of_testBit_false {N k : ℕ} (h : N.testBit k = false) :
    (bitSign N k : K) = 1 := by simp [bitSign, h]

private theorem bitSign_of_testBit_true {N k : ℕ} (h : N.testBit k = true) :
    (bitSign N k : K) = -1 := by simp [bitSign, h]

private theorem bitSign_top {N : ℕ} (hN : N < 2 ^ n) : (bitSign N n : K) = 1 :=
  bitSign_of_testBit_false (Nat.testBit_lt_two_pow hN)

theorem pair_castAdd (k : Fin n) : pair (Fin.castAdd n k) = k := by
  simp only [pair, Fin.append_left, id]

theorem pair_natAdd (k : Fin n) : pair (Fin.natAdd n k) = k := by
  simp only [pair, Fin.append_right, id]

theorem isX_castAdd (k : Fin n) : isX (Fin.castAdd n k) = true := by
  simp only [isX, Fin.append_left]

theorem isX_natAdd (k : Fin n) : isX (Fin.natAdd n k) = false := by
  simp only [isX, Fin.append_right]

theorem pair_var (k : Fin n) (b : Bool) : pair (var k b) = k := by
  cases b <;> simp [-Fin.natAdd_eq_addNat, var, pair_castAdd, pair_natAdd]

theorem isX_var (k : Fin n) (b : Bool) : isX (var k b) = b := by
  cases b <;> simp [-Fin.natAdd_eq_addNat, var, isX_castAdd, isX_natAdd]

private theorem eq_var_iff {v : Fin (n + n)} {k : Fin n} {b : Bool} :
    v = var k b ↔ pair v = k ∧ isX v = b := by
  refine ⟨fun h => h ▸ ⟨pair_var k b, isX_var k b⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  induction v using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, var, pair_castAdd, pair_natAdd, isX_castAdd, isX_natAdd]

theorem basic_var_self (N : ℕ) (j : Fin n) : Basic N (var j (flipped N j)) := by
  simp [Basic, isX_var, pair_var]

theorem not_basic_var_not (N : ℕ) (j : Fin n) : ¬Basic N (var j (!flipped N j)) := by
  simp [Basic, isX_var, pair_var]

private theorem eq_var_self_iff {N : ℕ} {j : Fin n} {v : Fin (n + n)} :
    v = var j (flipped N j) ↔ pair v = j ∧ Basic N v :=
  eq_var_iff.trans (and_congr_right fun h => h ▸ Iff.rfl)

private theorem eq_var_not_iff {N : ℕ} {j : Fin n} {v : Fin (n + n)} :
    v = var j (!flipped N j) ↔ pair v = j ∧ ¬Basic N v := by
  rw [eq_var_iff, Basic]
  by_cases hp : pair v = j <;> simp only [hp, true_and, false_and]
  cases isX v <;> cases flipped N j <;> decide

end KleeMinty

/-! ### General parametric perturbed-cube dictionaries (`AvisChvatal`) -/

namespace AvisChvatal

open KleeMinty (bitSign flipped pair isX var Basic pair_castAdd pair_natAdd isX_castAdd isX_natAdd
  pair_var isX_var basic_var_self not_basic_var_not)

/-- Flip bits `0..j` of `N`, leaving bits above `j` unchanged. -/
@[expose] def toggle (N j : ℕ) : ℕ := N ^^^ (2 ^ (j + 1) - 1)

theorem testBit_toggle (N j l : ℕ) :
    (toggle N j).testBit l = if l ≤ j then !N.testBit l else N.testBit l := by
  rw [toggle, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hl : l ≤ j <;> simp [hl, show l < j + 1 ↔ l ≤ j by omega]

theorem toggle_lt_two_pow {N m j : ℕ} (hN : N < 2 ^ m) (hj : j < m) :
    toggle N j < 2 ^ m := by
  have hmask : 2 ^ (j + 1) - 1 < 2 ^ m :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.xor_lt_two_pow hN hmask

theorem toggle_of_lowest_zero {N j : ℕ} (hj : N.testBit j = false)
    (hlow : ∀ l < j, N.testBit l = true) : toggle N j = N + 1 :=
  by rw [toggle, ← Nat.xor_succ_of_lowest_zero hj hlow, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

section Field

variable {K : Type*} [Field K] (α β : K)

/-- The value at vertex `N` of `∑_{j<k} α^{k-1-j} x_j`. -/
def zVal (N : ℕ) : ℕ → K
  | 0 => 0
  | k + 1 => if flipped N k then β ^ k - α * zVal N k else α * zVal N k

/-- The constant of row `k` at vertex `N`. -/
def rowConst (N k : ℕ) : K := β ^ k - 2 * α * zVal α β N k

/-- The coefficient of the nonbasic variable of pair `p` in the row of pair `k`. -/
def rowCoeff (N k p : ℕ) : K :=
  if p < k then -2 * α ^ (k - p) * bitSign N p * bitSign N k else if p = k then -1 else 0

/-- The reduced cost of the nonbasic variable of pair `p`. -/
def cost (n N p : ℕ) : K := α ^ (n - 1 - p) * bitSign N p * bitSign N n

variable {n : ℕ}

variable (n) in
/-- Closed-form dictionary at vertex `N` of the `n`-dimensional Avis–Chvátal program. -/
def dict (N : ℕ) : Dictionary (Fin (n + n)) K where
  basis := univ.filter (Basic N)
  rhs v := if Basic N v then rowConst α β N (pair v) else 0
  coeff v u := if Basic N v ∧ ¬Basic N u then rowCoeff α N (pair v) (pair u) else 0
  objConst := zVal α β N n
  objCoeff u := if Basic N u then 0 else cost α n N (pair u)

theorem mem_dict_basis (N : ℕ) (v : Fin (n + n)) :
    v ∈ (dict α β n N : Dictionary (Fin (n + n)) K).basis ↔ Basic N v := by
  simp [dict]

theorem dict_rhs (N : ℕ) {v : Fin (n + n)} (hv : Basic N v) :
    (dict α β n N : Dictionary (Fin (n + n)) K).rhs v = rowConst α β N (pair v) := by
  simp [dict, hv]

theorem dict_coeff (N : ℕ) {v u : Fin (n + n)} (hv : Basic N v) (hu : ¬Basic N u) :
    (dict α β n N : Dictionary (Fin (n + n)) K).coeff v u = rowCoeff α N (pair v) (pair u) := by
  simp [dict, hv, hu]

theorem dict_objConst (N : ℕ) :
    (dict α β n N : Dictionary (Fin (n + n)) K).objConst = zVal α β N n := by rfl

theorem dict_objCoeff (N : ℕ) {u : Fin (n + n)} (hu : ¬Basic N u) :
    (dict α β n N : Dictionary (Fin (n + n)) K).objCoeff u = cost α n N (pair u) := by
  simp [dict, hu]

section Toggle

variable {α β}

private theorem rowCoeff_self (N k : ℕ) : rowCoeff α N k k = -1 := by
  rw [rowCoeff, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

private theorem rowCoeff_of_lt {N k p : ℕ} (h : p < k) :
    rowCoeff α N k p = -2 * α ^ (k - p) * bitSign N p * bitSign N k := by
  rw [rowCoeff, ite_eq_left h]

private theorem rowCoeff_of_gt {N k p : ℕ} (h : k < p) : rowCoeff α N k p = 0 := by
  rw [rowCoeff, ite_eq_right (Nat.not_lt.mpr h.le), ite_eq_right h.ne']

private theorem bitSign_toggle_of_le {N j l : ℕ} (h : l ≤ j) :
    (bitSign (toggle N j) l : K) = -bitSign N l := by
  simp only [bitSign, testBit_toggle, h, ↓reduceIte]
  cases N.testBit l <;> simp

private theorem bitSign_toggle_of_gt {N j l : ℕ} (h : j < l) :
    (bitSign (toggle N j) l : K) = bitSign N l := by
  rw [bitSign, bitSign, testBit_toggle, ite_eq_right (Nat.not_le.mpr h)]

/-- Toggling bits `0..j` of `N` flips pair `j` and preserves all other pairs. -/
theorem flipped_toggle (N j k : ℕ) :
    flipped (toggle N j) k = if k = j then !flipped N k else flipped N k := by
  rcases lt_trichotomy k j with h | rfl | h
  · simp [flipped, testBit_toggle, h.le, Nat.succ_le_of_lt h, h.ne]
  · simp [flipped, testBit_toggle, Nat.not_le.mpr (Nat.lt_succ_self k)]
  · simp [flipped, testBit_toggle, Nat.not_le.mpr h, Nat.not_le.mpr (Nat.lt_succ_of_lt h), h.ne']

private theorem zVal_toggle_of_le (N j : ℕ) {k : ℕ} (hk : k ≤ j) :
    zVal α β (toggle N j) k = zVal α β N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zVal, zVal, flipped_toggle, ite_eq_right (Nat.lt_of_succ_le hk).ne,
      ih (Nat.le_of_succ_le hk)]

private theorem zVal_toggle_of_gt {N j : ℕ} (hj : N.testBit j = false) {m : ℕ} (hm : j ≤ m) :
    zVal α β (toggle N j) (m + 1) =
      zVal α β N (m + 1) + α ^ (m - j) * bitSign N (m + 1) * rowConst α β N j := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [zVal, zVal, flipped_toggle, ite_eq_left (rfl : j = j), zVal_toggle_of_le N j le_rfl,
      KleeMinty.bitSign_succ, KleeMinty.bitSign_of_testBit_false hj, Nat.sub_self, pow_zero,
      rowConst]
    cases flipped N j <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  | succ m hm ih =>
    conv_lhs => rw [zVal]
    conv_rhs => rw [zVal]
    rw [flipped_toggle, ite_eq_right (Nat.lt_succ_of_le hm).ne', ih,
      KleeMinty.bitSign_succ N (m + 1), Nat.succ_sub hm, Nat.succ_eq_add_one, pow_succ α]
    cases flipped N (m + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem rowConst_toggle {N j P : ℕ} (hj : N.testBit j = false) :
    rowConst α β (toggle N j) P =
      if P = j then rowConst α β N P
      else rowConst α β N P + rowCoeff α N P j * rowConst α β N j := by
  rcases lt_trichotomy P j with h | rfl | h
  · simp only [h.ne, ↓reduceIte, rowCoeff_of_gt h, zero_mul, add_zero, rowConst,
      zVal_toggle_of_le N j h.le]
  · simp only [↓reduceIte, rowConst, zVal_toggle_of_le N P le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
    have hjm : j ≤ m := Nat.le_of_lt_succ h
    simp only [h.ne', ↓reduceIte, rowConst, zVal_toggle_of_gt (K := K) hj hjm,
      rowCoeff_of_lt h, KleeMinty.bitSign_of_testBit_false hj, Nat.succ_sub hjm, pow_succ]
    ring

private theorem pow_mul_bitSign_toggle {N j k p : ℕ} (hj : N.testBit j = false)
    (hjk : j ≤ k) (hp : p ≠ j) :
    α ^ (k - p) * bitSign (toggle N j) p =
      α ^ (k - p) * bitSign N p + α ^ (k - j) * bitSign N j * rowCoeff α N j p := by
  rcases lt_or_gt_of_ne hp with h | h
  · rw [bitSign_toggle_of_le h.le, rowCoeff_of_lt h, KleeMinty.bitSign_of_testBit_false hj,
      ← Nat.sub_add_sub_cancel hjk h.le, pow_add]
    ring
  · rw [bitSign_toggle_of_gt h, rowCoeff_of_gt h, mul_zero, add_zero]

private theorem rowCoeff_toggle_row {N j p : ℕ} (hp : p ≠ j) :
    rowCoeff α (toggle N j) j p = rowCoeff α N j p := by
  rcases lt_or_gt_of_ne hp with h | h
  · simp only [rowCoeff_of_lt h, bitSign_toggle_of_le h.le, bitSign_toggle_of_le le_rfl]
    ring
  · simp only [rowCoeff_of_gt h]

private theorem rowCoeff_toggle_col {N j P : ℕ} (hP : P ≠ j) :
    rowCoeff α (toggle N j) P j = -rowCoeff α N P j := by
  rcases lt_or_gt_of_ne hP with h | h
  · simp only [rowCoeff_of_gt h, neg_zero]
  · simp only [rowCoeff_of_lt h, bitSign_toggle_of_le le_rfl, bitSign_toggle_of_gt h]
    ring

private theorem rowCoeff_toggle_other {N j P p : ℕ} (hj : N.testBit j = false)
    (hP : P ≠ j) (hp : p ≠ j) :
    rowCoeff α (toggle N j) P p =
      rowCoeff α N P p + rowCoeff α N P j * rowCoeff α N j p := by
  by_cases hpP : p < P
  · rcases lt_or_gt_of_ne hP with hPj | hPj
    · simp only [rowCoeff_of_lt hpP, rowCoeff_of_gt hPj, zero_mul, add_zero,
        bitSign_toggle_of_le (hpP.le.trans hPj.le), bitSign_toggle_of_le hPj.le]
      ring
    · simp only [rowCoeff_of_lt hpP, rowCoeff_of_lt hPj, bitSign_toggle_of_gt hPj]
      rw [mul_assoc (-2 : K), pow_mul_bitSign_toggle hj hPj.le hp]
      ring
  · rw [rowCoeff, rowCoeff, ite_eq_right hpP, ite_eq_right hpP]
    rcases lt_or_gt_of_ne hP with hPj | hPj
    · rw [rowCoeff_of_gt hPj, zero_mul, add_zero]
    · rw [rowCoeff_of_gt (hPj.trans_le (not_lt.mp hpP)), mul_zero, add_zero]

private theorem cost_toggle {N j p : ℕ} (hj : N.testBit j = false) (hjn : j < n) :
    cost α n (toggle N j) p =
      if p = j then -cost α n N p else cost α n N p + cost α n N j * rowCoeff α N j p := by
  simp only [cost, bitSign_toggle_of_gt hjn]
  split_ifs with hp
  · rw [hp, bitSign_toggle_of_le le_rfl]
    ring
  · rw [pow_mul_bitSign_toggle hj (Nat.le_sub_one_of_lt hjn) hp]
    ring

theorem zVal_toggle_top {N j : ℕ} (hj : N.testBit j = false) (hjn : j < n) :
    zVal α β (toggle N j) n = zVal α β N n + cost α n N j * rowConst α β N j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [zVal_toggle_of_gt (K := K) hj (by omega : j ≤ m), cost,
    KleeMinty.bitSign_of_testBit_false hj, show m + 1 - 1 - j = m - j by omega]
  ring

private theorem basic_toggle_eq_pivot (N : ℕ) (j : Fin n) (v : Fin (n + n)) :
    Basic (toggle N j) v ↔ v = var j (!flipped N j) ∨ Basic N v ∧ v ≠ var j (flipped N j) := by
  simp only [Basic, flipped_toggle, ne_eq, KleeMinty.eq_var_self_iff, KleeMinty.eq_var_not_iff]
  by_cases h : pair v = j
  · simp only [h, ↓reduceIte, true_and]
    cases isX v <;> cases flipped N j <;> decide
  · simp [h, Fin.val_ne_of_ne h]

private theorem pair_ne_of_basic_ne {N : ℕ} {j : Fin n} {v : Fin (n + n)}
    (hb : Basic N v) (hne : v ≠ var j (flipped N j)) :
    (pair v : ℕ) ≠ j ∧ v ≠ var j (!flipped N j) :=
  ⟨fun e => hne (KleeMinty.eq_var_self_iff.2 ⟨Fin.ext e, hb⟩),
    fun h => not_basic_var_not N j (h ▸ hb)⟩

private theorem not_basic_and_pair_ne_of_not_toggle {N : ℕ} {j : Fin n} {u : Fin (n + n)}
    (hu : ¬Basic (toggle N j) u) (hur : u ≠ var j (flipped N j)) :
    ¬Basic N u ∧ (pair u : ℕ) ≠ j := by
  have h := (basic_toggle_eq_pivot N j u).not.1 hu
  have hbu : ¬Basic N u := fun hb => h (.inr ⟨hb, hur⟩)
  exact ⟨hbu, fun e => h (.inl (KleeMinty.eq_var_not_iff.2 ⟨Fin.ext e, hbu⟩))⟩

private theorem dict_coeff_pivot_var (N : ℕ) (j : Fin n) :
    (dict α β n N : Dictionary (Fin (n + n)) K).coeff
      (var j (flipped N j)) (var j (!flipped N j)) = -1 := by
  rw [dict_coeff α β N (basic_var_self N j) (not_basic_var_not N j), pair_var, pair_var,
    rowCoeff_self]

private theorem pivot_dict_toggle_coeff {N : ℕ} {j : Fin n} (hj : N.testBit j = false) :
    ((dict α β n N : Dictionary (Fin (n + n)) K).pivot
        (var j (flipped N j)) (var j (!flipped N j))).coeff =
      (dict α β n (toggle N j) : Dictionary (Fin (n + n)) K).coeff := by
  have hbas := basic_toggle_eq_pivot (n := n) N j
  have hcrs := dict_coeff_pivot_var (α := α) (β := β) N j
  funext v u
  simp only [Dictionary.pivot, hcrs, mem_dict_basis, ← hbas]
  by_cases hu : Basic (toggle N j) u
  · simp only [dict, hu, ↓reduceIte, not_true_eq_false, and_false]
  · by_cases hv : Basic (toggle N j) v
    · rw [ite_eq_right hu, dict_coeff α β (toggle N j) hv hu]
      rcases (hbas v).1 hv with rfl | ⟨hvb, hvr⟩
      · by_cases hur : u = var j (flipped N j)
        · simp only [hur, ↓reduceIte, pair_var, rowCoeff_self, div_neg, div_one]
        · obtain ⟨hbu, hpu⟩ := not_basic_and_pair_ne_of_not_toggle hu hur
          rw [ite_eq_left rfl, ite_eq_right hur, dict_coeff α β N (basic_var_self N j) hbu,
            pair_var, pair_var, rowCoeff_toggle_row hpu, div_neg, div_one, neg_neg]
      · obtain ⟨hpv, hvs⟩ := pair_ne_of_basic_ne hvb hvr
        rw [ite_eq_right hvs, ite_eq_left ⟨hvb, hvr⟩]
        by_cases hur : u = var j (flipped N j)
        · rw [ite_eq_left hur, hur, dict_coeff α β N hvb (not_basic_var_not N j),
            pair_var, pair_var, rowCoeff_toggle_col hpv, div_neg, div_one]
        · obtain ⟨hbu, hpu⟩ := not_basic_and_pair_ne_of_not_toggle hu hur
          rw [ite_eq_right hur, dict_coeff α β N hvb hbu,
            dict_coeff α β N hvb (not_basic_var_not N j),
            dict_coeff α β N (basic_var_self N j) hbu, pair_var, pair_var,
            rowCoeff_toggle_other hj hpv hpu, div_neg, div_one, sub_neg_eq_add]
    · simp only [dict, hu, hv, ↓reduceIte, false_and, not_or.1 ((hbas v).not.1 hv)]

/-- Pivoting `dict α β n N` on pair `j` (when bit `j` of `N` is `0`) produces
`dict α β n (toggle N j)`. -/
theorem pivot_dict_toggle {N : ℕ} {j : Fin n} (hj : N.testBit j = false) :
    (dict α β n N : Dictionary (Fin (n + n)) K).pivot
        (var j (flipped N j)) (var j (!flipped N j)) =
      dict α β n (toggle N j) := by
  have hbas := basic_toggle_eq_pivot (n := n) N j
  have hcrs := dict_coeff_pivot_var (α := α) (β := β) N j
  have hrr : (dict α β n N : Dictionary (Fin (n + n)) K).rhs (var j (flipped N j)) =
      rowConst α β N j := by
    rw [dict_rhs α β N (basic_var_self N j), pair_var]
  have hcs : (dict α β n N : Dictionary (Fin (n + n)) K).objCoeff (var j (!flipped N j)) =
      cost α n N j := by
    rw [dict_objCoeff α β N (not_basic_var_not N j), pair_var]
  apply Dictionary.ext
  · ext v
    simp only [Dictionary.mem_pivot_basis, mem_dict_basis, hbas]
  · funext v
    simp only [Dictionary.pivot, hcrs, hrr, mem_dict_basis]
    by_cases hv : Basic (toggle N j) v
    · rw [dict_rhs α β (toggle N j) hv]
      rcases (hbas v).1 hv with rfl | ⟨hvb, hvr⟩
      · rw [ite_eq_left rfl, pair_var, rowConst_toggle (K := K) hj, ite_eq_left rfl,
          div_neg, div_one, neg_neg]
      · obtain ⟨hpv, hvs⟩ := pair_ne_of_basic_ne hvb hvr
        rw [ite_eq_right hvs, ite_eq_left ⟨hvb, hvr⟩, dict_rhs α β N hvb,
          dict_coeff α β N hvb (not_basic_var_not N j), pair_var,
          rowConst_toggle (K := K) hj, ite_eq_right hpv, div_neg, div_one, sub_neg_eq_add]
    · simp only [dict, hv, ↓reduceIte, not_or.1 ((hbas v).not.1 hv)]
  · exact pivot_dict_toggle_coeff hj
  · simp only [Dictionary.pivot, hcs, hrr, hcrs, dict_objConst,
      zVal_toggle_top (K := K) hj j.isLt, div_neg, div_one, sub_neg_eq_add]
  · funext u
    simp only [Dictionary.pivot, hcs, hcrs, mem_dict_basis, ← hbas]
    by_cases hu : Basic (toggle N j) u
    · simp only [dict, hu, ↓reduceIte]
    · rw [ite_eq_right hu, dict_objCoeff α β (toggle N j) hu]
      by_cases hur : u = var j (flipped N j)
      · rw [ite_eq_left hur, hur, pair_var, cost_toggle (K := K) hj j.isLt, ite_eq_left rfl,
          div_neg, div_one]
      · obtain ⟨hbu, hpu⟩ := not_basic_and_pair_ne_of_not_toggle hu hur
        rw [ite_eq_right hur, dict_objCoeff α β N hbu, dict_coeff α β N (basic_var_self N j) hbu,
          pair_var, cost_toggle (K := K) hj j.isLt, ite_eq_right hpu,
          div_neg, div_one, sub_neg_eq_add]

end Toggle

end Field

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β : K} {n : ℕ}

private theorem zVal_nonneg_and (hα : 0 < α) (hβ : 2 * α < β) (N k : ℕ) :
    0 ≤ zVal α β N k ∧ β * zVal α β N k ≤ β ^ k := by
  have hβpos : 0 < β := by linarith
  induction k with
  | zero => simp [zVal]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [zVal]
    split_ifs
    · have hαβ : α * zVal α β N k ≤ β * zVal α β N k :=
        mul_le_mul_of_nonneg_right (by linarith) h0
      have hαz : 0 ≤ α * (β * zVal α β N k) :=
        mul_nonneg hα.le (mul_nonneg hβpos.le h0)
      refine ⟨sub_nonneg.mpr (hαβ.trans h1), ?_⟩
      rw [pow_succ']
      linarith
    · refine ⟨mul_nonneg hα.le h0, ?_⟩
      rw [pow_succ']
      calc β * (α * zVal α β N k) = α * (β * zVal α β N k) := by ring
        _ ≤ α * β ^ k := mul_le_mul_of_nonneg_left h1 hα.le
        _ ≤ β * β ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hβpos.le k)

theorem rowConst_pos (hα : 0 < α) (hβ : 2 * α < β) (N k : ℕ) :
    0 < rowConst α β N k := by
  have hβpos : 0 < β := by linarith
  obtain ⟨-, h1⟩ := zVal_nonneg_and (K := K) hα hβ N k
  have hmul : 0 < β * rowConst α β N k := by
    have hpow : 0 < (β - 2 * α) * β ^ k := mul_pos (sub_pos.mpr hβ) (pow_pos hβpos k)
    have hmul_le : 2 * α * (β * zVal α β N k) ≤ 2 * α * β ^ k :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hcomb : β * rowConst α β N k = β * β ^ k - 2 * α * (β * zVal α β N k) := by
      unfold rowConst
      ring
    linarith
  exact pos_of_mul_pos_right hmul hβpos.le

theorem cost_pos_iff (hα : 0 < α) {N : ℕ} (hN : N < 2 ^ n) (p : Fin n) :
    0 < cost α n N p ↔ N.testBit p = false := by
  have hpow : 0 < α ^ (n - 1 - (p : ℕ)) := pow_pos hα _
  rw [cost, KleeMinty.bitSign_top hN, mul_one]
  cases h : N.testBit p
  · simp only [KleeMinty.bitSign_of_testBit_false h, mul_one, hpow]
  · simp only [KleeMinty.bitSign_of_testBit_true h, mul_neg_one, Bool.true_eq_false, iff_false,
      not_lt]
    exact (neg_neg_of_pos hpow).le

/-- At any vertex `N` with bit `j` equal to `0`, the ratio test uniquely selects the basic
variable of pair `j` to leave when `var j (!flipped N j)` enters: positivity of
`rowConst α β (toggle N j) (pair i)` directly implies strict ratio dominance. -/
theorem blandLeaving_dict (hα : 0 < α) (hβ : 2 * α < β) {N : ℕ} {j : Fin n}
    (hj : N.testBit j = false) :
    (dict α β n N : Dictionary (Fin (n + n)) K).blandLeaving (var j (!flipped N j)) =
      some (var j (flipped N j)) := by
  let r := var j (flipped N j)
  let s := var j (!flipped N j)
  have hrb := basic_var_self (n := n) N j
  have hsb := not_basic_var_not (n := n) N j
  have hcrs := dict_coeff_pivot_var (α := α) (β := β) N j
  have hratio : (dict α β n N : Dictionary (Fin (n + n)) K).ratio s r = rowConst α β N j := by
    rw [Dictionary.ratio, hcrs, dict_rhs α β N hrb, pair_var, neg_neg, div_one]
  have hlt : ∀ i, Basic N i → i ≠ r →
      (dict α β n N : Dictionary (Fin (n + n)) K).coeff i s < 0 →
      (dict α β n N : Dictionary (Fin (n + n)) K).ratio s r <
        (dict α β n N : Dictionary (Fin (n + n)) K).ratio s i := by
    intro i hi hir hneg
    rw [dict_coeff α β N hi hsb, pair_var] at hneg
    rw [hratio, Dictionary.ratio, dict_rhs α β N hi, dict_coeff α β N hi hsb, pair_var,
      lt_div_iff₀ (neg_pos.mpr hneg)]
    have hpos := rowConst_pos (K := K) hα hβ (toggle N j) (pair i)
    rw [rowConst_toggle (K := K) hj, ite_eq_right (pair_ne_of_basic_ne hi hir).1] at hpos
    linarith
  rw [Dictionary.blandLeaving_eq_some_iff, mem_dict_basis α β N]
  refine ⟨hrb, by rw [hcrs]; norm_num, fun i hi hneg => ?_, fun i hi hneg heq => ?_⟩
  · rcases eq_or_ne i r with rfl | hir
    exacts [le_rfl, (hlt i ((mem_dict_basis α β N i).mp hi) hir hneg).le]
  · rcases eq_or_ne i r with rfl | hir
    exacts [le_rfl, absurd heq (hlt i ((mem_dict_basis α β N i).mp hi) hir hneg).ne']

/-- Every dictionary `dict α β n N` is feasible when `0 < α` and `2 * α < β`. -/
theorem feasible_dict (hα : 0 < α) (hβ : 2 * α < β) (N : ℕ) :
    (dict α β n N : Dictionary (Fin (n + n)) K).Feasible :=
  fun v hv => (dict_rhs α β N ((mem_dict_basis α β N v).mp hv)).symm ▸
    (rowConst_pos (K := K) hα hβ N _).le

end Ordered

section BasisInjectivity

variable {K : Type*} [Field K] {α β : K} {n : ℕ}

/-- Distinct vertices below `2 ^ n` have distinct bases in `dict α β n`. -/
theorem eq_of_dict_basis_eq {N M : ℕ} (hN : N < 2 ^ n) (hM : M < 2 ^ n)
    (h : (dict α β n N : Dictionary (Fin (n + n)) K).basis =
      (dict α β n M : Dictionary (Fin (n + n)) K).basis) : N = M := by
  have hfl (k : ℕ) (hk : k < n) : flipped N k = flipped M k :=
    Bool.eq_iff_iff.mpr (by
      simpa [mem_dict_basis, Basic, isX_var, pair_var] using congrArg (var ⟨k, hk⟩ true ∈ ·) h)
  have hbit (d : ℕ) (hd : d ≤ n) : N.testBit (n - d) = M.testBit (n - d) := by
    induction d with
    | zero => rw [Nat.sub_zero, Nat.testBit_lt_two_pow hN, Nat.testBit_lt_two_pow hM]
    | succ d ih =>
      have hsub : n - (d + 1) + 1 = n - d := by omega
      simpa [flipped, hsub, ih (by omega)] using hfl (n - (d + 1)) (by omega)
  refine Nat.eq_of_testBit_eq fun k => ?_
  rcases lt_or_ge k n with hk | hk
  · simpa only [Nat.sub_sub_self hk.le] using hbit (n - k) (by omega)
  · rw [Nat.testBit_lt_two_pow (hN.trans_le (Nat.pow_le_pow_right two_pos hk)),
      Nat.testBit_lt_two_pow (hM.trans_le (Nat.pow_le_pow_right two_pos hk))]

end BasisInjectivity

section Program

variable {K : Type*} [Field K] (α β : K)

private theorem zVal_zero_left (k : ℕ) : (zVal α β 0 k : K) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zVal, flipped, ih]

/-- The slack dictionary of the `n`-dimensional Avis–Chvátal program is `dict α β n 0`. -/
theorem slackDictionary_avisChvatal (n : ℕ) :
    slackDictionary (avisChvatalMatrix α n) (avisChvatalRhs β n) (avisChvatalObj α n) =
      (dict α β n 0 : Dictionary (Fin (n + n)) K) := by
  have hb : ∀ v : Fin (n + n), Basic 0 v ↔ isX v = false := fun v => by
    simp only [Basic, flipped, Nat.zero_testBit, Bool.xor_false]
  have hs : ∀ k, (bitSign 0 k : K) = 1 := fun k =>
    KleeMinty.bitSign_of_testBit_false (Nat.zero_testBit k)
  apply Dictionary.ext
  · ext v
    rw [mem_dict_basis, hb]
    induction v using Fin.addCases <;>
      simp only [castAdd_notMem_slackDictionary_basis, natAdd_mem_slackDictionary_basis,
        isX_castAdd, isX_natAdd, Bool.true_eq_false]
  · funext v
    induction v using Fin.addCases <;>
      simp only [slackDictionary, dict, hb, Fin.append_left, Fin.append_right, Pi.zero_apply,
        isX_castAdd, isX_natAdd, pair_natAdd, Bool.true_eq_false, ↓reduceIte, avisChvatalRhs,
        rowConst, zVal_zero_left, mul_zero, sub_zero]
  · funext v u
    induction v using Fin.addCases with
    | left i =>
      simp only [slackDictionary, dict, hb, Fin.append_left, Pi.zero_apply, isX_castAdd,
        Bool.true_eq_false, false_and, ↓reduceIte]
    | right i =>
      induction u using Fin.addCases <;>
        simp only [slackDictionary, dict, hb, Fin.append_right, Fin.append_left, Pi.zero_apply,
          isX_natAdd, isX_castAdd, pair_natAdd, pair_castAdd, Bool.true_eq_false,
          not_false_eq_true, not_true_eq_false, and_self, and_false, ↓reduceIte,
          avisChvatalMatrix, Matrix.of_apply, rowCoeff, hs, mul_one]
      split_ifs <;> simp only [neg_mul, neg_zero]
  · simp only [slackDictionary, dict, zVal_zero_left]
  · funext u
    induction u using Fin.addCases <;>
      simp only [slackDictionary, dict, hb, Fin.append_left, Fin.append_right, Pi.zero_apply,
        isX_castAdd, isX_natAdd, pair_castAdd, Bool.true_eq_false, ↓reduceIte, avisChvatalObj,
        cost, hs, mul_one]

private theorem zVal_top_succ (n : ℕ) :
    (zVal α β (2 ^ (n + 1) - 1) (n + 1) : K) = β ^ n := by
  have h0 : ∀ k ≤ n, (zVal α β (2 ^ (n + 1) - 1) k : K) = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : k < n := Nat.lt_of_succ_le hk
      simp only [zVal, flipped, Nat.testBit_two_pow_sub_one, Nat.lt_succ_of_lt hk1,
        Nat.lt_succ_of_le hk, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
        ih hk1.le, mul_zero]
  simp only [zVal, h0 n le_rfl, flipped, Nat.testBit_two_pow_sub_one, Nat.lt_succ_self,
    lt_irrefl, decide_true, decide_false, Bool.xor_false, ↓reduceIte, mul_zero, sub_zero]

/-- Objective value of the final dictionary at vertex `2 ^ (n + 1) - 1`. -/
theorem objConst_dict_top (n : ℕ) :
    (dict α β (n + 1) (2 ^ (n + 1) - 1) : Dictionary (Fin (n + 1 + (n + 1))) K).objConst =
      β ^ n :=
  zVal_top_succ α β n

end Program

end AvisChvatal

/-! ### Klee–Minty specialization (`α = 10`, `β = 100`) and Dantzig's rule -/

namespace KleeMinty

variable {K : Type*} [Field K]

/-- The value at vertex `N` of `z_k = ∑_{j<k} 10^{k-1-j} x_j`. -/
def zVal (N : ℕ) : ℕ → K := AvisChvatal.zVal 10 100 N

/-- The constant of row `k` at vertex `N`. -/
def rowConst (N k : ℕ) : K := AvisChvatal.rowConst 10 100 N k

/-- The coefficient of the nonbasic variable of pair `p` in the row of pair `k`. -/
def rowCoeff (N k p : ℕ) : K := AvisChvatal.rowCoeff 10 N k p

/-- The reduced cost of the nonbasic variable of pair `p`. -/
def cost (n N p : ℕ) : K := AvisChvatal.cost 10 n N p

variable {n : ℕ}

variable (n) in
/-- The dictionary at vertex `N` of the `n`-dimensional Klee–Minty program: the `(α, β) = (10, 100)`
specialization of `AvisChvatal.dict`. -/
def dict (N : ℕ) : Dictionary (Fin (n + n)) K := AvisChvatal.dict 10 100 n N

theorem mem_dict_basis {N : ℕ} {v : Fin (n + n)} :
    v ∈ (dict n N : Dictionary (Fin (n + n)) K).basis ↔ Basic N v :=
  AvisChvatal.mem_dict_basis 10 100 N v

theorem dict_rhs {N : ℕ} {v : Fin (n + n)} (h : Basic N v) :
    (dict n N : Dictionary (Fin (n + n)) K).rhs v = rowConst N (pair v) :=
  AvisChvatal.dict_rhs 10 100 N h

theorem dict_coeff {N : ℕ} {v u : Fin (n + n)} (hv : Basic N v) (hu : ¬Basic N u) :
    (dict n N : Dictionary (Fin (n + n)) K).coeff v u = rowCoeff N (pair v) (pair u) :=
  AvisChvatal.dict_coeff 10 100 N hv hu

theorem dict_objCoeff {N : ℕ} {u : Fin (n + n)} (hu : ¬Basic N u) :
    (dict n N : Dictionary (Fin (n + n)) K).objCoeff u = cost n N (pair u) :=
  AvisChvatal.dict_objCoeff 10 100 N hu

/-- **The pivot step**: at the lowest zero bit `j` of `N`, pivoting `dict n N` on the leaving
basic variable of pair `j` and the entering nonbasic variable of pair `j` yields `dict n (N + 1)`.
-/
theorem pivot_dict {N : ℕ} {j : Fin n} (hj : N.testBit j = false)
    (hlow : ∀ l < (j : ℕ), N.testBit l = true) :
    (dict n N : Dictionary (Fin (n + n)) K).pivot (var j (flipped N j)) (var j (!flipped N j)) =
      dict n (N + 1) := by
  rw [← AvisChvatal.toggle_of_lowest_zero hj hlow]
  exact AvisChvatal.pivot_dict_toggle hj

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem bitSign_le_one (N k : ℕ) : (bitSign N k : K) ≤ 1 := by
  unfold bitSign
  split_ifs <;> norm_num

/-- At vertex `N < 2 ^ n - 1` with lowest zero bit `j`, Dantzig's rule enters the nonbasic
variable of pair `j`: its reduced cost `10 ^ (n - 1 - j)` is the unique largest one. -/
theorem dantzigEntering_dict {N : ℕ} (hN : N < 2 ^ n) {j : Fin n} (hj : N.testBit j = false)
    (hlow : ∀ l < (j : ℕ), N.testBit l = true) :
    (dict n N : Dictionary (Fin (n + n)) K).dantzigEntering = some (var j (!flipped N j)) := by
  have hsb := not_basic_var_not (n := n) N j
  have hcs : (dict n N : Dictionary (Fin (n + n)) K).objCoeff (var j (!flipped N j)) =
      10 ^ (n - 1 - j) := by
    rw [dict_objCoeff hsb, pair_var, cost, AvisChvatal.cost, bitSign_of_testBit_false hj,
      bitSign_top hN, mul_one, mul_one]
  have hlt : ∀ u, ¬Basic N u → u ≠ var j (!flipped N j) →
      (dict n N : Dictionary (Fin (n + n)) K).objCoeff u <
        (dict n N : Dictionary (Fin (n + n)) K).objCoeff (var j (!flipped N j)) := by
    intro u hu hus
    rw [hcs, dict_objCoeff hu, cost, AvisChvatal.cost, bitSign_top hN, mul_one]
    have hpj : pair u ≠ j := fun h => hus (eq_var_not_iff.2 ⟨h, hu⟩)
    have hp := (pair u).isLt
    rcases lt_or_gt_of_ne (fun e => hpj (Fin.ext e)) with h | h
    · rw [bitSign_of_testBit_true (hlow _ h), mul_neg_one]
      exact (neg_neg_of_pos (by positivity)).trans (by positivity)
    · exact (mul_le_of_le_one_right (by positivity) (bitSign_le_one _ _)).trans_lt
        (pow_lt_pow_right₀ (by norm_num) (by omega))
  rw [Dictionary.dantzigEntering_eq_some_iff, mem_dict_basis]
  refine ⟨hsb, by rw [hcs]; positivity, fun u hu => ?_, fun u hu heq => ?_⟩
  · rcases eq_or_ne u (var j (!flipped N j)) with rfl | hus
    exacts [le_rfl, (hlt u (mem_dict_basis.not.mp hu) hus).le]
  · rcases eq_or_ne u (var j (!flipped N j)) with rfl | hus
    exacts [le_rfl, absurd heq (hlt u (mem_dict_basis.not.mp hu) hus).ne]

/-- At vertex `N` with bit `j` equal to `0`, the ratio test leaves the basic variable of pair `j`:
its ratio is strictly smallest. -/
theorem blandLeaving_dict {N : ℕ} {j : Fin n} (hj : N.testBit j = false) :
    (dict n N : Dictionary (Fin (n + n)) K).blandLeaving (var j (!flipped N j)) =
      some (var j (flipped N j)) :=
  AvisChvatal.blandLeaving_dict (α := 10) (β := 100) (by norm_num) (by norm_num) hj

/-- Below the last vertex, one step of Dantzig's rule moves from vertex `N` to vertex `N + 1`. -/
theorem dantzigStep_dict {N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ r s, (dict n N : Dictionary (Fin (n + n)) K).dantzigStep = .pivot r s ∧
      (dict n N : Dictionary (Fin (n + n)) K).pivot r s = dict n (N + 1) := by
  obtain ⟨j, hjn, hj, hlow⟩ := Nat.exists_lowest_zero hN
  refine ⟨var ⟨j, hjn⟩ (flipped N j), var ⟨j, hjn⟩ (!flipped N j), ?_,
    pivot_dict (j := ⟨j, hjn⟩) hj hlow⟩
  rw [Dictionary.dantzigStep_eq_pivot_iff]
  exact ⟨dantzigEntering_dict (by omega) (j := ⟨j, hjn⟩) hj hlow,
    blandLeaving_dict (j := ⟨j, hjn⟩) hj⟩

/-- At the last vertex `2 ^ n - 1` no reduced cost is positive, so Dantzig's rule stops. -/
theorem dantzigStep_dict_top :
    (dict n (2 ^ n - 1) : Dictionary (Fin (n + n)) K).dantzigStep = .optimal := by
  rw [Dictionary.dantzigStep_eq_optimal_iff, Dictionary.dantzigEntering_eq_none_iff]
  intro u hu
  rw [dict_objCoeff (mem_dict_basis.not.mp hu), cost, AvisChvatal.cost,
    bitSign_of_testBit_true (by simp), bitSign_of_testBit_false (by simp), mul_neg_one, mul_one]
  exact neg_nonpos.mpr (by positivity)

/-- **The run of Dantzig's rule from vertex `N`**: after `f` pivots it is at vertex `N + f`, and
it stops at the last vertex `2 ^ n - 1`. -/
theorem dantzigRun_dict {N : ℕ} (hN : N ≤ 2 ^ n - 1) (f : ℕ) :
    (dict n N : Dictionary (Fin (n + n)) K).dantzigRun f =
      if N + f < 2 ^ n - 1 then .outOfFuel (dict n (N + f)) else .optimal (dict n (2 ^ n - 1)) := by
  induction f generalizing N with
  | zero =>
    rcases hN.lt_or_eq with h | rfl
    · obtain ⟨r, s, hstep, -⟩ := dantzigStep_dict (K := K) h
      simp only [Dictionary.dantzigRun, Dictionary.runWith, hstep, add_zero, h, ↓reduceIte]
    · simp only [Dictionary.dantzigRun, Dictionary.runWith, dantzigStep_dict_top, add_zero,
        lt_irrefl, ↓reduceIte]
  | succ f ih =>
    rcases hN.lt_or_eq with h | rfl
    · obtain ⟨r, s, hstep, hpiv⟩ := dantzigStep_dict (K := K) h
      simp only [Dictionary.dantzigRun, Dictionary.runWith, hstep, hpiv] at ih ⊢
      rw [ih (by omega), Nat.add_assoc, Nat.add_comm 1 f]
    · simp only [Dictionary.dantzigRun, Dictionary.runWith, dantzigStep_dict_top]
      rw [ite_eq_right (by omega)]

theorem objConst_dict_lt {N : ℕ} (hN : N < 2 ^ n - 1) :
    (dict n N : Dictionary (Fin (n + n)) K).objConst < (dict n (N + 1)).objConst := by
  obtain ⟨j, hjn, hj, hlow⟩ := Nat.exists_lowest_zero hN
  rw [← AvisChvatal.toggle_of_lowest_zero hj hlow, dict, dict, AvisChvatal.dict_objConst,
    AvisChvatal.dict_objConst, AvisChvatal.zVal_toggle_top hj hjn]
  have hc : 0 < AvisChvatal.cost (10 : K) n N j :=
    (AvisChvatal.cost_pos_iff (by norm_num) (by omega) ⟨j, hjn⟩).2 hj
  exact lt_add_of_pos_right _
    (mul_pos hc (AvisChvatal.rowConst_pos (by norm_num) (by norm_num) N j))

/-- Every dictionary `dict n N` is feasible. -/
theorem feasible_dict (N : ℕ) : (dict n N : Dictionary (Fin (n + n)) K).Feasible :=
  AvisChvatal.feasible_dict (α := 10) (β := 100) (by norm_num) (by norm_num) N

/-- The objective strictly increases along the run: the vertices `0, …, 2 ^ n - 1` have
distinct objective values. -/
theorem objConst_dict_lt_of_lt {N M : ℕ} (hNM : N < M) (hM : M ≤ 2 ^ n - 1) :
    (dict n N : Dictionary (Fin (n + n)) K).objConst < (dict n M).objConst := by
  induction M, hNM using Nat.le_induction with
  | base => exact objConst_dict_lt (by omega)
  | succ M hNM ih => exact (ih (by omega)).trans (objConst_dict_lt (by omega))

end Ordered

/-- The bases of the dictionaries `dict n N`, `N < 2 ^ n`, are pairwise distinct. -/
theorem eq_of_dict_basis_eq {N M : ℕ} (hN : N < 2 ^ n) (hM : M < 2 ^ n)
    (h : (dict n N : Dictionary (Fin (n + n)) K).basis =
      (dict n M : Dictionary (Fin (n + n)) K).basis) : N = M :=
  AvisChvatal.eq_of_dict_basis_eq (α := 10) (β := 100) hN hM h

theorem slackDictionary_kleeMinty :
    slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) =
      (dict n 0 : Dictionary (Fin (n + n)) K) :=
  AvisChvatal.slackDictionary_avisChvatal 10 100 n

/-- The objective value at the last vertex of the `(n + 1)`-dimensional program is `100 ^ n`. -/
theorem objConst_dict_top :
    (dict (n + 1) (2 ^ (n + 1) - 1) : Dictionary (Fin (n + 1 + (n + 1))) K).objConst = 100 ^ n :=
  AvisChvatal.objConst_dict_top 10 100 n

end KleeMinty

open KleeMinty

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Klee–Minty**: on the `n`-dimensional Klee–Minty program, started from its slack dictionary,
the simplex method with Dantzig's rule runs out of fuel after `f < 2 ^ n - 1` pivots and stops at
an optimal dictionary after exactly `2 ^ n - 1` pivots. -/
theorem dantzigRun_kleeMinty (n f : ℕ) :
    (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) :
        Dictionary (Fin (n + n)) K).dantzigRun f =
      if f < 2 ^ n - 1 then .outOfFuel (dict n f) else .optimal (dict n (2 ^ n - 1)) := by
  rw [slackDictionary_kleeMinty, dantzigRun_dict (Nat.zero_le _), zero_add]

/-- **Dantzig's rule makes exactly `2 ^ n - 1` pivots on the `n`-dimensional Klee–Minty
program**: a run with fuel `f` runs out of fuel iff `f < 2 ^ n - 1`; otherwise it stops at an
optimal dictionary (`dantzigRun_kleeMinty`). -/
theorem exists_dantzigRun_kleeMinty_eq_outOfFuel_iff (n f : ℕ) :
    (∃ D, (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n) (kleeMintyObj n) :
        Dictionary (Fin (n + n)) K).dantzigRun f = .outOfFuel D) ↔ f < 2 ^ n - 1 := by
  rw [dantzigRun_kleeMinty]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, hD⟩ => hD.elim, fun h' => absurd h' h⟩

/-- **The Klee–Minty optimum**: the maximum of the `(n + 1)`-dimensional Klee–Minty program is
`100 ^ n`, as certified by the final dictionary of the run of Dantzig's rule. -/
theorem isGreatest_kleeMinty (n : ℕ) :
    IsGreatest ((kleeMintyObj (n + 1) ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ kleeMintyMatrix (n + 1) *ᵥ x ≤ kleeMintyRhs (n + 1)}) (100 ^ n : K) := by
  set S : Dictionary (Fin (n + 1 + (n + 1))) K :=
    slackDictionary (kleeMintyMatrix (n + 1)) (kleeMintyRhs (n + 1)) (kleeMintyObj (n + 1))
  have hS : S.Feasible := (feasible_slackDictionary_iff _ _ _).2 fun i => by
    simp only [Pi.zero_apply, kleeMintyRhs, avisChvatalRhs]
    positivity
  have hrun := dantzigRun_kleeMinty (K := K) (n + 1) (2 ^ (n + 1) - 1)
  rw [ite_eq_right (lt_irrefl _)] at hrun
  obtain ⟨h1, h2, -, h4⟩ := S.dantzigRun_eq_optimal hS hrun
  rw [← image_value_slackDictionary, S.image_value_feasibleSet_eq h1, ← objConst_dict_top]
  exact (dict (n + 1) (2 ^ (n + 1) - 1) : Dictionary _ K).isGreatest_value h2 h4

end Cslib.Algorithms.Lean.Simplex
