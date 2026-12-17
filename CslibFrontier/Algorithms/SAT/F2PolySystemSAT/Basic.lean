/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `𝔽₂` Polynomial Systems, Variable Splits, and LPTWY Complexity Bounds

Foundational definitions for the Lokshtanov–Paturi–Tamaki–Williams–Yu (`LPTWY`) sub-`2 ^ n`
randomized satisfiability algorithm over `GF(2)` ([LokshtanovPaturiTamakiWilliamsYu2017]):

1. **Syntactic multilinear `𝔽₂` polynomial systems (`F2Poly`, `F2PolySystem`):** computable lists
   of monomials in `List (List (Fin n))` supporting exact syntactic size `F2PolySystem.syntaxSize`
   and flat Word-RAM input encoding `encodeLptwyInput`.
2. **Suffix-block split and binomial budget (`lptwyBlock`):** explicit split `n₂ = lptwyBlock n d`
   guaranteeing `(∑_{j ≤ min K n₁} C(n₁, j)) * 2 ^ n₂ ≤ 2 ^ n₁` for `K = (n₂ + 3) * d` and
   asymptotic linear lower bounds `n / (6 * d)` (`d ≥ 1`) and `n / (5 * d)` (`d ≥ 2`).
3. **Word-RAM resource bounds and sub-`2 ^ n` asymptotics (`lptwyWordBound`, `lptwyWordRAMTime`,
   `lptwyRandCalls`):** explicit and asymptotic exponential saving
   `lptwyWordRAMTime d reps sys < 2 ^ (n - n / (12 * max d 1))` for polynomial-size systems.

## Main definitions

* `Cslib.Algorithms.SAT.F2Poly`, `Cslib.Algorithms.SAT.F2PolySystem`: explicit multilinear `𝔽₂`
  polynomials and systems (`eval`, `degreeBound`, `totalLiterals`, `Satisfies`, `IsSatisfiable`,
  `syntaxSize`).
* `Cslib.Algorithms.SAT.lptwyBlock`: LPTWY suffix-block size `n₂ = lptwyBlock n d`.
* `Cslib.Algorithms.SAT.encodeLptwyInput`, `Cslib.Algorithms.SAT.lptwyWordBound`,
  `Cslib.Algorithms.SAT.lptwyWordRAMTime`, `Cslib.Algorithms.SAT.lptwyRandCalls`: flat Word-RAM
  input encoding and word/time/entropy bounds.

## Main results

* `Cslib.Algorithms.SAT.lptwyBlock_ge_div_six_mul`,
  `Cslib.Algorithms.SAT.lptwyBlock_ge_div_five_mul`: linear lower bounds on `lptwyBlock n d`.
* `Cslib.Algorithms.SAT.lptwyWordRAMTime_lt_two_pow`: explicit `2 ^ n` Word-RAM time upper bound
  when the polynomial overhead is bounded by `2 ^ (lptwyBlock n d)`.

## Implementation notes

* `F2Poly` stores monomials as `List (List (Fin n))` rather than `Finset (Finset (Fin n))` so that
  `syntaxSize` and `encodeLptwyInput` compute directly without canonical-ordering overhead.
* Shared internal helpers for sibling submodules live in `Cslib.Algorithms.SAT.LptwyInternal` so
  that opening `Cslib.Algorithms.SAT` exposes only the headline API.

## References

* [D. Lokshtanov, R. Paturi, S. Tamaki, R. R. Williams, H. Yu, *Beating Brute Force for Systems of
  Polynomial Equations over Finite Fields*][LokshtanovPaturiTamakiWilliamsYu2017]
-/

public section

namespace Cslib.Algorithms.SAT

open Cslib Finset
open scoped BigOperators

/-! ### Explicit `𝔽₂` Multilinear Polynomials and Systems -/

/-- A multilinear polynomial over `𝔽₂` in `n` variables given as a list of monomials, where each
monomial is a list of variable indices (`Fin n`). Repeated monomials cancel modulo `2`, and
repeated variable indices inside a monomial are idempotent (`xᵢ² = xᵢ`). -/
structure F2Poly (n : ℕ) where
  /-- List of monomials, each a list of variable indices in `Fin n`. -/
  monomials : List (List (Fin n))
  deriving DecidableEq, Inhabited, Repr

namespace F2Poly

variable {n : ℕ}

/-- Evaluate a single monomial `mono` on `x : BitString n` in `ZMod 2`. -/
@[expose] def evalMono (mono : List (Fin n)) (x : BitString n) : ZMod 2 :=
  if mono.all (fun i => x i) then 1 else 0

/-- Evaluate an explicit `𝔽₂` polynomial `p` on `x : BitString n`. -/
@[expose] def eval (p : F2Poly n) (x : BitString n) : ZMod 2 :=
  (p.monomials.map fun mono => if mono.all (fun i => x i) then 1 else 0).sum

/-- Syntactic degree bound: every monomial of `p` lists at most `d` variables. -/
@[expose] def degreeBound (p : F2Poly n) (d : ℕ) : Prop :=
  ∀ mono ∈ p.monomials, mono.length ≤ d

/-- Total number of variable occurrences across all monomials of `p`. -/
@[expose] def totalLiterals (p : F2Poly n) : ℕ :=
  (p.monomials.map List.length).sum

end F2Poly

/-- A system of `m` explicit `𝔽₂` polynomials in `n` variables. -/
structure F2PolySystem (n m : ℕ) where
  /-- The `m` polynomial equations `polys i = 0`. -/
  polys : Fin m → F2Poly n

namespace F2PolySystem

variable {n m : ℕ}

/-- `x : BitString n` satisfies `sys` iff every polynomial `sys.polys i` vanishes at `x`. -/
@[expose] def Satisfies (sys : F2PolySystem n m) (x : BitString n) : Prop :=
  ∀ i : Fin m, (sys.polys i).eval x = 0

instance instDecidableSatisfies (sys : F2PolySystem n m) (x : BitString n) :
    Decidable (sys.Satisfies x) :=
  Fintype.decidableForallFintype

/-- `sys` is satisfiable iff there exists a common root `x : BitString n`. -/
@[expose] def IsSatisfiable (sys : F2PolySystem n m) : Prop :=
  ∃ x : BitString n, sys.Satisfies x

instance instDecidableIsSatisfiable (sys : F2PolySystem n m) :
    Decidable sys.IsSatisfiable :=
  Fintype.decidableExistsFintype

/-- Uniform syntactic degree bound `d` across all polynomials in `sys`. -/
@[expose] def degreeBound (sys : F2PolySystem n m) (d : ℕ) : Prop :=
  ∀ i : Fin m, (sys.polys i).degreeBound d

/-- Combined syntactic size of `sys`: `m + totalMonomials + totalLiterals`. -/
@[expose] def syntaxSize (sys : F2PolySystem n m) : ℕ :=
  m + (∑ i : Fin m, (sys.polys i).monomials.length) + ∑ i : Fin m, (sys.polys i).totalLiterals

/-- Exact solution-indicator polynomial `∏ i, (1 + P_i(x))` over `ZMod 2`. -/
@[expose] def solutionIndicator (sys : F2PolySystem n m) (x : BitString n) : ZMod 2 :=
  ∏ i : Fin m, (1 + (sys.polys i).eval x)

/-- `solutionIndicator sys x` equals `1` if `sys.Satisfies x` and `0` otherwise. -/
theorem solutionIndicator_eq_ite (sys : F2PolySystem n m) (x : BitString n) :
    sys.solutionIndicator x = if sys.Satisfies x then 1 else 0 := by
  split_ifs with hs
  · exact Finset.prod_eq_one fun i _ => by rw [hs i, add_zero]
  · unfold Satisfies at hs
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hi1 : (sys.polys i).eval x = 1 := ZMod.eq_one_of_ne_zero hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi1]
    decide

end F2PolySystem

/-! ### LPTWY Suffix-Block Parameter and Linear Lower Bounds -/

/-- **LPTWY suffix-block size `n₂`:** chosen explicitly so that `K = (n₂ + 3) * d` satisfies
`(∑_{j ≤ K} C(n - n₂, j)) * 2 ^ n₂ ≤ 2 ^ (n - n₂)` unconditionally for all `n` and `d`, while
achieving `n₂ ≥ n / (6 * d)` for all `d ≥ 1` (`n ≥ 108 * d + 12`) and `n₂ ≥ n / (5 * d)` for all
`d ≥ 2` (`n ≥ 65 * d`). -/
@[expose] def lptwyBlock (n d : ℕ) : ℕ :=
  if 18 * d + 2 ≤ 2 * n then (2 * n - (18 * d + 2)) / (6 * d + 5) else 0

private theorem le_lptwyBlock_of_mul_le {n d q : ℕ}
    (h : q * (6 * d + 5) + (18 * d + 2) ≤ 2 * n) : q ≤ lptwyBlock n d := by
  have hcond : 18 * d + 2 ≤ 2 * n := by omega
  rw [lptwyBlock, ite_eq_left hcond]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Lower bound `lptwyBlock n d ≥ n / (6 * d)` for all `d ≥ 1` and `n ≥ 108 * d + 12`. -/
theorem lptwyBlock_ge_div_six_mul {n d : ℕ} (hd : 1 ≤ d) (hn : 108 * d + 12 ≤ n) :
    n / (6 * d) ≤ lptwyBlock n d := by
  refine le_lptwyBlock_of_mul_le ?_
  set q := n / (6 * d)
  have h1 : q * (6 * d) ≤ n := Nat.div_mul_le_self n (6 * d)
  have h6q : 6 * q ≤ n := by
    have hq6 : q * 6 ≤ q * (6 * d) := Nat.mul_le_mul_left q (by omega)
    linarith
  have h5q : 6 * (q * 5) ≤ 5 * n := by linarith
  have h5q_le : q * 5 + (18 * d + 2) ≤ n := by omega
  have hexp : q * (6 * d + 5) = q * (6 * d) + q * 5 := by ring
  omega

/-- Lower bound `lptwyBlock n d ≥ n / (5 * d)` for all `d ≥ 2` and `n ≥ 65 * d`. -/
theorem lptwyBlock_ge_div_five_mul {n d : ℕ} (hd : 2 ≤ d) (hn : 65 * d ≤ n) :
    n / (5 * d) ≤ lptwyBlock n d := by
  refine le_lptwyBlock_of_mul_le ?_
  set q := n / (5 * d)
  have hq : q * (5 * d) ≤ n := Nat.div_mul_le_self n (5 * d)
  have h10 : 10 * d * q ≤ 2 * n := by linarith
  have hqge : 13 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hmargin : 18 * d + 2 ≤ (4 * d - 5) * q :=
    (by omega : 18 * d + 2 ≤ (4 * d - 5) * 13).trans (Nat.mul_le_mul_left _ hqge)
  have hcoeff : 6 * d + 5 + (4 * d - 5) = 10 * d := by omega
  have hsum : (6 * d + 5) * q + (4 * d - 5) * q = 10 * d * q := by
    rw [← Nat.add_mul, hcoeff]
  have hcomm : q * (6 * d + 5) = (6 * d + 5) * q := Nat.mul_comm _ _
  omega

/-! ### Shared Internal Helpers (`LptwyInternal`) -/

namespace LptwyInternal

/-- Addition in `ZMod 2` corresponds to bitwise XOR on `.val`. -/
theorem zmod2_val_add_eq_xor (a b : ZMod 2) : (a + b).val = a.val ^^^ b.val := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;> decide

/-- Multiplication in `ZMod 2` corresponds to bitwise AND on `.val`. -/
theorem zmod2_val_mul_eq_and (a b : ZMod 2) : (a * b).val = a.val &&& b.val := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;> decide

/-- Every element of `ZMod 2` has `.val ≤ 1`. -/
theorem zmod2_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

/-- Index `⟨k, hk⟩` is not among indices strictly below `k`. -/
theorem notMem_fin_filter_lt {m k : ℕ} (hk : k < m) :
    (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter fun i : Fin m => i.val < k := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Filtering `Fin m` by `i.val < m` returns `Finset.univ`. -/
theorem fin_filter_lt_full (m : ℕ) :
    (Finset.univ.filter fun i : Fin m => i.val < m) = Finset.univ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]

/-! #### Variable splitting (`splitJoin`) -/

section Split

variable {n₁ n₂ n : ℕ}

/-- Combine an `n₁`-bit prefix `x` and an `n₂`-bit suffix `y` into an `n`-bit string when
`n₁ + n₂ = n`, placing `x` on coordinates `< n₁` and `y` on coordinates `≥ n₁`. -/
@[expose] def splitJoin (h : n₁ + n₂ = n) (x : BitString n₁) (y : BitString n₂) : BitString n :=
  fun i =>
    if hi : i.val < n₁ then x ⟨i.val, hi⟩
    else y ⟨i.val - n₁, by omega⟩

end Split

/-! #### Binomial-tail budget and prefix-block helpers -/

/-- Elementary `5 ^ n ≤ 2 ^ ((7 * n + 2) / 3)` bound derived from `5 ^ 3 = 125 < 128 = 2 ^ 7`. -/
private theorem five_pow_le_two_pow (n : ℕ) : 5 ^ n ≤ 2 ^ ((7 * n + 2) / 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  set q := n / 3
  set r := n % 3
  have h125 : 5 ^ (3 * q) ≤ 2 ^ (7 * q) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5 ^ 3 ≤ 2 ^ 7) q
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · have hn : n = 3 * q := by omega
    have hq : (7 * (3 * q) + 2) / 3 = 7 * q := by omega
    rw [hn, hq]
    exact h125
  · have hn : n = 3 * q + 1 := by omega
    have hq : (7 * (3 * q + 1) + 2) / 3 = 7 * q + 3 := by omega
    rw [hn, pow_succ, hq, pow_add]
    exact Nat.mul_le_mul h125 (by decide : 5 ≤ 2 ^ 3)
  · have hn : n = 3 * q + 2 := by omega
    have hq : (7 * (3 * q + 2) + 2) / 3 = 7 * q + 5 := by omega
    rw [hn, pow_add, hq, pow_add]
    exact Nat.mul_le_mul h125 (by decide : 5 ^ 2 ≤ 2 ^ 5)

/-- **Pure-`ℕ` exponential binomial budget:** whenever `6 * K + 3 * n₂ + 2 ≤ 2 * n₁`,
`(∑_{j ≤ K} C(n₁, j)) * 2 ^ n₂ ≤ 2 ^ n₁`. -/
private theorem sum_choose_mul_two_pow_le {n₁ n₂ K : ℕ} (h : 6 * K + 3 * n₂ + 2 ≤ 2 * n₁) :
    (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 2 ^ n₂ ≤ 2 ^ n₁ := by
  have h4pos : 0 < 4 ^ n₁ := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h4pos
  have h1 : (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 4 ^ n₁ ≤ 4 ^ K * 5 ^ n₁ :=
    Cslib.sum_range_choose_mul_pow_le 4 n₁ K (by decide)
  have h2 := Nat.mul_le_mul_left (4 ^ K) (five_pow_le_two_pow n₁)
  have hexp : 2 * K + (7 * n₁ + 2) / 3 + n₂ ≤ n₁ + 2 * n₁ := by omega
  calc (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 2 ^ n₂ * 4 ^ n₁
      = ((∑ j ∈ Finset.range (K + 1), n₁.choose j) * 4 ^ n₁) * 2 ^ n₂ := by ring
    _ ≤ (4 ^ K * 5 ^ n₁) * 2 ^ n₂ := Nat.mul_le_mul_right _ h1
    _ ≤ (4 ^ K * 2 ^ ((7 * n₁ + 2) / 3)) * 2 ^ n₂ := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (2 * K + (7 * n₁ + 2) / 3 + n₂) := by
        rw [pow_add, pow_add, pow_mul]
        norm_num
    _ ≤ 2 ^ (n₁ + 2 * n₁) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2 ^ n₁ * 4 ^ n₁ := by
        rw [pow_add, pow_mul]
        norm_num

/-- `2 * lptwyBlock n d ≤ n` for every `n d : ℕ`, so `n₂ ≤ n₁ = n - n₂`. -/
theorem two_mul_lptwyBlock_le (n d : ℕ) : 2 * lptwyBlock n d ≤ n := by
  unfold lptwyBlock
  split_ifs with h
  · have hmul := Nat.div_mul_le_self (2 * n - (18 * d + 2)) (6 * d + 5)
    have h4 : 4 * ((2 * n - (18 * d + 2)) / (6 * d + 5)) ≤
        ((2 * n - (18 * d + 2)) / (6 * d + 5)) * (6 * d + 5) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · omega

/-- `lptwyBlock n d ≤ n` for every `n d : ℕ`. -/
theorem lptwyBlock_le (n d : ℕ) : lptwyBlock n d ≤ n := by
  have h2 := two_mul_lptwyBlock_le n d
  omega

/-- `(n - lptwyBlock n d) + lptwyBlock n d = n`. -/
theorem lptwyPrefix_add_block (n d : ℕ) : (n - lptwyBlock n d) + lptwyBlock n d = n :=
  Nat.sub_add_cancel (lptwyBlock_le n d)

/-- `lptwyBlock n d ≤ n - lptwyBlock n d`. -/
theorem lptwyBlock_le_prefix (n d : ℕ) : lptwyBlock n d ≤ n - lptwyBlock n d := by
  have h2 := two_mul_lptwyBlock_le n d
  omega

/-- `2 ^ lptwyBlock n d ≤ 2 ^ (n - lptwyBlock n d)`. -/
theorem two_pow_lptwyBlock_le_prefix (n d : ℕ) :
    2 ^ lptwyBlock n d ≤ 2 ^ (n - lptwyBlock n d) :=
  Nat.pow_le_pow_right (by decide) (lptwyBlock_le_prefix n d)

/-- **Unconditional LPTWY binomial budget:** for EVERY `n d : ℕ`, letting
`n₂ = lptwyBlock n d`, `n₁ = n - n₂`, and `K = (n₂ + 3) * d`, we have
`(∑_{j ≤ min K n₁} C(n₁, j)) * 2 ^ n₂ ≤ 2 ^ n₁`. -/
theorem lptwy_binomial_budget (n d : ℕ) :
    (∑ j ∈ Finset.range (min ((lptwyBlock n d + 3) * d) (n - lptwyBlock n d) + 1),
      (n - lptwyBlock n d).choose j) * 2 ^ lptwyBlock n d ≤ 2 ^ (n - lptwyBlock n d) := by
  set n₂ := lptwyBlock n d with hn₂_def
  set n₁ := n - n₂
  set K := (n₂ + 3) * d
  by_cases hn₂0 : n₂ = 0
  · simp only [hn₂0, pow_zero, mul_one]
    calc ∑ j ∈ Finset.range (min K n₁ + 1), n₁.choose j
        ≤ ∑ j ∈ Finset.range (n₁ + 1), n₁.choose j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 2 ^ n₁ := Nat.sum_range_choose n₁
  · have hcond : 18 * d + 2 ≤ 2 * n := by
      by_contra hnc
      have h0 : n₂ = 0 := by simp only [hn₂_def, lptwyBlock, hnc, ↓reduceIte]
      exact hn₂0 h0
    have hmul : n₂ * (6 * d + 5) ≤ 2 * n - (18 * d + 2) := by
      rw [hn₂_def, lptwyBlock, ite_eq_left hcond]
      exact Nat.div_mul_le_self _ _
    have h6K : 6 * K + 3 * n₂ + 2 ≤ 2 * n₁ := by
      have hle := lptwyBlock_le n d
      have hmul' : 6 * (n₂ * d) + 5 * n₂ ≤ 2 * n - (18 * d + 2) := by linarith
      have hK_eq : 6 * K = 6 * (n₂ * d) + 18 * d := by
        dsimp only [K]
        ring
      omega
    have hKn₁ : K ≤ n₁ := by omega
    rw [Nat.min_eq_left hKn₁]
    exact sum_choose_mul_two_pow_le h6K

/-! #### Flat Word-RAM encoding helpers -/

/-- Flat Word-RAM encoding of a single monomial: `[mono.length] ++ mono.map Fin.val`. -/
@[expose] def encodeMono {n : ℕ} (mono : List (Fin n)) : List ℕ :=
  mono.length :: mono.map Fin.val

/-- Flat Word-RAM encoding of a single `F2Poly n`: `[p.monomials.length] ++ flatMap encodeMono`. -/
@[expose] def encodePoly {n : ℕ} (p : F2Poly n) : List ℕ :=
  p.monomials.length :: p.monomials.flatMap encodeMono

/-- Flat Word-RAM encoding of all `m` polynomials in `sys`. -/
@[expose] def encodePolys {n m : ℕ} (sys : F2PolySystem n m) : List ℕ :=
  (List.finRange m).flatMap fun i => encodePoly (sys.polys i)

/-- Exact word length of `encodePoly p`. -/
theorem length_encodePoly {n : ℕ} (p : F2Poly n) :
    (encodePoly p).length = 1 + p.monomials.length + p.totalLiterals := by
  have hfn : (fun m : List (Fin n) => (encodeMono m).length) = fun m => 1 + m.length := by
    funext m
    simp only [encodeMono, List.length_cons, List.length_map, Nat.add_comm]
  rw [encodePoly, List.length_cons, List.length_flatMap, hfn, List.sum_map_add, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, F2Poly.totalLiterals]
  omega

/-- Exact word length of `encodePolys sys`. -/
theorem length_encodePolys {n m : ℕ} (sys : F2PolySystem n m) :
    (encodePolys sys).length = sys.syntaxSize := by
  unfold encodePolys F2PolySystem.syntaxSize
  rw [List.length_flatMap]
  have hsum :
      (List.map (fun i : Fin m => (encodePoly (sys.polys i)).length) (List.finRange m)).sum =
      ∑ i : Fin m, (1 + (sys.polys i).monomials.length + (sys.polys i).totalLiterals) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange m)]
    have hto : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
      ext i
      simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
    rw [hto]
    exact Finset.sum_congr rfl fun i _ => length_encodePoly (sys.polys i)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end LptwyInternal

/-! ### Flat Word-RAM Input Encoding and Sub-`2 ^ n` Complexity Bounds -/

section Bounds

variable {n m : ℕ}

/-- Complete flat Word-RAM input for `reps`-round LPTWY on `sys` at degree bound `d`:
`[n, d, m, reps] ++ encodePolys sys`. -/
@[expose] def encodeLptwyInput (d reps : ℕ) (sys : F2PolySystem n m) : List ℕ :=
  n :: d :: m :: reps ::
    (List.finRange m).flatMap fun i =>
      (sys.polys i).monomials.length ::
        (sys.polys i).monomials.flatMap fun mono => mono.length :: mono.map Fin.val

/-- Exact word length of `encodeLptwyInput d reps sys`. -/
theorem LptwyInternal.length_encodeLptwyInput (d reps : ℕ) (sys : F2PolySystem n m) :
    (encodeLptwyInput d reps sys).length = 4 + sys.syntaxSize := by
  change (n :: d :: m :: reps :: LptwyInternal.encodePolys sys).length = 4 + sys.syntaxSize
  simp only [List.length_cons, LptwyInternal.length_encodePolys]
  omega

/-- Sufficient word-width envelope for `lptwyProgram` (`O(n₁ + log(sysSize + m + d + reps + 2))`
word bits suffice). -/
@[expose] def lptwyWordBound (d reps : ℕ) (sys : F2PolySystem n m) : ℕ :=
  4 * (sys.syntaxSize + 2 ^ (n - lptwyBlock n d) + (lptwyBlock n d + 3) * m +
    (lptwyBlock n d + 3) * d + 2 * n + 18 * d + reps + 64)

/-- Explicit worst-case Word-RAM instruction bound of `lptwyProgram` (`reps` independent LPTWY
rounds on `sys` at degree bound `d`):
`O((reps + 1) * (n₂ + 1) * (n₁ + (n₂ + 3) * m + sys.syntaxSize + 1) * 2 ^ (n - n₂))`. -/
@[expose] def lptwyWordRAMTime (d reps : ℕ) (sys : F2PolySystem n m) : ℕ :=
  reps * ((2 * lptwyBlock n d + 1) *
    ((50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize + 20 * ((lptwyBlock n d + 3) * m) +
      15 * (lptwyBlock n d + 3) + 120) * 2 ^ (n - lptwyBlock n d)) +
    (20 * sys.syntaxSize + 64) * 2 ^ (n - lptwyBlock n d)) + 64

/-- Worst-case `rand`-call and entropy-bit budget of `lptwyProgram`. -/
@[expose] def lptwyRandCalls (d reps : ℕ) : ℕ :=
  reps * (2 * lptwyBlock n d + 1) * ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)

/-- Factors `2 ^ (n - lptwyBlock n d)` out of `lptwyWordRAMTime`. -/
theorem LptwyInternal.lptwyWordRAMTime_le_mul_two_pow {d reps : ℕ} (sys : F2PolySystem n m) :
    lptwyWordRAMTime d reps sys ≤
      (reps * ((2 * lptwyBlock n d + 1) *
          (50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize +
            20 * (lptwyBlock n d + 3) * m + 15 * (lptwyBlock n d + 3) + 120) +
          (20 * sys.syntaxSize + 64)) + 64) * 2 ^ (n - lptwyBlock n d) := by
  have h1 : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  unfold lptwyWordRAMTime
  nlinarith

/-- **Explicit strict sub-`2 ^ n` criterion for `lptwyWordRAMTime`:** whenever the polynomial
overhead factor is strictly smaller than `2 ^ (lptwyBlock n d)`, `lptwyWordRAMTime` is strictly
less than `2 ^ n`. -/
theorem lptwyWordRAMTime_lt_two_pow {d reps : ℕ} (sys : F2PolySystem n m)
    (hdom : reps * ((2 * lptwyBlock n d + 1) *
        (50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize +
          20 * (lptwyBlock n d + 3) * m + 15 * (lptwyBlock n d + 3) + 120) +
        (20 * sys.syntaxSize + 64)) + 64 < 2 ^ lptwyBlock n d) :
    lptwyWordRAMTime d reps sys < 2 ^ n := by
  have hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
    LptwyInternal.lptwyPrefix_add_block n d
  calc lptwyWordRAMTime d reps sys
      ≤ _ * 2 ^ (n - lptwyBlock n d) := LptwyInternal.lptwyWordRAMTime_le_mul_two_pow sys
    _ < 2 ^ lptwyBlock n d * 2 ^ (n - lptwyBlock n d) :=
        Nat.mul_lt_mul_of_pos_right hdom (by positivity)
    _ = 2 ^ n := by rw [← pow_add, Nat.add_comm, hsplit]

/-- Uniform `n / (6 * max d 1)` lower bound on `lptwyBlock n d` covering both `d = 0` and
`d ≥ 1`. -/
theorem LptwyInternal.lptwyBlock_ge_div_six_mul_max_one {d : ℕ}
    (hn : 108 * max d 1 + 12 ≤ n) :
    n / (6 * max d 1) ≤ lptwyBlock n d := by
  have h1 := lptwyBlock_ge_div_six_mul (n := n) (d := max d 1) (le_max_right d 1) hn
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · refine h1.trans ?_
    have hc0 : 18 * 0 + 2 ≤ 2 * n := by omega
    have hc1 : 18 * 1 + 2 ≤ 2 * n := by omega
    change lptwyBlock n 1 ≤ lptwyBlock n 0
    unfold lptwyBlock
    rw [ite_eq_left hc0, ite_eq_left hc1]
    exact (Nat.div_le_div_right (by omega : 2 * n - (18 * 1 + 2) ≤ 2 * n - (18 * 0 + 2))).trans
      (Nat.div_le_div_left (by omega : 6 * 0 + 5 ≤ 6 * 1 + 5) (by decide))
  · rw [max_eq_left hdpos] at h1 ⊢
    exact h1

/-- Polynomial upper bound on the prefactor multiplying `2 ^ (n - lptwyBlock n d)` in
`lptwyWordRAMTime` when `m + sys.syntaxSize ≤ A * (n + 1) ^ c`. -/
theorem LptwyInternal.lptwyWordRAMTime_overhead_le {d c A reps : ℕ} (sys : F2PolySystem n m)
    (hn : 3 ≤ n) (hsz : m + sys.syntaxSize ≤ A * (n + 1) ^ c) :
    reps * ((2 * lptwyBlock n d + 1) *
        (50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize +
          20 * (lptwyBlock n d + 3) * m + 15 * (lptwyBlock n d + 3) + 120) +
        (20 * sys.syntaxSize + 64)) + 64 ≤
      250 * (reps + 1) * (A + 1) * (n + 1) ^ (c + 3) := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hn₂_le : n₂ ≤ n := LptwyInternal.lptwyBlock_le n d
  have hpow1 : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (by omega)
  have hpow2 : (n + 1) ^ c ≤ (n + 1) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow3 : 1 ≤ (n + 1) ^ (c + 2) := Nat.one_le_pow _ _ (by omega)
  -- Bound the per-copy inner factor by `(100 * A + 220) * (n + 1) ^ (c + 1)`.
  have hinner :
      50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120 ≤
        (100 * A + 220) * (n + 1) ^ (c + 1) := by
    have hmul : (n₂ + 3) * m ≤ 4 * (n + 1) * (A * (n + 1) ^ c) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsys_le : sys.syntaxSize ≤ A * (n + 1) ^ c * (n + 1) :=
      (by omega : sys.syntaxSize ≤ A * (n + 1) ^ c).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hlin : 50 * n₁ + 15 * (n₂ + 3) + 120 ≤ 220 * (n + 1) := by omega
    have h1c : n + 1 ≤ (n + 1) ^ c * (n + 1) := Nat.le_mul_of_pos_left _ hpow1
    rw [pow_succ]
    nlinarith
  -- Multiply by `2 * n₂ + 1 ≤ 3 * (n + 1)` and aggregate across `reps` rounds.
  have hterm1 : (2 * n₂ + 1) *
      (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) ≤
      3 * (100 * A + 220) * (n + 1) ^ (c + 2) := by
    calc (2 * n₂ + 1) * _
        ≤ 3 * (n + 1) * ((100 * A + 220) * (n + 1) ^ (c + 1)) :=
          Nat.mul_le_mul (by omega) hinner
      _ = 3 * (100 * A + 220) * (n + 1) ^ (c + 2) := by
          rw [pow_succ (n + 1) (c + 1)]
          ring
  have hreps : reps * ((2 * n₂ + 1) *
      (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
      (20 * sys.syntaxSize + 64)) + 64 ≤
      (reps + 1) * (320 * A + 788) * (n + 1) ^ (c + 2) := by
    have hsys2 : sys.syntaxSize ≤ A * (n + 1) ^ (c + 2) :=
      (by omega : sys.syntaxSize ≤ A * (n + 1) ^ c).trans (Nat.mul_le_mul_left A hpow2)
    have hsum_le :
        (2 * n₂ + 1) * (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
          (20 * sys.syntaxSize + 64) ≤ (320 * A + 724) * (n + 1) ^ (c + 2) := by nlinarith
    have hmul_reps := Nat.mul_le_mul_left reps hsum_le
    nlinarith
  -- Absorb the constant factor into `250 * (reps + 1) * (A + 1) * (n + 1)` using `4 ≤ n + 1`.
  have hcoeff : (reps + 1) * (320 * A + 788) ≤ 250 * (reps + 1) * (A + 1) * (n + 1) := by
    have hbase : 320 * A + 788 ≤ 250 * (A + 1) * (n + 1) := by nlinarith
    calc (reps + 1) * (320 * A + 788)
        ≤ (reps + 1) * (250 * (A + 1) * (n + 1)) := Nat.mul_le_mul_left (reps + 1) hbase
      _ = 250 * (reps + 1) * (A + 1) * (n + 1) := by ring
  calc _ ≤ (reps + 1) * (320 * A + 788) * (n + 1) ^ (c + 2) := hreps
    _ ≤ (250 * (reps + 1) * (A + 1) * (n + 1)) * (n + 1) ^ (c + 2) :=
        Nat.mul_le_mul_right _ hcoeff
    _ = 250 * (reps + 1) * (A + 1) * (n + 1) ^ (c + 3) := by
        rw [pow_succ (n + 1) (c + 2)]
        ring

end Bounds

end Cslib.Algorithms.SAT
