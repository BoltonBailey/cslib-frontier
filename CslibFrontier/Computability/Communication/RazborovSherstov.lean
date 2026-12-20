/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.PatternMatrix
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-!
# The Razborov–Sherstov exponential sign-rank lower bound for `AC⁰`

This module combines Sherstov's robust smooth-dual pattern-matrix sign-rank lifting
(`PatternMatrix.signRank_patternFun_robust`, built on [Sherstov2011PatternMatrix] and
`Forster.mul_card_mul_card_le_add_mul_signRank` [RazborovSherstov2010]) with an explicit Bernoulli-
mixture smooth dual for Minsky–Papert `AND_m ∘ OR_{256 m³}` to establish unconditional exponential
sign-rank, unbounded-error communication, and depth-two unrestricted-real-top-weight threshold
circuit lower bounds for an explicit depth-3 `AC⁰` Boolean function.

## Mathematical summary and scope

1. **Explicit smooth dual for Minsky–Papert `AND_m ∘ OR_{256 m³}`** (`two_pow_le_signRank_rsMatrix`,
   `le_uppComplexityFun_rsMatrix`): along the `2 m + 1` interpolation nodes
   `0, 2 m + 1, ..., 4 m`, the quadratic bias curve `p_i(u) = (1 / 2) (1 - u / (2 m + 2 i + 1))²`
   yields an explicit signed mixture of product Bernoulli distributions orthogonal to all characters
   of size `< m`, with `ℓ¹` expectation at most `2 ^ (6 m - 1)` and average margin deficit at most
   `(1 / 2) · 2 ^ (-m)`. Lifting via `PatternMatrix.signRank_patternFun_robust` with constant gadget
   width `2 ^ 14` gives `2 ^ m ≤ signRank` and `m ≤ PrivateCoin.uppComplexityFun` for every `m : ℕ`
   (on `N = Θ(m⁴)` bits, i.e. `2 ^ Ω(N^{1/4})`).
   *(Note on exponent: [RazborovSherstov2010] achieves the sharper `2 ^ Ω(N^{1/3})` exponent on
   `4 m³` bits; this constructive Bernoulli-mixture proof achieves `2 ^ Ω(N^{1/4})` on `Θ(m⁴)` bits
   while delivering all qualitative complexity separations unconditionally; tightening the exponent
   to `2 ^ Ω(N^{1/3})` is tracked in #3262.)*
2. **Depth-3 `AC⁰` membership and `Σ₂^{cc} ⊄ UPP^{cc}`** (`exists_depth_three_circuit_rsSlice`,
   `rsLang_mem_AC0`, `rsCommFamily_mem_Sigma2CC`, `rsCommFamily_notMem_UPPCC`,
   `Sigma2CC_not_subset_UPPCC`): the bit-encoded language `rsLang` has linear-size `AND ∘ OR ∘ AND`
   circuits of AND/OR depth at most `3`, and its negated communication family lies in `Σ₂^{cc}`
   with `O(log n)` cost while requiring `Ω(n^{1/4})` unbounded-error communication.
3. **Depth-2 unrestricted-real-top-weight threshold separations**
   (`two_pow_le_thrOfSym_rsSlice`, `two_pow_le_thrOfPolyThr_rsSlice`,
   `two_pow_le_thrOfAnd_rsSlice`, `AC0_not_subset_thrOfSymClass`,
   `AC0_not_subset_thrOfPolyThrClass`): reusing the canonical depth-two models and rank bounds of
   `ForsterDepthTwo.lean` and `MajorityInnerProduct.lean`, any depth-2 circuit with an unrestricted
   real-weight top threshold gate over literal conjunctions (`THR_∞ ∘ AND`), polynomial-weight
   integer threshold gates (`THR_∞ ∘ THR_{poly}`), or polynomial-fan-in symmetric gates
   (`THR_∞ ∘ SYM`) requires `2 ^ Ω(n^{1/4})` bottom gates to compute `rsLang ∈ AC⁰`.

## Main definitions

* `Cslib.Communication.mpFunc`, `Cslib.Communication.mpFlat`,
  `Cslib.Communication.rsBlockCount`, `Cslib.Communication.rsGadgetWidth`,
  `Cslib.Communication.rsMatrix`: the explicit depth-3 `AC⁰` pattern function of
  `AND_m ∘ OR_{256 m³}` (built via `PatternMatrix.patternFun`).
* `Cslib.Communication.rsSlice`, `Cslib.Communication.rsLang`: the bit-encoded depth-3 `AC⁰`
  language.
* `Cslib.Communication.HasSigma2Protocol`, `Cslib.Communication.sigma2ComplexityFun`,
  `Cslib.Communication.Sigma2CC`, `Cslib.Communication.rsCommFamily`: `Σ₂^{cc}` communication
  class and explicit separating family.

## Main results

* `Cslib.Communication.two_pow_le_signRank_rsMatrix`,
  `Cslib.Communication.le_uppComplexityFun_rsMatrix`,
  `Cslib.Communication.two_pow_le_signRank_rsSlice`: exponential sign-rank and unbounded-error
  communication lower bounds for `rsMatrix m` and `rsSlice (rsInputLen m)`.
* `Cslib.Communication.exists_depth_three_circuit_rsSlice`,
  `Cslib.Communication.rsLang_mem_AC0`: `rsLang` is computed by linear-size depth-3 `AC⁰` circuits.
* `Cslib.Communication.hasSigma2Protocol_not_rsMatrix`,
  `Cslib.Communication.rsCommFamily_mem_Sigma2CC`,
  `Cslib.Communication.rsCommFamily_notMem_UPPCC`,
  `Cslib.Communication.Sigma2CC_not_subset_UPPCC`: `Σ₂^{cc} ⊄ UPP^{cc}`.
* `Cslib.Communication.two_pow_le_thrOfSym_rsSlice`,
  `Cslib.Communication.two_pow_le_thrOfPolyThr_rsSlice`,
  `Cslib.Communication.two_pow_le_thrOfAnd_rsSlice`,
  `Cslib.Communication.rsLang_notMem_thrOfSymClass`,
  `Cslib.Communication.AC0_not_subset_thrOfSymClass`,
  `Cslib.Communication.AC0_not_subset_thrOfPolyThrClass`: exponential lower bounds separating
  depth-3 `AC⁰` from the canonical `WeightedThreshold` classes `THR_∞ ∘ SYM` and
  `THR_∞ ∘ THR_{poly}` (and giving explicit `2 ^ m ≤ 1 + C.termCount` for `THR_∞ ∘ AND`).

## References

* [M. Minsky and S. Papert, *Perceptrons*][MinskyPapert1969]
* [A. A. Razborov and A. A. Sherstov, *The Sign-Rank of AC⁰*][RazborovSherstov2010]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [M. Göös, T. Pitassi, T. Watson, *The Landscape of Communication Complexity
  Classes*][GoosPitassiWatson2018Landscape]
-/

open Finset Matrix
open scoped BigOperators

public section

namespace Cslib.Communication

/-! ### Explicit smooth dual for Minsky–Papert `AND_m ∘ OR_{256 m³}` -/

/-- The Minsky–Papert `AND_m ∘ OR_R` Boolean function on `m` blocks of `R` bits each: `true` iff
every block contains at least one `true` bit [MinskyPapert1969]. -/
@[expose] def mpFunc (m R : ℕ) (z : Fin m × Fin R → Bool) : Bool :=
  decide (∀ i : Fin m, ∃ j : Fin R, z (i, j) = true)

/-- The flattened Minsky–Papert `AND_m ∘ OR_R` Boolean function on `Fin (m * R) → Bool`, obtained
from `mpFunc m R` via `finProdFinEquiv`. -/
@[expose] def mpFlat (m R : ℕ) (z : Fin (m * R) → Bool) : Bool :=
  mpFunc m R (z ∘ finProdFinEquiv)

/-- Block size `R_m = 256 m³` used in the explicit Bernoulli-mixture smooth dual. -/
@[expose] def rsBlockCount (m : ℕ) : ℕ :=
  256 * m ^ 3

/-- Constant pattern-matrix gadget width `k = 2 ^ 14`. -/
@[expose] def rsGadgetWidth : ℕ :=
  2 ^ 14

/-- The explicit depth-3 `AC⁰` communication matrix
`patternFun (m * rsBlockCount m) rsGadgetWidth (mpFlat m (rsBlockCount m))`, using the canonical
`PatternMatrix.patternFun` with Alice's input of `2 ^ 14 * 256 m⁴` bits and Bob's input of
`15 * 256 m⁴` bits. -/
@[expose] def rsMatrix (m : ℕ) :
    (Fin (m * rsBlockCount m) → Fin rsGadgetWidth → Bool) →
      ((Fin (m * rsBlockCount m) → Fin rsGadgetWidth) ×
        (Fin (m * rsBlockCount m) → Bool)) → Bool :=
  patternFun (m * rsBlockCount m) rsGadgetWidth (mpFlat m (rsBlockCount m))

/-- Product Bernoulli probability mass on `Fin m × Fin R → Bool` with bias `p i` in block `i`. -/
private def blockBernoulli {m R : ℕ} (p : Fin m → ℝ) (z : Fin m × Fin R → Bool) : ℝ :=
  ∏ e : Fin m × Fin R, if z e then p e.1 else 1 - p e.1

private theorem blockBernoulli_nonneg {m R : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (z : Fin m × Fin R → Bool) :
    0 ≤ blockBernoulli p z :=
  prod_nonneg fun e _ => by
    cases z e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hp e.1).1, (hp e.1).2]

private theorem sum_blockBernoulli {m R : ℕ} (p : Fin m → ℝ) :
    ∑ z : Fin m × Fin R → Bool, blockBernoulli p z = 1 :=
  (Fintype.prod_sum fun (e : Fin m × Fin R) (b : Bool) =>
      if b then p e.1 else 1 - p e.1).symm.trans <|
    prod_eq_one fun e _ => by simp

private theorem blockBernoulli_half {m R : ℕ} (z : Fin m × Fin R → Bool) :
    blockBernoulli (fun _ => (1 / 2 : ℝ)) z = ((2 : ℝ) ^ (m * R))⁻¹ := by
  simp [blockBernoulli, (by norm_num : (1 : ℝ) - 2⁻¹ = 2⁻¹)]

private theorem sum_blockBernoulli_false_le {m R : ℕ} {p : Fin m → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hp : ∀ i, q ≤ p i ∧ p i ≤ 1) :
    ∑ z ∈ univ.filter (fun z : Fin m × Fin R → Bool => mpFunc m R z = false),
        blockBernoulli p z ≤ (m : ℝ) * (1 - q) ^ R := by
  calc ∑ z ∈ univ.filter (fun z => mpFunc m R z = false), blockBernoulli p z
      ≤ ∑ z : Fin m × Fin R → Bool,
          ∑ i : Fin m, if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun z _ => ?_
        have hterm (i : Fin m) :
            0 ≤ if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0 := by
          split_ifs
          exacts [blockBernoulli_nonneg (fun i => ⟨hq0.trans (hp i).1, (hp i).2⟩) z, le_rfl]
        split_ifs with hf
        · obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ j : Fin R, z (i, j) = false := by
            simpa only [mpFunc, decide_eq_false_iff_not, not_forall, not_exists,
              Bool.not_eq_true] using hf
          simpa only [hi₀, implies_true, ↓reduceIte] using
            single_le_sum (fun i _ => hterm i) (mem_univ i₀)
        · exact sum_nonneg fun i _ => hterm i
    _ = ∑ i : Fin m, (1 - p i) ^ R := sum_comm.trans <| sum_congr rfl fun i _ => by
        let g (e : Fin m × Fin R) (b : Bool) : ℝ :=
          if e.1 = i ∧ b = true then 0 else if b then p e.1 else 1 - p e.1
        rw [show (∑ z : Fin m × Fin R → Bool,
              if ∀ j : Fin R, z (i, j) = false then blockBernoulli p z else 0) =
            ∑ z : Fin m × Fin R → Bool, ∏ e, g e (z e) from sum_congr rfl fun z _ => by
              split_ifs with h
              · exact prod_congr rfl fun ⟨i', j⟩ _ => by grind
              · obtain ⟨j, hj⟩ := Classical.not_forall.1 h
                exact (prod_eq_zero (mem_univ (i, j)) (by grind)).symm,
          ← Fintype.prod_sum g, Fintype.prod_prod_type]
        simpa only [prod_ite_eq', mem_univ, ↓reduceIte] using
          prod_congr (s₁ := univ) rfl fun i' _ => (by by_cases hi : i' = i <;> simp [g, hi] :
            ∏ j : Fin R, ∑ b : Bool, g (i', j) b = if i' = i then (1 - p i) ^ R else 1)
    _ ≤ (m : ℝ) * (1 - q) ^ R :=
        (sum_le_sum (g := fun _ => (1 - q) ^ R) fun i _ =>
          pow_le_pow_left₀ (by linarith [(hp i).2]) (by linarith [(hp i).1]) R).trans_eq (by simp)

/-- Exact character expectation under `blockBernoulli p`:
`∑_z blockBernoulli p z * χ_S(z) = ∏_{e ∈ S} (1 - 2 p_{e.1})`. -/
private theorem sum_blockBernoulli_mul_chi {m R : ℕ} (p : Fin m → ℝ)
    (S : Finset (Fin m × Fin R)) :
    ∑ z : Fin m × Fin R → Bool, blockBernoulli p z * BitString.chi ℝ S z =
      ∏ e ∈ S, (1 - 2 * p e.1) := by
  let g (e : Fin m × Fin R) (b : Bool) : ℝ :=
    (if b then p e.1 else 1 - p e.1) * (if e ∈ S then (-1 : ℝ) ^ b.toNat else 1)
  rw [show (∑ z : Fin m × Fin R → Bool, blockBernoulli p z * BitString.chi ℝ S z) =
      ∑ z : Fin m × Fin R → Bool, ∏ e, g e (z e) from sum_congr rfl fun z _ => by
        rw [blockBernoulli, BitString.chi_eq_prod_univ, ← prod_mul_distrib],
    ← Fintype.prod_sum g]
  have hterm (e : Fin m × Fin R) : ∑ b : Bool, g e b = if e ∈ S then 1 - 2 * p e.1 else 1 := by
    rw [Fintype.sum_bool]
    by_cases he : e ∈ S <;> simp only [g, he, ↓reduceIte, Bool.false_eq_true, Bool.toNat_true,
      Bool.toNat_false, pow_one, pow_zero] <;> ring
  simp only [hterm, prod_ite_mem, univ_inter]

/-! #### Nodes, bias curve, and divided-difference weights -/

/-- The `2 m + 1` interpolation nodes `0, 2 m + 1, 2 m + 2, ..., 4 m`. -/
private def rsNode (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  if s.val = 0 then 0 else ((2 * m + s.val : ℕ) : ℝ)

private theorem rsNode_strictMono (m : ℕ) : StrictMono (rsNode m) := fun a b hab => by
  simp only [rsNode]
  split_ifs <;> first | omega | exact_mod_cast (by omega : _)

/-- The `m` block roots `a_i = 2 m + 2 i + 1` (the odd-indexed nodes). -/
private def rsRoot (m : ℕ) (i : Fin m) : ℝ :=
  ((2 * m + 2 * i.val + 1 : ℕ) : ℝ)

private theorem rsRoot_pos (m : ℕ) (i : Fin m) : 0 < rsRoot m i :=
  Nat.cast_pos.2 (Nat.succ_pos _)

/-- Quadratic bias polynomial `p_i(u) = (1 / 2) * (1 - u / a_i) ^ 2`. -/
private noncomputable def rsBiasPoly (m : ℕ) (i : Fin m) : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.C (rsRoot m i)⁻¹ * Polynomial.X) ^ 2

/-- Block bias `p_i(t_s) = (1 / 2) * (1 - t_s / a_i) ^ 2` at node `s`. -/
private noncomputable def rsBias (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) : ℝ :=
  (rsBiasPoly m i).eval (rsNode m s)

private theorem rsBias_eq (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) :
    rsBias m s i = (1 / 2 : ℝ) * (1 - rsNode m s / rsRoot m i) ^ 2 := by
  simp only [rsBias, rsBiasPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_eq_inv_mul]

private theorem rsBias_mem_Icc (m : ℕ) (s : Fin (2 * m + 1)) (i : Fin m) :
    0 ≤ rsBias m s i ∧ rsBias m s i ≤ 1 := by
  rw [rsBias_eq]
  have ha : 0 < rsRoot m i := rsRoot_pos m i
  have ht : 0 ≤ rsNode m s ∧ rsNode m s ≤ 2 * rsRoot m i := by
    simp only [rsNode, rsRoot]
    split_ifs <;> constructor <;> first | positivity | exact_mod_cast (by omega : _)
  have : 0 ≤ rsNode m s / rsRoot m i ∧ rsNode m s / rsRoot m i ≤ 2 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).2 ht.2⟩
  exact ⟨by positivity, by nlinarith⟩

private theorem rsBias_zero (m : ℕ) (i : Fin m) : rsBias m 0 i = 1 / 2 := by
  simp [rsBias_eq, rsNode]

private theorem rsBias_odd_zero (m : ℕ) (r : Fin m) :
    rsBias m ⟨2 * r.val + 1, by omega⟩ r = 0 := by
  rw [rsBias_eq, show rsNode m ⟨2 * r.val + 1, by omega⟩ = rsRoot m r by
    simp [rsNode, rsRoot, Nat.add_assoc], div_self (rsRoot_pos m r).ne']
  norm_num

private theorem rsBias_even_ge {m : ℕ} (hm : 1 ≤ m) {s : Fin (2 * m + 1)} (heven : Even s.val)
    (i : Fin m) : 1 / (32 * (m : ℝ) ^ 2) ≤ rsBias m s i := by
  rw [rsBias_eq]
  have ha_pos : 0 < rsRoot m i := rsRoot_pos m i
  have ha_le : rsRoot m i ≤ 4 * (m : ℝ) := by
    rw [rsRoot]
    exact_mod_cast (by omega : 2 * m + 2 * i.val + 1 ≤ 4 * m)
  have hsq : 1 ≤ (rsNode m s - rsRoot m i) ^ 2 := by
    obtain ⟨r, hr⟩ := heven
    simp only [rsNode, rsRoot]
    split_ifs
    · cast_nlinarith [show 1 ≤ 2 * m + 2 * i.val + 1 by omega]
    · rcases lt_or_gt_of_ne (by omega : 2 * m + s.val ≠ 2 * m + 2 * i.val + 1) with h | h <;>
        cast_nlinarith [h]
  rw [show (1 - rsNode m s / rsRoot m i) ^ 2 = (rsNode m s - rsRoot m i) ^ 2 / rsRoot m i ^ 2 by
      field_simp; ring, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Raw Lagrange divided-difference weight at node `s`. -/
private noncomputable def rsAlpha (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  (∏ u ∈ univ.erase s, (rsNode m s - rsNode m u))⁻¹

/-- Normalized Lagrange weight `β_s = α_s / α_0` (with `β_0 = 1`). -/
private noncomputable def rsBeta (m : ℕ) (s : Fin (2 * m + 1)) : ℝ :=
  rsAlpha m s / rsAlpha m 0

private theorem prod_erase_rsNode (m : ℕ) (s : Fin (2 * m + 1)) :
    ∏ u ∈ univ.erase s, (rsNode m s - rsNode m u) =
      (if 0 = s then 1 else rsNode m s - rsNode m 0) *
        ∏ j : Fin (2 * m), if j.succ = s then 1 else rsNode m s - rsNode m j.succ := by
  rw [show (∏ u ∈ univ.erase s, (rsNode m s - rsNode m u)) =
      ∏ u, if u = s then (1 : ℝ) else rsNode m s - rsNode m u from
      (prod_congr rfl fun u hu => by simp only [(mem_erase.1 hu).1, ↓reduceIte]).trans
        (prod_erase univ (by simp only [↓reduceIte])),
    Fin.prod_univ_succ]

private theorem prod_erase_zero (m : ℕ) :
    ∏ u ∈ univ.erase (0 : Fin (2 * m + 1)), (rsNode m 0 - rsNode m u) =
      ((4 * m).factorial : ℝ) / ((2 * m).factorial : ℝ) := by
  rw [prod_erase_rsNode]
  simp only [↓reduceIte, Fin.succ_ne_zero, one_mul, rsNode, Fin.val_zero, Fin.val_succ,
    Nat.succ_ne_zero, zero_sub, ← Nat.add_assoc]
  rw [Fin.prod_univ_eq_prod_range (fun j => -((2 * m + j + 1 : ℕ) : ℝ)), prod_neg, card_range,
    (even_two_mul m).neg_one_pow, one_mul, ← Nat.cast_prod, eq_div_iff (by positivity)]
  exact_mod_cast (mul_comm _ _).trans (by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_add_one_eq_factorial,
      show 4 * m = 2 * m + 2 * m by omega, prod_range_add] :
    (2 * m).factorial * ∏ j ∈ range (2 * m), (2 * m + j + 1) = (4 * m).factorial)

private theorem prod_erase_succ (m : ℕ) (k : Fin (2 * m)) :
    ∏ u ∈ univ.erase k.succ, (rsNode m k.succ - rsNode m u) =
      (-1 : ℝ) ^ (2 * m - 1 - k.val) * ((2 * m + k.val + 1 : ℕ) : ℝ) *
        (k.val.factorial : ℝ) * ((2 * m - 1 - k.val).factorial : ℝ) := by
  rw [prod_erase_rsNode]
  simp only [(Fin.succ_ne_zero k).symm, ↓reduceIte, Fin.succ_inj, rsNode, Fin.val_zero,
    Fin.val_succ, Nat.succ_ne_zero, sub_zero, Nat.add_assoc]
  have hmid : ∏ j : Fin (2 * m), (if j = k then (1 : ℝ) else
      ((2 * m + (k.val + 1) : ℕ) : ℝ) - ((2 * m + (j.val + 1) : ℕ) : ℝ)) =
      ∏ j ∈ range ((k.val + 1) + (2 * m - 1 - k.val)),
        if j = k.val then (1 : ℝ) else (k.val : ℝ) - j := by
    rw [show (k.val + 1) + (2 * m - 1 - k.val) = 2 * m by omega, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j.val = k.val <;> simp only [Fin.ext_iff, h, ↓reduceIte]
    push_cast
    ring
  rw [hmid, prod_range_add, prod_range_succ]
  simp only [↓reduceIte, mul_one]
  have hlo : ∏ j ∈ range k.val, (if j = k.val then (1 : ℝ) else (k.val : ℝ) - j) =
      (k.val.factorial : ℝ) := by
    rw [← prod_range_reflect (fun j => if j = k.val then (1 : ℝ) else (k.val : ℝ) - j),
      ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    simp only [show k.val - 1 - j ≠ k.val by omega, ↓reduceIte]
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast (by omega : k.val - (k.val - 1 - j) = j + 1)
  have hhi : ∏ j ∈ range (2 * m - 1 - k.val),
        (if k.val + 1 + j = k.val then (1 : ℝ) else (k.val : ℝ) - (k.val + 1 + j : ℕ)) =
      (-1 : ℝ) ^ (2 * m - 1 - k.val) * ((2 * m - 1 - k.val).factorial : ℝ) :=
    (prod_congr rfl (g := fun j => -((j + 1 : ℕ) : ℝ)) fun j _ => by
      simp only [show k.val + 1 + j ≠ k.val by omega, ↓reduceIte]
      push_cast
      ring).trans (by rw [prod_neg, card_range, ← Nat.cast_prod, prod_range_add_one_eq_factorial])
  rw [hlo, hhi]
  ring

private theorem rsBeta_zero (m : ℕ) : rsBeta m 0 = 1 :=
  div_self (inv_ne_zero (prod_ne_zero_iff.2 fun _ hu =>
    sub_ne_zero.2 ((rsNode_strictMono m).injective.ne (mem_erase.1 hu).1.symm)))

private theorem rsBeta_succ_eq {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m)) :
    rsBeta m k.succ =
      (-1 : ℝ) ^ (k.val + 1) * ((2 * m : ℝ) / ((2 * m + k.val + 1 : ℕ) : ℝ)) *
        (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ) := by
  rw [rsBeta, rsAlpha, rsAlpha, prod_erase_zero, prod_erase_succ, div_eq_mul_inv, inv_inv]
  have hsign : (-1 : ℝ) ^ (2 * m - 1 - k.val) = (-1 : ℝ) ^ (k.val + 1) := by
    rw [neg_one_pow_eq_pow_mod_two (2 * m - 1 - k.val), neg_one_pow_eq_pow_mod_two (k.val + 1)]
    congr 1
    have := k.isLt
    omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k.val ≤ 2 * m - 1 by omega)
  have h3 := Nat.mul_factorial_pred (show 2 * m ≠ 0 by omega)
  rw [show 4 * m - 2 * m = 2 * m by omega] at h1
  rw [hsign, ← h1, ← h3, ← h2]
  push_cast
  simp only [_root_.mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  field_simp

private theorem zero_lt_neg_one_pow_mul_rsBeta {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1)) :
    0 < (-1 : ℝ) ^ s.val * rsBeta m s := by
  cases s using Fin.cases with
  | zero => simp [rsBeta_zero]
  | succ k =>
    rw [rsBeta_succ_eq hm k, Fin.val_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← two_mul, (even_two_mul _).neg_one_pow, one_mul]
    have := Nat.choose_pos (show 2 * m ≤ 4 * m by omega)
    have := Nat.choose_pos (show k.val ≤ 2 * m - 1 by omega)
    have : 0 < m := hm
    positivity

private theorem sum_abs_rsBeta_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin (2 * m + 1), |rsBeta m s| ≤ (2 : ℝ) ^ (6 * m - 1) := by
  rw [Fin.sum_univ_succ, rsBeta_zero, abs_one]
  have hcentral : (((4 * m).choose (2 * m) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * m) - 1 := by
    have hle := Finset.sum_le_sum_of_subset
      (show ({0, 2 * m} : Finset ℕ) ⊆ range (4 * m + 1) from
        insert_subset (mem_range.2 (by omega)) (singleton_subset_iff.2 (mem_range.2 (by omega))))
      (f := fun j => (4 * m).choose j)
    rw [Nat.sum_range_choose, sum_pair (by omega : 0 ≠ 2 * m), Nat.choose_zero_right] at hle
    cast_linarith [hle]
  calc (1 : ℝ) + ∑ k : Fin (2 * m), |rsBeta m k.succ|
      ≤ 1 + ∑ k : Fin (2 * m),
          (((4 * m).choose (2 * m) : ℕ) : ℝ) * (((2 * m - 1).choose k.val : ℕ) : ℝ) := by
        gcongr with k
        rw [rsBeta_succ_eq hm k]
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, Nat.abs_cast,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m), mul_assoc]
        exact mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).2
            (by exact_mod_cast (by omega : 2 * m ≤ 2 * m + k.val + 1)))
    _ = 1 + (((4 * m).choose (2 * m) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m - 1) := by
        rw [← mul_sum, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (2 * m - 1).choose j),
          show range (2 * m) = range ((2 * m - 1) + 1) from congrArg range (by omega),
          Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 1 + ((2 : ℝ) ^ (4 * m) - 1) * (2 : ℝ) ^ (2 * m - 1) := by gcongr
    _ ≤ (2 : ℝ) ^ (6 * m - 1) := by
        have : (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (6 * m - 1) := by
          rw [← pow_add, show 4 * m + (2 * m - 1) = 6 * m - 1 by omega]
        linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := 2 * m - 1)]

/-! #### Explicit Bernoulli-mixture dual witness `mpDual` -/

/-- Explicit Bernoulli-mixture smooth dual witness for `mpFunc m (rsBlockCount m)`:
`mpDual m z = -2 ^ (m * R_m) * ∑_{s=0}^{2m} β_s · blockBernoulli (p_s) z`. -/
private noncomputable def mpDual (m : ℕ) (z : Fin m × Fin (rsBlockCount m) → Bool) : ℝ :=
  -((2 : ℝ) ^ (m * rsBlockCount m)) *
    ∑ s : Fin (2 * m + 1), rsBeta m s * blockBernoulli (rsBias m s) z

/-- Exact pure high degree `< m`: every Fourier coefficient of `mpDual m` on a set of size `< m`
vanishes identically. -/
private theorem fourierCoeff_mpDual_eq_zero {m : ℕ}
    {S : Finset (Fin m × Fin (rsBlockCount m))} (hS : #S < m) :
    BitString.fourierCoeff (mpDual m) S = 0 := by
  set P : Polynomial ℝ := ∏ e ∈ S, (1 - Polynomial.C (2 : ℝ) * rsBiasPoly m e.1)
  have hdeg : P.natDegree ≤ 2 * #S := (Polynomial.natDegree_prod_le S _).trans <|
    (sum_le_sum fun e _ => by unfold rsBiasPoly; compute_degree!).trans_eq (by simp [mul_comm])
  have hP : P.degree < ((2 * m : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.2 (by omega : P.natDegree < 2 * m))
  have hv := (rsNode_strictMono m).injective.injOn (s := (univ : Finset (Fin (2 * m + 1))))
  have hvan : ∑ s : Fin (2 * m + 1), rsAlpha m s * P.eval (rsNode m s) = 0 := by
    have heq := congrArg (Polynomial.lcoeff ℝ (2 * m))
      (Lagrange.eq_interpolate (s := (univ : Finset (Fin (2 * m + 1)))) hv (by
        rw [card_univ, Fintype.card_fin]
        exact hP.trans (WithBot.coe_lt_coe.2 (Nat.lt_succ_self _))))
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_eq_zero_of_degree_lt hP,
      Lagrange.interpolate_apply, map_sum] at heq
    rw [heq]
    refine sum_congr rfl fun s _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_comm, rsAlpha,
      ← Lagrange.leadingCoeff_basis hv (mem_univ s), Polynomial.leadingCoeff,
      Lagrange.natDegree_basis hv (mem_univ s)]
    simp
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C] at hvan
  simp only [BitString.fourierCoeff_eq_sum, mpDual, mul_assoc, ← mul_sum, sum_mul, rsBeta,
    div_eq_inv_mul]
  rw [sum_comm]
  simp only [← mul_sum, sum_blockBernoulli_mul_chi, rsBias, hvan, mul_zero]

/-- Expectation `ℓ¹`-norm bound: `𝔼 |mpDual m| ≤ 2 ^ (6 m - 1)`. -/
private theorem expect_abs_mpDual_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin m × Fin (rsBlockCount m) → Bool, |mpDual m z| ≤ (2 : ℝ) ^ (6 * m - 1) := by
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by positivity)]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, mpDual, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ _), ← mul_sum]
  rw [mul_comm _ ((2 : ℝ) ^ (m * rsBlockCount m))]
  gcongr
  refine (sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans_eq <| sum_congr rfl fun s _ => by
    rw [abs_mul, abs_of_nonneg (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)]).trans ?_
  rw [sum_comm]
  simpa only [← mul_sum, sum_blockBernoulli, mul_one] using sum_abs_rsBeta_le hm

private theorem two_pow_six_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (6 * m - 1) = (2 : ℝ) ^ (6 * m) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ 6 * m)]

/-- Margin-deficit bound for `mpDual m`: on every `true` input `z` the margin is at least `1`,
and the average deficit over all `false` inputs is at most `(1 / 2) * 2 ^ (-m)`. -/
private theorem expect_deficit_mpDual_le {m : ℕ} (hm : 1 ≤ m) :
    𝔼 z : Fin m × Fin (rsBlockCount m) → Bool,
        max 0 (1 - BitString.signVal (mpFunc m (rsBlockCount m) z) * mpDual m z) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
  set R := rsBlockCount m
  set F := (univ : Finset (Fin m × Fin R → Bool)).filter (fun z => mpFunc m R z = false)
  set E := (univ : Finset (Fin (2 * m + 1))).filter (fun s => Even s.val)
  set q : ℝ := 1 / (32 * (m : ℝ) ^ 2)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * R) := by positivity
  let T (z : Fin m × Fin R → Bool) : ℝ := ∑ s ∈ E, rsBeta m s * blockBernoulli (rsBias m s) z
  let O (z : Fin m × Fin R → Bool) : ℝ :=
    ∑ s ∈ univ.filter (fun s : Fin (2 * m + 1) => ¬ Even s.val),
      rsBeta m s * blockBernoulli (rsBias m s) z
  have hmp (z) : mpDual m z = -((2 : ℝ) ^ (m * R)) * (T z + O z) := by
    rw [mpDual, ← sum_filter_add_sum_filter_not univ (fun s : Fin (2 * m + 1) => Even s.val)]
  have h1 (z) : (1 : ℝ) ≤ (2 : ℝ) ^ (m * R) * T z := by
    have hs0 := single_le_sum (s := E) (f := fun s => rsBeta m s * blockBernoulli (rsBias m s) z)
      (fun s hs => mul_nonneg (by
        simpa only [(mem_filter.1 hs).2.neg_one_pow, one_mul] using
          (zero_lt_neg_one_pow_mul_rsBeta hm s).le)
        (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)) (mem_filter.2 ⟨mem_univ 0, ⟨0, rfl⟩⟩)
    rw [rsBeta_zero, one_mul, show rsBias m 0 = fun _ => 1 / 2 from funext (rsBias_zero m),
      blockBernoulli_half] at hs0
    exact (inv_le_iff_one_le_mul₀' h2pos).1 hs0
  have hpt (z) :
      max 0 (1 - BitString.signVal (mpFunc m R z) * mpDual m z) ≤
        (2 : ℝ) ^ (m * R) * if mpFunc m R z = false then 2 * T z else 0 := by
    cases hfz : mpFunc m R z
    · have hodd : O z ≤ 0 := sum_nonpos fun s hs => mul_nonpos_of_nonpos_of_nonneg (by
        simpa only [(Nat.not_even_iff_odd.1 (mem_filter.1 hs).2).neg_one_pow, neg_one_mul,
          neg_nonneg] using (zero_lt_neg_one_pow_mul_rsBeta hm s).le)
        (blockBernoulli_nonneg (rsBias_mem_Icc m s) z)
      simp only [BitString.signVal_false, one_mul, ↓reduceIte, hmp z]
      exact max_le (by linarith [h1 z]) (by nlinarith [h1 z])
    · have hodd : O z = 0 := sum_eq_zero fun s hs => by
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 (mem_filter.1 hs).2
        let r' : Fin m := ⟨r, by omega⟩
        obtain ⟨j, hj⟩ := (decide_eq_true_iff.1 hfz) r'
        rw [blockBernoulli, prod_eq_zero (mem_univ (r', j)) (by
          simpa only [hj, ↓reduceIte, show s = ⟨2 * r'.val + 1, by omega⟩ from Fin.ext hr] using
            rsBias_odd_zero m r'), mul_zero]
      simp only [BitString.signVal_true, Bool.true_eq_false, ↓reduceIte, mul_zero, hmp z, hodd,
        add_zero]
      exact max_le le_rfl (by linarith [h1 z])
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by positivity)]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm _ ((2 : ℝ) ^ (m * R))]
  refine (sum_le_sum fun z _ => hpt z).trans ?_
  rw [← mul_sum, ← sum_filter]
  gcongr
  rw [← mul_sum, sum_comm]
  have hq : q ≤ 1 := (div_le_one (by positivity)).2 (by cast_nlinarith [hm])
  have hsub_nn : 0 ≤ 1 - q := sub_nonneg.2 hq
  have hpow : (1 - q) ^ R ≤ ((2 : ℝ) ^ (8 * m))⁻¹ :=
    (Real.one_sub_pow_le_exp hq (by
      simp only [R, rsBlockCount, q]
      push_cast
      field_simp
      norm_num)).trans <|
      (Real.exp_le_half_pow (8 * m) le_rfl).trans_eq (by rw [one_div, inv_pow])
  have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m / 2 := by
    have := Nat.lt_two_pow_self (n := m - 1)
    rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]]
    cast_linarith [show m ≤ 2 ^ (m - 1) by omega]
  calc 2 * ∑ s ∈ E, ∑ z ∈ F, rsBeta m s * blockBernoulli (rsBias m s) z
      ≤ 2 * ((∑ s ∈ E, |rsBeta m s|) * ((m : ℝ) * (1 - q) ^ R)) := by
        rw [sum_mul]
        gcongr with s hs
        rw [← mul_sum]
        exact mul_le_mul (le_abs_self _)
          (sum_blockBernoulli_false_le (by positivity) fun i =>
            ⟨rsBias_even_ge hm (mem_filter.1 hs).2 i, (rsBias_mem_Icc m s i).2⟩)
          (sum_nonneg fun z _ => blockBernoulli_nonneg (rsBias_mem_Icc m s) z) (abs_nonneg _)
    _ ≤ 2 * ((2 : ℝ) ^ (6 * m - 1) * (((2 : ℝ) ^ m / 2) * ((2 : ℝ) ^ (8 * m))⁻¹)) := by
        have hE : ∑ s ∈ E, |rsBeta m s| ≤ (2 : ℝ) ^ (6 * m - 1) :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans
            (sum_abs_rsBeta_le hm)
        gcongr
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        rw [two_pow_six_mul_sub_one hm, show 8 * m = 6 * m + m + m by omega, pow_add, pow_add]
        field_simp

/-- Flattened dual witness on `Fin (m * rsBlockCount m) → Bool` via `finProdFinEquiv`. -/
private noncomputable def mpDualFlat (m : ℕ) (z : Fin (m * rsBlockCount m) → Bool) : ℝ :=
  mpDual m (z ∘ finProdFinEquiv)

/-- **Exponential sign-rank lower bound for an explicit depth-3 `AC⁰` function**
(after [RazborovSherstov2010]): for every `m : ℕ`, the pattern matrix `rsMatrix m` of
`AND_m ∘ OR_{256 m³}` with constant gadget width `2 ^ 14` (on `Θ(m⁴)` bits) has sign-rank at least
`2 ^ m`. -/
theorem two_pow_le_signRank_rsMatrix (m : ℕ) :
    2 ^ m ≤ signRank (rsMatrix m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Nonempty (Fin rsGadgetWidth) := ⟨⟨0, by decide⟩⟩
    exact signRank_pos (rsMatrix 0)
  let e := (finProdFinEquiv (m := m) (n := rsBlockCount m)).symm.arrowCongr (Equiv.refl Bool)
  have hrob := signRank_patternFun_robust (n := m * rsBlockCount m) (k := rsGadgetWidth) (d := m)
    (by decide : 1 ≤ rsGadgetWidth) (mpFlat m (rsBlockCount m)) (mpDualFlat m) 1 fun S hS =>
      (BitString.fourierCoeff_comp_arrowCongr finProdFinEquiv.symm (mpDual m) S).trans
        (fourierCoeff_mpDual_eq_zero (by simpa only [card_map] using hS))
  have hdef : (𝔼 z, max 0 (1 - BitString.signVal (mpFlat m (rsBlockCount m) z) * mpDualFlat m z)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ :=
    (Fintype.expect_equiv e _ _ fun _ => rfl).trans_le (expect_deficit_mpDual_le hm)
  have hspec : (𝔼 z, |mpDualFlat m z|) / √((rsGadgetWidth : ℝ) ^ m) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
    rw [show (rsGadgetWidth : ℝ) ^ m = ((2 : ℝ) ^ (7 * m)) ^ 2 by
      simp only [rsGadgetWidth, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      ring_nf, Real.sqrt_sq (by positivity)]
    refine (div_le_div_of_nonneg_right
      ((Fintype.expect_equiv e _ _ fun _ => rfl).trans_le (expect_abs_mpDual_le hm))
      (by positivity)).trans_eq ?_
    rw [two_pow_six_mul_sub_one hm, show 7 * m = 6 * m + m by omega, pow_add]
    field_simp
  have hreal : (2 : ℝ) ^ m ≤ (signRank (rsMatrix m) : ℝ) := by
    simpa only [mul_one, rsMatrix] using
      (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).1
        (hrob.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  exact_mod_cast hreal

/-- **Unbounded-error communication lower bound** (after [RazborovSherstov2010]): for every
`m : ℕ`, computing `rsMatrix m` with unbounded error requires at least `m` bits of communication. -/
theorem le_uppComplexityFun_rsMatrix (m : ℕ) :
    (m : ℕ∞) ≤ PrivateCoin.uppComplexityFun (rsMatrix m) :=
  le_trans (Nat.cast_le.2 <| (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    (two_pow_le_signRank_rsMatrix m).trans (Nat.le_pow_clog one_lt_two _))
    (PrivateCoin.clog_signRank_le_uppComplexityFun (rsMatrix m))

/-! ### Bit-string encoding, depth-3 `AC⁰` circuits, `Σ₂^{cc} ⊄ UPP^{cc}`, and `THR_∞` bounds -/

section BitEncodingAndAC0

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Number of Minsky–Papert coordinates `m * 256 m³ = 256 m⁴`. -/
private abbrev rsCoordCount (m : ℕ) : ℕ :=
  m * rsBlockCount m

/-- Number of Alice input bits for parameter `m`: `m * rsBlockCount m * 2 ^ 14`. -/
@[expose] def rsAliceLen (m : ℕ) : ℕ :=
  m * rsBlockCount m * rsGadgetWidth

/-- Number of Bob input bits for parameter `m`: `m * rsBlockCount m * 15` (`14` selection bits and
`1` mask bit per coordinate). -/
@[expose] def rsBobLen (m : ℕ) : ℕ :=
  m * rsBlockCount m * 15

/-- Total bit length `rsAliceLen m + rsBobLen m` for parameter `m`. -/
abbrev rsInputLen (m : ℕ) : ℕ :=
  rsAliceLen m + rsBobLen m

private theorem rsInputLen_eq (m : ℕ) : rsInputLen m = 4198144 * m ^ 4 := by
  simp only [rsInputLen, rsAliceLen, rsBobLen, rsBlockCount, rsGadgetWidth]
  ring

private theorem rsInputLen_strictMono : StrictMono rsInputLen := fun a b hab => by
  rw [rsInputLen_eq, rsInputLen_eq]
  have : a ^ 4 < b ^ 4 := Nat.pow_lt_pow_left hab (by decide)
  omega

private theorem le_rsInputLen (m : ℕ) : m ≤ rsInputLen m := by
  rw [rsInputLen_eq]
  have : m ≤ m ^ 4 := Nat.le_self_pow (by decide) m
  omega

/-- Largest parameter `m` with `rsInputLen m ≤ n`. -/
private def rsParam (n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun m => rsInputLen m ≤ n).max'
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos n), by simp [rsInputLen_eq]⟩⟩

private theorem rsInputLen_rsParam_le (n : ℕ) : rsInputLen (rsParam n) ≤ n :=
  (mem_filter.1 (max'_mem ((range (n + 1)).filter fun m => rsInputLen m ≤ n) _)).2

private theorem le_rsParam_of_le {m n : ℕ} (h : rsInputLen m ≤ n) : m ≤ rsParam n :=
  le_max' _ m (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((le_rsInputLen m).trans h)), h⟩)

private theorem rsParam_rsInputLen (m : ℕ) : rsParam (rsInputLen m) = m :=
  le_antisymm (rsInputLen_strictMono.le_iff_le.1 (rsInputLen_rsParam_le _))
    (le_rsParam_of_le le_rfl)

private def bitsToFin14 (v : BitString 14) : Fin rsGadgetWidth :=
  BitString.equivFin 14 v

private theorem bitsToFin14_eq_iff (v : BitString 14) (a : Fin rsGadgetWidth) :
    bitsToFin14 v = a ↔ ∀ t : Fin 14, v t = a.val.testBit t.val := by
  let a' : Fin (2 ^ 14) := a
  change BitString.equivFin 14 v = a' ↔ ∀ t : Fin 14, v t = a'.val.testBit t.val
  rw [← (BitString.equivFin 14).eq_symm_apply, funext_iff]
  simp only [BitString.equivFin_symm_apply]

/-- Named index for a bottom conjunction term `(j, a, b)` inside one Minsky–Papert block. -/
private structure RsTermIdx (m : ℕ) where
  blockBit : Fin (rsBlockCount m)
  gadget : Fin rsGadgetWidth
  mask : Bool

private def rsTermIdxEquiv (m : ℕ) :
    Fin (rsBlockCount m * rsGadgetWidth * 2) ≃ RsTermIdx m where
  toFun r :=
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm p.1
    ⟨q.1, q.2, finTwoEquiv p.2⟩
  invFun t :=
    finProdFinEquiv (finProdFinEquiv (t.blockBit, t.gadget), finTwoEquiv.symm t.mask)
  left_inv r := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv t := by
    cases t
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def rsAliceBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) :
    Fin (rsAliceLen m) :=
  finProdFinEquiv (c, a)

private def rsBobSelBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) (t : Fin 14) :
    Fin (rsBobLen m) :=
  finProdFinEquiv (c, ⟨t.val, by omega⟩)

private def rsBobMaskBitIdx {m : ℕ} (c : Fin (rsCoordCount m)) : Fin (rsBobLen m) :=
  finProdFinEquiv (c, ⟨14, by decide⟩)

/-- Decode Alice's bit string of length `rsAliceLen m` into her `rsMatrix m` table. -/
private def rsDecodeAlice (m : ℕ) (x : BitString (rsAliceLen m)) :
    Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool :=
  fun c a => x (rsAliceBitIdx c a)

/-- Decode Bob's bit string of length `rsBobLen m` into his selection-and-mask pair `(V, w)`. -/
private def rsDecodeBob (m : ℕ) (y : BitString (rsBobLen m)) :
    (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool) :=
  (fun c => bitsToFin14 fun t => y (rsBobSelBitIdx c t), fun c => y (rsBobMaskBitIdx c))

/-- Right-inverse encoding of Alice's `rsMatrix m` input into `BitString (rsAliceLen m)`. -/
private def rsEncodeAlice (m : ℕ) (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) :
    BitString (rsAliceLen m) :=
  fun idx => let p := finProdFinEquiv.symm idx; x p.1 p.2

private theorem rsDecodeAlice_encode {m : ℕ}
    (x : Fin (rsCoordCount m) → Fin rsGadgetWidth → Bool) :
    rsDecodeAlice m (rsEncodeAlice m x) = x := by
  funext c a
  simp only [rsDecodeAlice, rsEncodeAlice, rsAliceBitIdx, Equiv.symm_apply_apply]

/-- Right-inverse encoding of Bob's `rsMatrix m` input into `BitString (rsBobLen m)`. -/
private def rsEncodeBob (m : ℕ)
    (vw : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :
    BitString (rsBobLen m) :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.2.val = 14 then vw.2 p.1 else (vw.1 p.1).val.testBit p.2.val

private theorem rsDecodeBob_encode {m : ℕ}
    (vw : (Fin (rsCoordCount m) → Fin rsGadgetWidth) × (Fin (rsCoordCount m) → Bool)) :
    rsDecodeBob m (rsEncodeBob m vw) = vw := by
  refine Prod.ext (funext fun c => (bitsToFin14_eq_iff _ _).2 fun t => ?_) (funext fun c => ?_)
  · simp [rsEncodeBob, rsBobSelBitIdx, show t.val ≠ 14 by omega]
  · simp [rsDecodeBob, rsEncodeBob, rsBobMaskBitIdx]

/-- The `n`-bit slice of our explicit depth-3 `AC⁰` language: uses the largest parameter
`m = rsParam n` with `rsInputLen m ≤ n` (and outputs `false` when `m = 0`). -/
def rsSlice (n : ℕ) (z : BitString n) : Bool :=
  if rsParam n = 0 then false
  else
    let m := rsParam n
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    let x : BitString (rsAliceLen m) := fun i => z ⟨i.val, by omega⟩
    let y : BitString (rsBobLen m) := fun j => z ⟨rsAliceLen m + j.val, by omega⟩
    rsMatrix m (rsDecodeAlice m x) (rsDecodeBob m y)

/-- The explicit depth-3 `AC⁰` language `Language.ofSlices rsSlice`. -/
@[expose] def rsLang : Language Bool :=
  Language.ofSlices rsSlice

private theorem rsSlice_eq_of_rsParam_eq {n m : ℕ} (hm : rsParam n = m) (hm0 : m ≠ 0)
    (z : BitString n) :
    rsSlice n z = rsMatrix m
      (rsDecodeAlice m fun i => z ⟨i.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩)
      (rsDecodeBob m fun j => z ⟨rsAliceLen m + j.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩) := by
  subst hm
  simp only [rsSlice, hm0, ↓reduceIte]

/-- Sign-rank lower bound on the canonical Alice/Bob split of `rsSlice (rsInputLen m)`. -/
theorem two_pow_le_signRank_rsSlice (m : ℕ) :
    2 ^ m ≤ signRank (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
      rsSlice (rsInputLen m) (Fin.append x y)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact signRank_pos _
  refine (two_pow_le_signRank_rsMatrix m).trans ?_
  convert signRank_comap_le (fun (x : BitString (rsAliceLen m)) (y : BitString (rsBobLen m)) =>
    rsSlice (rsInputLen m) (Fin.append x y)) (rsEncodeAlice m) (rsEncodeBob m) using 1
  congr 1
  funext x y
  rw [rsSlice_eq_of_rsParam_eq (rsParam_rsInputLen m) (by omega)]
  exact (congrArg₂ (rsMatrix m)
    ((congrArg (rsDecodeAlice m) (funext fun i => Fin.append_left _ _ i)).trans
      (rsDecodeAlice_encode x))
    ((congrArg (rsDecodeBob m) (funext fun j => Fin.append_right _ _ j)).trans
      (rsDecodeBob_encode y))).symm

/-! #### Explicit depth-3 `AC⁰` circuit construction for `rsSlice n` -/

/-- A single positive or negated input literal over `Unbounded.signature`. -/
private def litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) : Circuit Unbounded.signature n 1 :=
  if pos then Circuit.wiring Unbounded.signature (fun _ => idx)
  else Circuit.oneGate (σ := Unbounded.signature) .not (fun _ => idx)

private theorem eval_litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) (z : BitString n) :
    (litCircuit idx pos).eval Unbounded.interpretation z 0 = decide (z idx = pos) := by
  cases pos <;> cases h : z idx <;> simp [litCircuit, h]

private theorem size_oneGate_comp_pi_le {n k : ℕ} (op : Unbounded.Op) (h : op.arity = k)
    (cs : Fin k → Circuit Unbounded.signature n 1) {B : ℕ}
    (hcs : ∀ j, (cs j).size ≤ B) :
    ((Circuit.oneGate (σ := Unbounded.signature) op (Fin.cast h)).comp (Circuit.pi cs)).size ≤
      k * B + 1 := by
  simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have := (sum_le_sum fun j _ => hcs j).trans_eq (by simp : ∑ _j : Fin k, B = k * B)
  omega

/-- Bottom-layer literal circuits testing `(V c = a) ∧ (w c = b) ∧ (x c a = !b)`. -/
private def rsTermLits {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) :
    Fin 16 → Circuit Unbounded.signature n 1 := fun l =>
  if hl : l.val < 14 then
    litCircuit ⟨rsAliceLen m + (rsBobSelBitIdx c ⟨l.val, hl⟩).val,
      by have := (rsBobSelBitIdx c ⟨l.val, hl⟩).isLt; omega⟩ (a.val.testBit l.val)
  else if l.val = 14 then
    litCircuit ⟨rsAliceLen m + (rsBobMaskBitIdx c).val,
      by have := (rsBobMaskBitIdx c).isLt; omega⟩ b
  else
    litCircuit ⟨(rsAliceBitIdx c a).val, by have := (rsAliceBitIdx c a).isLt; omega⟩ (!b)

/-- Bottom-layer 16-literal conjunction circuit for `(c, a, b)`. -/
private def rsTermCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and 16) id).comp
    (Circuit.pi (rsTermLits hle c a b))

/-- Middle-layer OR circuit for Minsky–Papert block `i`. -/
private def rsBlockCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) (i : Fin m) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or (rsBlockCount m * rsGadgetWidth * 2)) id).comp
    (Circuit.pi fun r =>
      let p := rsTermIdxEquiv m r
      rsTermCircuit hle (finProdFinEquiv (i, p.blockBit)) p.gadget p.mask)

/-- Top-layer `AND ∘ OR ∘ AND` circuit computing `rsMatrix m` on the first `rsInputLen m` bits. -/
private def rsSliceCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and m) id).comp
    (Circuit.pi (rsBlockCircuit hle))

private theorem eval_rsTermCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (c : Fin (rsCoordCount m)) (a : Fin rsGadgetWidth) (b : Bool) (z : BitString n) :
    (rsTermCircuit hle c a b).eval Unbounded.interpretation z 0 = true ↔
      (bitsToFin14 (fun t => z ⟨rsAliceLen m + (rsBobSelBitIdx c t).val,
          by have := (rsBobSelBitIdx c t).isLt; omega⟩) = a ∧
        z ⟨rsAliceLen m + (rsBobMaskBitIdx c).val,
          by have := (rsBobMaskBitIdx c).isLt; omega⟩ = b ∧
        z ⟨(rsAliceBitIdx c a).val, by have := (rsAliceBitIdx c a).isLt; omega⟩ = !b) := by
  simp only [rsTermCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_and,
    Circuit.eval_pi, id, decide_eq_true_eq, bitsToFin14_eq_iff, rsTermLits]
  refine ⟨fun hall => ⟨fun t => by
      simpa only [t.isLt, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] using
        hall ⟨t.val, by omega⟩,
    by simpa [eval_litCircuit] using hall ⟨14, by omega⟩,
    by simpa [eval_litCircuit] using hall ⟨15, by omega⟩⟩, fun ⟨hV, hw, hx⟩ l => ?_⟩
  split_ifs with hl h14 <;> rw [eval_litCircuit, decide_eq_true_eq]
  exacts [hV ⟨l.val, hl⟩, hw, hx]

private theorem eval_rsBlockCircuit {n m : ℕ} (hle : rsAliceLen m + rsBobLen m ≤ n)
    (i : Fin m) (z : BitString n) :
    (rsBlockCircuit hle i).eval Unbounded.interpretation z 0 = true ↔
      ∃ j : Fin (rsBlockCount m),
        xor (z ⟨(rsAliceBitIdx (finProdFinEquiv (i, j))
          (bitsToFin14 fun t => z ⟨rsAliceLen m + (rsBobSelBitIdx (finProdFinEquiv (i, j)) t).val,
            by have := (rsBobSelBitIdx (finProdFinEquiv (i, j)) t).isLt; omega⟩)).val,
          lt_of_lt_of_le (Fin.isLt _) (by omega)⟩)
          (z ⟨rsAliceLen m + (rsBobMaskBitIdx (finProdFinEquiv (i, j))).val,
            by have := (rsBobMaskBitIdx (finProdFinEquiv (i, j))).isLt; omega⟩) = true := by
  simp only [rsBlockCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
    Circuit.eval_pi, id, decide_eq_true_eq, eval_rsTermCircuit]
  refine ⟨fun ⟨r, hV, hw, hx⟩ => ⟨(rsTermIdxEquiv m r).blockBit, by simp [hV, hw, hx]⟩,
    fun ⟨j, hj⟩ => ?_⟩
  set c := finProdFinEquiv (i, j)
  set b := z ⟨rsAliceLen m + (rsBobMaskBitIdx c).val, by have := (rsBobMaskBitIdx c).isLt; omega⟩
  refine ⟨(rsTermIdxEquiv m).symm ⟨j, bitsToFin14 fun t =>
    z ⟨rsAliceLen m + (rsBobSelBitIdx c t).val, by have := (rsBobSelBitIdx c t).isLt; omega⟩,
    b⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl, rfl, by
    simpa only [c, b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.true_xor] using
      congrArg (· ^^ b) hj⟩

private theorem size_rsSliceCircuit_le {n m : ℕ} (hm : 1 ≤ m)
    (hle : rsAliceLen m + rsBobLen m ≤ n) :
    (rsSliceCircuit hle).size ≤ 35 * n + 1 := by
  have hC : (rsSliceCircuit hle).size ≤ m * (34 * (rsBlockCount m * rsGadgetWidth) + 1) + 1 :=
    size_oneGate_comp_pi_le (.and m) rfl (rsBlockCircuit hle) fun _ =>
      (size_oneGate_comp_pi_le (.or _) rfl _ (B := 17) fun _ =>
        (size_oneGate_comp_pi_le (.and 16) rfl _ (B := 1) fun _ => by
          simp only [rsTermLits, litCircuit]
          split_ifs <;> simp).trans (by decide)).trans_eq (by ring)
  have h1 : 1 ≤ m ^ 3 := one_le_pow₀ hm
  simp only [rsAliceLen, rsBlockCount, rsGadgetWidth] at hle hC
  nlinarith

/-- **Explicit linear-size depth-3 `AC⁰` circuit for `rsSlice n`**: for every `n`, `rsSlice n` is
computed by an `AND ∘ OR ∘ AND` circuit over `Unbounded.signature` of AND/OR depth at most `3`,
total depth (counting negations) at most `4`, and size at most `35 * n + 1`. -/
theorem exists_depth_three_circuit_rsSlice (n : ℕ) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (rsSlice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 35 * n + 1 := by
  by_cases hm0 : rsParam n = 0
  · exact ⟨Unbounded.constCircuit (Signature.Hom.id _) false,
      fun z => funext fun _ => by simp [Unbounded.eval_constCircuit, rsSlice, hm0],
      by simp [Unbounded.constCircuit, Unbounded.andOrCost],
      (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) false).trans (by omega),
      (Unbounded.size_constCircuit (φ := Signature.Hom.id _) false).trans_le (by omega)⟩
  · set m := rsParam n with hm_def
    have hle : rsInputLen m ≤ n := rsInputLen_rsParam_le n
    have hlits_dw (c a b l) : (rsTermLits hle c a b l).depthWith Unbounded.andOrCost ≤ 0 := by
      simp only [rsTermLits, litCircuit]
      split_ifs <;> circuit_bound [Unbounded.andOrCost]
    have hlits_d (c a b l) : (rsTermLits hle c a b l).depth ≤ 1 := by
      simp only [rsTermLits, litCircuit]
      split_ifs <;> circuit_bound
    refine ⟨rsSliceCircuit hle, fun z => funext fun o => ?_,
      by circuit_bound [rsSliceCircuit, rsBlockCircuit, rsTermCircuit, hlits_dw,
        Unbounded.andOrCost],
      by circuit_bound [rsSliceCircuit, rsBlockCircuit, rsTermCircuit, hlits_d],
      size_rsSliceCircuit_le (by omega) hle⟩
    rw [Subsingleton.elim o 0, Circuits.single_apply, Bool.eq_iff_iff,
      rsSlice_eq_of_rsParam_eq hm_def.symm hm0]
    simp only [rsSliceCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
      Unbounded.interpretation_and, Circuit.eval_pi, id, decide_eq_true_eq, eval_rsBlockCircuit,
      rsMatrix, patternFun, mpFlat, mpFunc]
    rfl

/-- **The explicit Razborov–Sherstov language lies in `AC⁰`** (computed by linear-size depth-3
`AND ∘ OR ∘ AND` circuits). -/
theorem rsLang_mem_AC0 : rsLang ∈ AC0 :=
  ConstDepth.mem_iff.2 ⟨4, fun n => 35 * n + 1, by fun_prop, fun n =>
    let ⟨C, hcomp, _, hdepth, hsize⟩ := exists_depth_three_circuit_rsSlice n
    ⟨C, by simpa only [rsLang, Language.slice_ofSlices] using hcomp, hdepth, hsize⟩⟩

end BitEncodingAndAC0

/-! ### `Σ₂^{cc} ⊄ UPP^{cc}` -/

section Sigma2VsUPP

/-- A Boolean function `f : X → Y → Bool` has a `Σ₂` communication protocol of cost `c` when there
exist `k₁ + k₂ ≤ c` and a family `g : BitString k₁ → X → Y → Bool` such that `f x y = true` iff
`∃ u, g u x y = true`, where every `g u` has co-nondeterministic communication complexity at most
`k₂` [GoosPitassiWatson2018Landscape]. -/
@[expose] def HasSigma2Protocol {X Y : Type*} (f : X → Y → Bool) (c : ℕ) : Prop :=
  ∃ (k₁ k₂ : ℕ), k₁ + k₂ ≤ c ∧ ∃ g : BitString k₁ → X → Y → Bool,
    (∀ x y, f x y = true ↔ ∃ u : BitString k₁, g u x y = true) ∧
    ∀ u : BitString k₁, Nondeterministic.ecomplexityFun false (g u) Set.univ Set.univ ≤ k₂

/-- The `Σ₂` communication complexity of a Boolean function `f`. -/
noncomputable def sigma2ComplexityFun {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  ⨅ c : {c : ℕ // HasSigma2Protocol f c}, (c.val : ℕ∞)

/-- Lower bounds on `sigma2ComplexityFun f` are lower bounds on the cost of every `Σ₂` protocol. -/
theorem le_sigma2ComplexityFun_iff {X Y : Type*} {f : X → Y → Bool} {c : ℕ∞} :
    c ≤ sigma2ComplexityFun f ↔ ∀ k : ℕ, HasSigma2Protocol f k → c ≤ k :=
  ENat.le_iInf_subtype_natCast_iff (d := id)

/-- `sigma2ComplexityFun f ≤ c` holds iff `f` admits a `Σ₂` communication protocol of cost `c`. -/
theorem sigma2ComplexityFun_le_iff {X Y : Type*} {f : X → Y → Bool} {c : ℕ} :
    sigma2ComplexityFun f ≤ c ↔ HasSigma2Protocol f c :=
  (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, ⟨k₁, k₂, hk, g, hiff, hcov⟩, hle⟩ => ⟨k₁, k₂, hk.trans hle, g, hiff, hcov⟩,
      fun h => ⟨c, h, le_rfl⟩⟩

/-- The communication complexity class `Σ₂^{cc}` of families of two-party Boolean functions
computable with `Σ₂` communication cost polylogarithmic in the input length `n`. -/
@[expose] def Sigma2CC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, sigma2ComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- Checked non-vacuity witness for `UPPCC`: two-party equality on `n`-bit strings has
unbounded-error communication complexity at most `3` for every `n`. -/
theorem equality_mem_UPPCC : (fun n (x y : BitString n) => equality x y) ∈ UPPCC :=
  ⟨fun _ => 3, by fun_prop, fun _ => PrivateCoin.uppComplexityFun_equality_le_three⟩

private theorem hasSigma2Protocol_of_eq_false {X Y : Type*} {f : X → Y → Bool}
    (hf : ∀ x y, f x y = false) : HasSigma2Protocol f 0 :=
  ⟨0, 0, le_rfl, fun _ _ _ => false, fun x y => by simp [hf], fun _ =>
    Nondeterministic.ecomplexity_le_iff.2 ⟨fun _ => (Set.univ, Set.univ),
      Nondeterministic.isCover_fun_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => ⟨fun i => i.elim0, trivial, trivial⟩⟩⟩⟩

/-- `!rsMatrix m` has `Σ₂` communication cost at most
`⌈log₂ m⌉ + ⌈log₂ (2 * 2 ^ 14 * 256 m³)⌉ = O(log m)`. -/
theorem hasSigma2Protocol_not_rsMatrix (m : ℕ) :
    HasSigma2Protocol (fun x y => !rsMatrix m x y)
      (Nat.clog 2 m + Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hasSigma2Protocol_of_eq_false fun _ _ => by
      simp [rsMatrix, patternFun, mpFlat, mpFunc]
  set k₁ := Nat.clog 2 m
  let decodeU (u : BitString k₁) : Fin m :=
    if h : (BitString.equivFin k₁ u).val < m then ⟨_, h⟩ else ⟨0, hm⟩
  refine ⟨k₁, Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2), le_rfl,
    fun u x vw => decide (∀ j : Fin (rsBlockCount m),
      patternProj x vw (finProdFinEquiv (decodeU u, j)) = false),
    fun x vw => ?_, fun u => ?_⟩
  · simp only [rsMatrix, patternFun, mpFlat, mpFunc, Function.comp_apply, Bool.not_eq_true',
      decide_eq_false_iff_not, not_forall, not_exists, Bool.not_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨i, hi⟩ =>
      ⟨(BitString.equivFin k₁).symm ⟨i.val, i.isLt.trans_le (Nat.le_pow_clog one_lt_two m)⟩,
        fun j => by
          simpa only [decodeU, Equiv.apply_symm_apply, i.isLt, ↓reduceDIte, Fin.eta] using hi j⟩,
      fun ⟨u, hu⟩ => ⟨decodeU u, hu⟩⟩
  · refine Nondeterministic.ecomplexity_le_clog ?_
    simpa only [Fintype.card_fin] using ((Nondeterministic.isCover_fun_iff
      (C := fun r : Fin (rsBlockCount m * rsGadgetWidth * 2) =>
        let p := rsTermIdxEquiv m r
        let c := finProdFinEquiv (decodeU u, p.blockBit)
        ({x | x c p.gadget = !p.mask}, {vw | vw.1 c = p.gadget ∧ vw.2 c = p.mask}))).2
      ⟨fun r x _ hx vw _ hvw => by
        simp only [Set.mem_ofPred_eq] at hx hvw
        exact decide_eq_false (not_forall.2 ⟨(rsTermIdxEquiv m r).blockBit, by
          simp only [patternProj, hvw.1, hvw.2, hx]
          grind⟩),
      fun x _ vw _ hgf => by
        obtain ⟨j, hj⟩ : ∃ j, ¬ patternProj x vw (finProdFinEquiv (decodeU u, j)) = false := by
          simpa only [decide_eq_false_iff_not, not_forall] using hgf
        set c := finProdFinEquiv (decodeU u, j)
        exact ⟨(rsTermIdxEquiv m).symm ⟨j, vw.1 c, vw.2 c⟩,
          by simpa only [Equiv.apply_symm_apply, Set.mem_ofPred_eq, patternProj, c,
            Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.true_xor] using
            congrArg (· ^^ vw.2 c) (Bool.eq_true_of_not_eq_false hj),
          by simp [Equiv.apply_symm_apply, c]⟩⟩).coverNumber_le

/-- The padded two-party communication family on `BitString n × BitString n` separating `Σ₂^{cc}`
from `UPP^{cc}`. -/
def rsCommFamily (n : ℕ) (x y : BitString n) : Bool :=
  if rsParam n = 0 then false
  else
    let m := rsParam n
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    !rsMatrix m
      (rsDecodeAlice m fun i => x ⟨i.val, by omega⟩)
      (rsDecodeBob m fun j => y ⟨j.val, by omega⟩)

private theorem rsCommFamily_eq_of_rsParam_eq {n m : ℕ} (hm : rsParam n = m) (hm0 : m ≠ 0)
    (x y : BitString n) :
    rsCommFamily n x y = !rsMatrix m
      (rsDecodeAlice m fun i => x ⟨i.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩)
      (rsDecodeBob m fun j => y ⟨j.val, by
        have := rsInputLen_rsParam_le n
        rw [hm, rsInputLen] at this
        omega⟩) := by
  subst hm
  simp only [rsCommFamily, hm0, ↓reduceIte]

/-- `rsCommFamily ∈ Σ₂^{cc}` (with `O(log n)` cost). -/
theorem rsCommFamily_mem_Sigma2CC : rsCommFamily ∈ Sigma2CC := by
  refine ⟨fun l => 4 * l + 30, by fun_prop, fun n => ?_⟩
  by_cases hm0 : rsParam n = 0
  · exact ((sigma2ComplexityFun_le_iff (c := 0)).2 <|
      hasSigma2Protocol_of_eq_false fun _ _ => by simp [rsCommFamily, hm0]).trans
      (by exact_mod_cast Nat.zero_le _)
  · set m := rsParam n with hm_def
    have hle : rsAliceLen m + rsBobLen m ≤ n := rsInputLen_rsParam_le n
    obtain ⟨k₁, k₂, hk, g, hg_iff, hg_cov⟩ := hasSigma2Protocol_not_rsMatrix m
    let fA (x : BitString n) := rsDecodeAlice m fun i => x ⟨i.val, by omega⟩
    let fB (y : BitString n) := rsDecodeBob m fun j => y ⟨j.val, by omega⟩
    refine (sigma2ComplexityFun_le_iff.2 ⟨k₁, k₂, le_rfl, fun u x y => g u (fA x) (fB y),
      fun x y => (rsCommFamily_eq_of_rsParam_eq hm_def.symm hm0 x y).symm ▸ hg_iff (fA x) (fB y),
      fun u => by
        obtain ⟨C, hC⟩ := Nondeterministic.ecomplexity_le_iff.1 (hg_cov u)
        obtain ⟨h1, h2⟩ := Nondeterministic.isCover_fun_iff.1 hC
        exact Nondeterministic.ecomplexity_le_iff.2
          ⟨fun v => (fA ⁻¹' (C v).1, fB ⁻¹' (C v).2),
            Nondeterministic.isCover_fun_iff.2
              ⟨fun v x _ hx y _ hy => h1 v _ trivial hx _ trivial hy,
                fun x _ y _ hgf => h2 _ trivial _ trivial hgf⟩⟩⟩).trans ?_
    have hm_le_n : m ≤ n := (le_rsInputLen m).trans hle
    have hclog1 : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hm_le_n
    have hclog2 : Nat.clog 2 (rsBlockCount m * rsGadgetWidth * 2) ≤ 3 * Nat.clog 2 n + 23 :=
      Nat.clog_le_of_le_pow <| by
        have h3 := Nat.pow_le_pow_left (hm_le_n.trans (Nat.le_pow_clog one_lt_two n)) 3
        rw [rsBlockCount, rsGadgetWidth, show 2 ^ (3 * Nat.clog 2 n + 23) =
          2 ^ 23 * (2 ^ Nat.clog 2 n) ^ 3 by rw [← pow_mul, mul_comm, ← pow_add, add_comm]]
        omega
    exact_mod_cast (by omega : k₁ + k₂ ≤ 4 * (Nat.clog 2 n + 1) + 30)

/-- `rsCommFamily ∉ UPP^{cc}`: unbounded-error complexity is `Ω(n^{1/4})`, beating every
polylogarithmic bound. -/
theorem rsCommFamily_notMem_UPPCC : rsCommFamily ∉ UPPCC := by
  rintro ⟨p, hp, hbound⟩
  have hclog (k : ℕ) : Nat.clog 2 (rsInputLen (2 ^ k)) + 1 ≤ 4 * k + 24 :=
    Nat.add_le_add_right (Nat.clog_le_of_le_pow <| by
      rw [rsInputLen_eq, ← pow_mul, mul_comm k 4, pow_add, mul_comm (2 ^ (4 * k))]
      exact Nat.mul_le_mul_right _ (by decide)) 1
  obtain ⟨k, hk_lt⟩ := (hp.comp
    ((by fun_prop : PolynomiallyBounded fun k => 4 * k + 24).mono_of_le
      hclog)).eventually_lt_two_pow.exists
  set m := 2 ^ k
  let embA x : BitString (rsInputLen m) :=
    fun i => if hi : i.val < rsAliceLen m then rsEncodeAlice m x ⟨i.val, hi⟩ else false
  let embB y : BitString (rsInputLen m) :=
    fun j => if hj : j.val < rsBobLen m then rsEncodeBob m y ⟨j.val, hj⟩ else false
  have heq : (fun x y => rsCommFamily (rsInputLen m) (embA x) (embB y)) =
      fun x y => !rsMatrix m x y := funext fun x => funext fun y => by
    rw [rsCommFamily_eq_of_rsParam_eq (rsParam_rsInputLen m) (by positivity)]
    simp only [embA, embB, Fin.isLt, ↓reduceDIte, Fin.eta, rsDecodeAlice_encode, rsDecodeBob_encode]
  have hle_nat : m ≤ p (Nat.clog 2 (rsInputLen m) + 1) := by
    exact_mod_cast (Nat.cast_le.2 <| (Nat.pow_le_pow_iff_right one_lt_two).1 <|
      (two_pow_le_signRank_rsMatrix m).trans <| (signRank_not _).symm.trans_le <|
        (heq ▸ signRank_comap_le _ embA embB).trans (Nat.le_pow_clog one_lt_two _)).trans
      ((PrivateCoin.clog_signRank_le_uppComplexityFun _).trans (hbound (rsInputLen m)))
  omega

/-- **Unconditional separation `Σ₂^{cc} ⊄ UPP^{cc}`** [RazborovSherstov2010]. -/
theorem Sigma2CC_not_subset_UPPCC : ¬ Sigma2CC ⊆ UPPCC :=
  fun h => rsCommFamily_notMem_UPPCC (h rsCommFamily_mem_Sigma2CC)

end Sigma2VsUPP

/-! ### Exponential lower bounds for `THR_∞ ∘ SYM`, `THR_∞ ∘ THR_{poly}`, and `THR_∞ ∘ AND` -/

section DepthTwoRealThresholdLowerBounds

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.WeightedThreshold

/-- **Exponential `THR_∞ ∘ SYM` lower bound on `rsSlice`:** for every `m : ℕ`, any canonical
`WeightedThreshold.ThrOfSymGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)`. -/
theorem two_pow_le_thrOfSym_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfSymGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.gateCount * (C.maxBottomFanIn / 2 + 1) := by
  have := two_pow_le_signRank_rsSlice m
  simp_rw [← h] at this
  exact this.trans (WeightedThreshold.signRank_le_one_add_mul_thrOfSym C)

/-- **Exponential `THR_∞ ∘ THR_W` lower bound on `rsSlice`:** for every `m : ℕ`, any canonical
`WeightedThreshold.ThrOfPolyThrGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`. -/
theorem two_pow_le_thrOfPolyThr_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfPolyThrGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) := by
  have := two_pow_le_signRank_rsSlice m
  simp_rw [← h] at this
  exact this.trans (WeightedThreshold.signRank_le_one_add_mul_thrOfPolyThr C)

/-- **Exponential `THR_∞ ∘ AND` lower bound on `rsSlice`:** for every `m : ℕ`, any
`WeightedThreshold.ThrOfAndGate (rsInputLen m)` computing `rsSlice (rsInputLen m)` satisfies
`2 ^ m ≤ 1 + C.termCount`. -/
theorem two_pow_le_thrOfAnd_rsSlice {m : ℕ}
    (C : WeightedThreshold.ThrOfAndGate (rsInputLen m))
    (h : ∀ z : BitString (rsInputLen m), C.eval z = rsSlice (rsInputLen m) z) :
    2 ^ m ≤ 1 + C.termCount := by
  have := two_pow_le_signRank_rsSlice m
  simp_rw [← h] at this
  exact this.trans ((WeightedThreshold.signRank_thrOfAnd_le C).trans_eq (Nat.add_comm _ 1))

/-- **`rsLang ∉ WeightedThreshold.ThrOfSymClass`**: no polynomial-size, polynomial-fan-in
`THR_∞ ∘ SYM` circuit family (even with unrestricted real top weights and threshold) decides
`rsLang`. -/
theorem rsLang_notMem_thrOfSymClass :
    (rsLang : Set (List Bool)) ∉ WeightedThreshold.ThrOfSymClass := by
  rintro ⟨s, hs, hC⟩
  have h1 : PolynomiallyBounded fun m => s (rsInputLen m) :=
    hs.comp ((by fun_prop : PolynomiallyBounded fun m => 4198144 * m ^ 4).mono_of_le
      fun m => (rsInputLen_eq m).le)
  obtain ⟨m, hlt⟩ := ((PolynomiallyBounded.const 1).add
    (h1.mul ((h1.div (fun _ => 2)).add (PolynomiallyBounded.const 1)))).eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hC (rsInputLen m)
  have hlb := two_pow_le_thrOfSym_rsSlice C fun z =>
    Bool.eq_iff_iff.2 ((heval z).symm.trans (show List.ofFn z ∈ rsLang ↔ _ by
      rw [← Language.slice_ofSlices rsSlice (rsInputLen m), ← rsLang]
      simp [Language.slice]))
  have := Nat.mul_le_mul hg (Nat.add_le_add_right (Nat.div_le_div_right (c := 2) hfan) 1)
  omega

/-- **Unconditional separation `AC⁰ ⊄ THR_∞ ∘ SYM`** [RazborovSherstov2010]: an explicit depth-3
`AC⁰` language (`rsLang`) cannot be computed by any polynomial-size, polynomial-fan-in depth-2
circuit with an unrestricted real-weight top threshold gate over symmetric bottom gates
(`WeightedThreshold.ThrOfSymClass`). -/
theorem AC0_not_subset_thrOfSymClass :
    ¬ (AC0 : Set (Set (List Bool))) ⊆ WeightedThreshold.ThrOfSymClass :=
  fun h => rsLang_notMem_thrOfSymClass (h rsLang_mem_AC0)

/-- **Unconditional separation `AC⁰ ⊄ THR_∞ ∘ THR_{poly}`** [RazborovSherstov2010]: an explicit
depth-3 `AC⁰` language cannot be computed by any polynomial-size, polynomial-bottom-weight depth-2
threshold circuit with unrestricted real top weights (`WeightedThreshold.ThrOfPolyThrClass`). -/
theorem AC0_not_subset_thrOfPolyThrClass :
    ¬ (AC0 : Set (Set (List Bool))) ⊆ WeightedThreshold.ThrOfPolyThrClass :=
  fun h => AC0_not_subset_thrOfSymClass
    (h.trans WeightedThreshold.thrOfPolyThrClass_subset_thrOfSymClass)

end DepthTwoRealThresholdLowerBounds

end Cslib.Communication

end
