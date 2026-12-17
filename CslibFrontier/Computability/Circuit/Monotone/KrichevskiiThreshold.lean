/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.IntervalCases

/-!
# Krichevskii–Hansel Exact Monotone Formula Complexity and Linear Circuit Separation

This module formalizes exact and asymptotic lower and upper bounds for the monotone formula leaf
size (`Formula.leafSize`, counting variable input leaves with constants at weight zero [Jukna2012],
minimized by extended-valued `Cslib.Circuits.Monotone.eformulaSize : BooleanFunction n → ℕ∞`, which
takes value `⊤` on non-monotone functions) of threshold functions
(`Cslib.threshold`) and graph-edge functions, together with the linear monotone circuit separation
for `Cslib.threshold n 2`:

1. **Exact monotone formula leaf size for `threshold n 2` (`eformulaSize_threshold_two`)**
   ([Hansel1964], [Krichevskii1964]):
   For every `n : ℕ`, the minimum monotone formula leaf size `eformulaSize (threshold n 2)` equals
   `krichevskiiBound n` (`0` for `n ≤ 1`, and
   `n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1)` for `2 ≤ n`, which simplifies to `k * 2 ^ k`
   at `n = 2 ^ k`). The lower bound propagates constants upward (`elimConst`), tracks the 4-case
   leaf-accounting inequality `d_G(i) + 1_{G(e_i)} ≤ G.leafSizeIn {i}` at `AND` gates, proves the
   discrete Kraft inequality `∑ i, 2 ^ (-(d_G i : ℤ)) ≤ 1` via Hansel's bipartite-covering
   method ([Hansel1964], [KatonaSzemeredi1967]), and minimizes `∑ i, d_G i` exactly to
   `krichevskiiBound n`. The upper bound is realized explicitly by divide-and-conquer
   `th2Formula n`, and `n_mul_logb_le_leafSize_threshold_two` gives the immediate corollary
   `n * Real.logb 2 n ≤ F.leafSize`.
2. **General graph-edge monotone formula lower bound (`leafSize_ge_of_graphEdgeFn`,
   `eformulaSize_ge_of_graphEdgeFn`)**:
   For any `n : ℕ` and any graph `H : SimpleGraph (Fin n)` with independence number at most `α`,
   every monotone formula computing `graphEdgeFn H` satisfies
   `F.leafSize ≥ n * Real.logb 2 (n / α)`, hence
   `⌈n * Real.logb 2 (n / α)⌉ ≤ eformulaSize (graphEdgeFn H)`.
3. **General `threshold n k` lower bound**
   (`leafSize_threshold_ge`, `n_mul_logb_le_leafSize_threshold`):
   For `2 ≤ k ≤ n`, setting `k - 2` variables to `true` across all `(k - 2)`-subsets reduces
   `Cslib.threshold n k` to `Cslib.threshold (n - k + 2) 2`, giving
   `(n - k + 2) * F.leafSize ≥ n * krichevskiiBound (n - k + 2)` and
   `F.leafSize ≥ n * Real.logb 2 (n - k + 2)`.
4. **Monotone circuit vs. formula gate-count separation (`th2Circuit`,
   `th2Circuit_size_lt_formula_size`, `th2Circuit_log_separation`,
   `th2Circuit_superconstant_separation`)** ([Jukna2012]):
   For every `n ≥ 2`, `th2Circuit n hn : Circuit Monotone.signature n 1` computes
   `single (Cslib.threshold n 2)` using binary monotone gates (`Circuit.FanInAtMost 2`) with exact
   gate count `3 * n - 5`. Since every binary monotone formula `F` satisfies
   `F.leafSize ≤ F.size + 1` (`Formula.leafSize_le`, where `F.size = F.toCircuit.size` counts
   internal binary gates), `th2Circuit` has strictly fewer gates than every monotone formula
   computing `threshold n 2` for all `n ≥ 5` (`(th2Circuit n _).size < F.size`; at
   `n ∈ {2, 3, 4}`, `3 * n - 5 = krichevskiiBound n - 1` matches the optimal formula gate count),
   with quantitative logarithmic separation
   `Real.logb 2 n * (th2Circuit n hn).size < 3 * (F.size + 1)` for all `n ≥ 2` and unbounded
   multiplicative ratio `C * (th2Circuit n _).size < F.size` for every `C : ℝ` and all
   sufficiently large `n`.

## Scope

* Formulas are modeled by `Formula Monotone.signature n` under `Monotone.interpretation`, measuring
  leaf size via canonical `Formula.leafSize` (`input _ ↦ 1`, `const _ ↦ 0`), minimum leaf size via
  extended-valued `Cslib.Circuits.Monotone.eformulaSize` (`⊤` on non-monotone functions, matching
  `Monotone.eformulaDepth`), and gate count via `Formula.size`
  (`= F.toCircuit.size`).
* Monotone circuits are modeled by `Circuit Monotone.signature n 1` under
  `Monotone.interpretation`, measuring gate count via canonical `Circuit.size`.
* Only binary `and`/`or` bounds for `Cslib.threshold n k` (`k ≥ 2`) and `graphEdgeFn H` are treated
  here; the pairwise restriction bound for `k ≥ 3` matches `Ω(n log(n - k + 2))` rather than
  claiming asymptotic tightness for large `k`, and superpolynomial monotone circuit lower bounds
  (such as clique or matching) live in sibling modules under
  `CslibFrontier.Computability.Circuit.Monotone`.

## Main definitions

* `Cslib.Circuits.Monotone.eformulaSize`: least leaf size of a monotone formula computing `f`,
  or `⊤` when no monotone formula computes `f`.
* `Cslib.Circuits.Monotone.krichevskiiBound`: exact optimal leaf count `T(n)` for `threshold n 2`.
* `Cslib.Circuits.Monotone.graphEdgeFn`: monotone graph-edge indicator on `Fin n`.
* `Cslib.Circuits.Monotone.th2Formula`: explicit divide-and-conquer monotone formula computing
  `Cslib.threshold n 2` with `krichevskiiBound n` leaves.
* `Cslib.Circuits.Monotone.th2Circuit`: explicit `(3 * n - 5)`-gate binary monotone circuit
  computing `single (Cslib.threshold n 2)` for `n ≥ 2`.

## Main results

* `Cslib.Circuits.Monotone.eformulaSize_ne_top_iff`: `eformulaSize f ≠ ⊤ ↔ Monotone f`.
* `Cslib.Circuits.Monotone.eformulaSize_threshold_two`: for every `n : ℕ`,
  `eformulaSize (threshold n 2) = krichevskiiBound n`.
* `Cslib.Circuits.Monotone.leafSize_ge_of_graphEdgeFn`,
  `Cslib.Circuits.Monotone.eformulaSize_ge_of_graphEdgeFn`: for every `H : SimpleGraph (Fin n)` with
  independence number bounded by `α`, `n * Real.logb 2 (n / α) ≤ F.leafSize` and
  `⌈n * Real.logb 2 (n / α)⌉ ≤ eformulaSize (graphEdgeFn H)`.
* `Cslib.Circuits.Monotone.leafSize_threshold_ge`: for `2 ≤ k ≤ n`,
  `n * krichevskiiBound (n - k + 2) ≤ (n - k + 2) * F.leafSize`.
* `Cslib.Circuits.Monotone.th2Circuit_size_lt_formula_size`: for every `n ≥ 5` and every monotone
  formula `F` computing `threshold n 2`, `(th2Circuit n _).size < F.size`.
* `Cslib.Circuits.Monotone.th2Circuit_log_separation`,
  `Cslib.Circuits.Monotone.th2Circuit_superconstant_separation`: quantitative `Ω(log n)` and
  unbounded multiplicative gate-count separations between `th2Circuit` and monotone formulas
  computing `threshold n 2`.

## References

* [G. Hansel, *Nombre minimal de contacts de fermeture nécessaires pour réaliser une fonction
  booléenne symétrique de n variables*][Hansel1964]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [G. Katona, E. Szemerédi, *On a Problem of Graph Theory*][KatonaSzemeredi1967]
* [R. E. Krichevskii, *Complexity of contact circuits realizing a function of logical
  algebra*][Krichevskii1964]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib Finset

/-! ### Monotone formula leaf size -/

/-- The least leaf size of a monotone formula computing a Boolean function `f`, or `⊤` if no
monotone formula computes `f`: `Formula.minLeafSize` over the monotone basis (matching
`Monotone.eformulaDepth`). -/
noncomputable abbrev eformulaSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  Formula.minLeafSize interpretation f

/-- Every monotone formula computing `f` has leaf size at least `eformulaSize f`. -/
theorem eformulaSize_le {n : ℕ} {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.Computes interpretation f) : eformulaSize f ≤ F.leafSize :=
  Formula.minLeafSize_le hF

/-- Lower bounds on `eformulaSize f` are lower bounds on the leaf size of every monotone formula
computing `f`, including when there is none (`eformulaSize f = ⊤`). -/
theorem le_eformulaSize_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ eformulaSize f ↔
      ∀ F : Formula signature n, F.Computes interpretation f → k ≤ F.leafSize :=
  Formula.le_minLeafSize_iff

/-- The monotone formula leaf size of a function is finite exactly when the function is monotone. -/
theorem eformulaSize_ne_top_iff {n : ℕ} {f : BooleanFunction n} :
    eformulaSize f ≠ ⊤ ↔ Monotone f :=
  Formula.minLeafSize_ne_top_iff.trans exists_computes_iff_monotone

/-- Every monotone Boolean function is computed by a monotone formula of leaf size
`eformulaSize f`. -/
theorem exists_computes_leafSize_eq {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    ∃ F : Formula signature n,
      F.Computes interpretation f ∧ (F.leafSize : ℕ∞) = eformulaSize f :=
  Formula.exists_leafSize_eq_minLeafSize (exists_computes_of_monotone hf)

private theorem leafSize_bind {σ : Signature} {n m : ℕ} (F : Formula σ n)
    (s : Fin n → Formula σ m) :
    (F.bind s).leafSize = ∑ i : Fin n, F.leafSizeIn {i} * (s i).leafSize := by
  induction F with
  | input j =>
    simp only [Formula.input_bind, Formula.leafSizeIn_input, Finset.mem_singleton, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | gate op args ih =>
    simp only [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSizeIn_gate, ih,
      Finset.sum_mul]
    rw [Finset.sum_comm]

/-! ### Part 1: Krichevskii's leaf-size function and discrete Kraft minimization -/

/-- Exact Krichevskii–Hansel bound `T(n)` for the monotone formula leaf size of `threshold n 2`:
`0` for `n ≤ 1`, and `n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1)` for `1 ≤ n` (agreeing with
`0` at `n = 1`) ([Hansel1964], [Krichevskii1964]). -/
@[expose]
def krichevskiiBound (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1)

/-- At `n = 0`, `krichevskiiBound 0 = 0`. -/
theorem krichevskiiBound_zero : krichevskiiBound 0 = 0 := by
  unfold krichevskiiBound
  rfl

/-- At `n = 1`, `krichevskiiBound 1 = 0`. -/
theorem krichevskiiBound_one : krichevskiiBound 1 = 0 := by
  unfold krichevskiiBound
  rfl

/-- For `1 ≤ n`, `krichevskiiBound n` equals
`n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1)`. -/
theorem krichevskiiBound_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    krichevskiiBound n = n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rfl
  · unfold krichevskiiBound
    have hnot : ¬n ≤ 1 := by omega
    simp only [hnot, ↓reduceIte]

private theorem two_pow_succ_log_le_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (Nat.log 2 n + 1) ≤ n * (Nat.log 2 n + 2) := by
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ']
  nlinarith

/-- At powers of two, `krichevskiiBound (2 ^ k) = k * 2 ^ k`. -/
theorem krichevskiiBound_pow_two (k : ℕ) : krichevskiiBound (2 ^ k) = k * 2 ^ k := by
  rcases k with _ | k
  · simp [krichevskiiBound_one]
  · rw [krichevskiiBound_of_one_le (Nat.one_le_two_pow), Nat.log_pow one_lt_two (k + 1)]
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have hlin : (k + 1) * 2 ^ (k + 1) + 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * (k + 1 + 2) := by
      rw [hpow]
      ring
    omega

/-- For `m ≥ 1` with `2 ^ q ≤ m ≤ 2 ^ (q + 1)`, `krichevskiiBound m` also equals
`m * (q + 2) - 2 ^ (q + 1)` (the boundary `m = 2 ^ (q + 1)` evaluates identically). -/
private theorem krichevskiiBound_eq_on_interval {m q : ℕ} (hm_lo : 2 ^ q ≤ m)
    (hm_hi : m ≤ 2 ^ (q + 1)) (hq : 1 ≤ q) :
    krichevskiiBound m = m * (q + 2) - 2 ^ (q + 1) := by
  rcases lt_or_eq_of_le hm_hi with hlt | rfl
  · have hm1 : 1 ≤ m :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 0 ≤ q)).trans hm_lo
    have hlog : Nat.log 2 m = q :=
      Nat.log_eq_iff (Or.inr (by omega)) |>.mpr ⟨hm_lo, hlt⟩
    rw [krichevskiiBound_of_one_le hm1, hlog]
  · rw [krichevskiiBound_pow_two (q + 1)]
    have hlin : (q + 1) * 2 ^ (q + 1) + 2 ^ (q + 1) = 2 ^ (q + 1) * (q + 2) := by ring
    omega

/-- Divide-and-conquer recurrence for `krichevskiiBound`: for every `n ≥ 2`,
`krichevskiiBound n = krichevskiiBound (n / 2) + krichevskiiBound (n - n / 2) + n`. -/
theorem krichevskiiBound_recurrence {n : ℕ} (hn : 2 ≤ n) :
    krichevskiiBound n =
      krichevskiiBound (n / 2) + krichevskiiBound (n - n / 2) + n := by
  rcases lt_or_ge n 4 with hlt4 | hge4
  · interval_cases n <;> simp only [krichevskiiBound] <;> decide
  · set q := Nat.log 2 n
    have hq2 : 2 ≤ q := by
      change Nat.log 2 4 ≤ Nat.log 2 n
      exact Nat.log_mono_right hge4
    have hlo : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hq_eq : 2 ^ q = 2 * 2 ^ (q - 1) := by
      have hq1 : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq1, pow_succ']
    have hhi_eq : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
    have hL_lo : 2 ^ (q - 1) ≤ n / 2 := by omega
    have hL_hi : n / 2 ≤ 2 ^ q := by omega
    have hR_lo : 2 ^ (q - 1) ≤ n - n / 2 := by omega
    have hR_hi : n - n / 2 ≤ 2 ^ q := by omega
    have hL_hi' : n / 2 ≤ 2 ^ (q - 1 + 1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using hL_hi
    have hR_hi' : n - n / 2 ≤ 2 ^ (q - 1 + 1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using hR_hi
    have hL := krichevskiiBound_eq_on_interval hL_lo hL_hi' (by omega)
    have hR := krichevskiiBound_eq_on_interval hR_lo hR_hi' (by omega)
    have hq_sub : q - 1 + 2 = q + 1 := by omega
    have hq_sub' : q - 1 + 1 = q := by omega
    rw [hq_sub, hq_sub'] at hL hR
    have hL_pos : 2 ^ q ≤ (n / 2) * (q + 1) := by
      calc 2 ^ q = 2 * 2 ^ (q - 1) := hq_eq
        _ ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hL_lo
        _ ≤ (n / 2) * (q + 1) := by nlinarith
    have hR_pos : 2 ^ q ≤ (n - n / 2) * (q + 1) := by
      calc 2 ^ q = 2 * 2 ^ (q - 1) := hq_eq
        _ ≤ 2 * (n - n / 2) := Nat.mul_le_mul_left 2 hR_lo
        _ ≤ (n - n / 2) * (q + 1) := by nlinarith
    have hN_pos : 2 ^ (q + 1) ≤ n * (q + 2) := two_pow_succ_log_le_mul (by omega)
    have hkN : krichevskiiBound n = n * (q + 2) - 2 ^ (q + 1) :=
      krichevskiiBound_of_one_le (by omega)
    have h2pow : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by rw [pow_succ', two_mul]
    have halg : (n / 2) * (q + 1) + (n - n / 2) * (q + 1) + n = n * (q + 2) := by
      have hsplit : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
      nlinarith
    have hL_eq : krichevskiiBound (n / 2) + 2 ^ q = (n / 2) * (q + 1) := by
      rw [hL, Nat.sub_add_cancel hL_pos]
    have hR_eq : krichevskiiBound (n - n / 2) + 2 ^ q = (n - n / 2) * (q + 1) := by
      rw [hR, Nat.sub_add_cancel hR_pos]
    have hkN_eq : krichevskiiBound n + (2 ^ q + 2 ^ q) = n * (q + 2) := by
      rw [hkN, ← h2pow, Nat.sub_add_cancel hN_pos]
    linarith

/-- Convexity of `x ↦ x * log₂ x` on `[2 ^ q, 2 ^ (q + 1)]` bounds `n * log₂ n` by the secant
`krichevskiiBound n` for every `n : ℕ`. -/
theorem n_mul_logb_le_krichevskiiBound (n : ℕ) :
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (krichevskiiBound n : ℝ) := by
  rcases lt_or_ge n 2 with hn1 | hn2
  · interval_cases n <;> simp [krichevskiiBound_zero, krichevskiiBound_one]
  · set q := Nat.log 2 n
    have hlo_nat : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi_nat : n < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have ha_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hlo : (2 : ℝ) ^ q ≤ (n : ℝ) := by exact_mod_cast hlo_nat
    have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by exact_mod_cast hhi_nat.le
    let t : ℝ := ((n : ℝ) - (2 : ℝ) ^ q) / (2 : ℝ) ^ q
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) ha_pos.le
    have h2pow : (2 : ℝ) ^ (q + 1) - (2 : ℝ) ^ q = (2 : ℝ) ^ q := by ring
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_one ha_pos]
      linarith
    have hsum_t : (1 - t) + t = 1 := by ring
    have hpt : (1 - t) * (2 : ℝ) ^ q + t * (2 : ℝ) ^ (q + 1) = (n : ℝ) := by
      dsimp only [t]
      field_simp [ha_pos.ne']
      ring
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha_pos.le)
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (q + 1)))
      (sub_nonneg.mpr ht1) ht0 hsum_t
    dsimp only at hconv
    simp only [smul_eq_mul] at hconv
    rw [hpt] at hconv
    have hlog_q : Real.log ((2 : ℝ) ^ q) = (q : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hlog_q1 : Real.log ((2 : ℝ) ^ (q + 1)) = ((q + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hrhs : (1 - t) * ((2 : ℝ) ^ q * Real.log ((2 : ℝ) ^ q)) +
        t * ((2 : ℝ) ^ (q + 1) * Real.log ((2 : ℝ) ^ (q + 1))) =
        ((n : ℝ) * ((q : ℝ) + 2) - (2 : ℝ) ^ (q + 1)) * Real.log 2 := by
      rw [hlog_q, hlog_q1]
      dsimp only [t]
      push_cast
      field_simp [ha_pos.ne']
      ring
    rw [hrhs] at hconv
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk_nat := krichevskiiBound_of_one_le (by omega : 1 ≤ n)
    have hle_cast : 2 ^ (Nat.log 2 n + 1) ≤ n * (Nat.log 2 n + 2) :=
      two_pow_succ_log_le_mul (by omega)
    have hk_real : (krichevskiiBound n : ℝ) = (n : ℝ) * ((q : ℝ) + 2) - (2 : ℝ) ^ (q + 1) := by
      rw [hk_nat, Nat.cast_sub hle_cast]
      push_cast
      rfl
    rw [hk_real, Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
    exact hconv

/-- **Exact discrete Kraft minimization lemma**: for every `n : ℕ` and every integer-length vector
`d : Fin n → ℕ` satisfying Kraft's inequality `∑ i, (2 : ℝ) ^ (-(d i : ℤ)) ≤ 1`,
`krichevskiiBound n ≤ ∑ i, d i`. -/
private theorem sum_ge_krichevskiiBound_of_kraft_le_one {n : ℕ} (d : Fin n → ℕ)
    (hkraft : ∑ i : Fin n, (2 : ℝ) ^ (-(d i : ℤ)) ≤ 1) :
    krichevskiiBound n ≤ ∑ i : Fin n, d i := by
  rcases lt_or_ge n 2 with hn1 | hn2
  · interval_cases n <;> simp [krichevskiiBound_zero, krichevskiiBound_one]
  · set q := Nat.log 2 n
    have hpt (x : ℕ) :
        ((q : ℝ) + 2 - (x : ℝ)) ≤ (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (-(x : ℤ)) := by
      rcases le_or_gt x (q + 1) with hx | hx
      · have hdiff : (q + 1 - x) + 1 ≤ 2 ^ (q + 1 - x) := by
          have := Nat.lt_two_pow_self (n := q + 1 - x)
          omega
        have hcast : ((q : ℝ) + 2 - (x : ℝ)) ≤ (2 : ℝ) ^ (q + 1 - x) := by
          have hsub : ((q + 1 - x : ℕ) : ℝ) = (q : ℝ) + 1 - (x : ℝ) := by
            rw [Nat.cast_sub hx]
            push_cast
            rfl
          have h' : ((q + 1 - x : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (q + 1 - x) := by
            exact_mod_cast hdiff
          linarith
        have hpow_eq : (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (-(x : ℤ)) = (2 : ℝ) ^ (q + 1 - x) := by
          rw [← Real.rpow_natCast (2 : ℝ) (q + 1), ← Real.rpow_intCast (2 : ℝ) (-(x : ℤ)),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) (q + 1 - x)]
          congr 1
          rw [Nat.cast_sub hx]
          push_cast
          ring
        rw [hpow_eq]
        exact hcast
      · have hneg : (q : ℝ) + 2 - (x : ℝ) ≤ 0 := by cast_linarith
        exact hneg.trans (by positivity)
    have hsum :
        ∑ i : Fin n, ((q : ℝ) + 2 - (d i : ℝ)) ≤
          (2 : ℝ) ^ (q + 1) * ∑ i : Fin n, (2 : ℝ) ^ (-(d i : ℤ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hpt (d i)
    have hsum_lhs :
        ∑ i : Fin n, ((q : ℝ) + 2 - (d i : ℝ)) =
          (n : ℝ) * ((q : ℝ) + 2) - (∑ i : Fin n, d i : ℕ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sum]
    have hbound : (n : ℝ) * ((q : ℝ) + 2) - (∑ i : Fin n, d i : ℕ) ≤ (2 : ℝ) ^ (q + 1) := by
      calc (n : ℝ) * ((q : ℝ) + 2) - (∑ i : Fin n, d i : ℕ)
          = ∑ i : Fin n, ((q : ℝ) + 2 - (d i : ℝ)) := hsum_lhs.symm
        _ ≤ (2 : ℝ) ^ (q + 1) * ∑ i : Fin n, (2 : ℝ) ^ (-(d i : ℤ)) := hsum
        _ ≤ (2 : ℝ) ^ (q + 1) * 1 := mul_le_mul_of_nonneg_left hkraft (by positivity)
        _ = (2 : ℝ) ^ (q + 1) := mul_one _
    have hk_eq : krichevskiiBound n + 2 ^ (q + 1) = n * (q + 2) := by
      rw [krichevskiiBound_of_one_le (by omega : 1 ≤ n)]
      exact Nat.sub_add_cancel (two_pow_succ_log_le_mul (by omega))
    have hreal : (krichevskiiBound n : ℝ) ≤ (∑ i : Fin n, d i : ℕ) := by cast_linarith
    exact_mod_cast hreal

/-! ### Part 2: Graph-edge monotone functions and Hansel bipartite-covering bounds -/

/-- The monotone graph-edge Boolean function on `n` vertices: true on `x : BitString n` iff
some edge `(u, v)` of `H` has both endpoints set to `true`. -/
@[expose]
def graphEdgeFn {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : BooleanFunction n :=
  fun x => decide (∃ u v, H.Adj u v ∧ x u = true ∧ x v = true)

/-- `graphEdgeFn H x = true` iff some edge `{u, v}` of `H` satisfies `x u = true` and
`x v = true`. -/
theorem graphEdgeFn_eq_true_iff {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x : BitString n) :
    graphEdgeFn H x = true ↔ ∃ u v, H.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphEdgeFn]

/-- `graphEdgeFn H` is a monotone Boolean function for every simple graph `H`. -/
theorem monotone_graphEdgeFn {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    Monotone (graphEdgeFn H) := by
  intro x y hxy
  rw [Bool.le_iff_imp, graphEdgeFn_eq_true_iff, graphEdgeFn_eq_true_iff]
  rintro ⟨u, v, huv, hxu, hxv⟩
  exact ⟨u, v, huv, Bool.eq_true_of_true_le (hxu ▸ hxy u),
    Bool.eq_true_of_true_le (hxv ▸ hxy v)⟩

/-- `graphEdgeFn ⊤` coincides with `threshold n 2` on `BitString n`. -/
private theorem graphEdgeFn_top_eq_threshold_two (n : ℕ) :
    graphEdgeFn (⊤ : SimpleGraph (Fin n)) = threshold n 2 := by
  funext x
  rw [Bool.eq_iff_iff, graphEdgeFn_eq_true_iff, threshold_eq_true_iff]
  simp only [SimpleGraph.top_adj, BitString.weight]
  constructor
  · rintro ⟨u, v, huv, hxu, hxv⟩
    exact Finset.one_lt_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩,
      v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, huv⟩
  · intro hcard
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

/-! ### Constant elimination and the 4-case leaf-accounting invariant -/

private theorem gate_and_eq {n : ℕ} (args : Fin (signature.Arity Op.and) → Formula signature n) :
    Formula.gate Op.and args = and (args 0) (args 1) :=
  congrArg (Formula.gate _) (funext fun j => by fin_cases j <;> rfl)

private theorem gate_or_eq {n : ℕ} (args : Fin (signature.Arity Op.or) → Formula signature n) :
    Formula.gate Op.or args = or (args 0) (args 1) :=
  congrArg (Formula.gate _) (funext fun j => by fin_cases j <;> rfl)

private theorem gate_const_eq {n : ℕ} (b : Bool)
    (args : Fin (signature.Arity (Op.const b)) → Formula signature n) :
    Formula.gate (Op.const b) args = const b :=
  congrArg (Formula.gate _) (funext fun j => j.elim0)

/-- Predicate asserting that a monotone formula contains no Boolean constant gates. -/
private def IsConstFree {n : ℕ} : Formula signature n → Prop
  | .input _ => True
  | .gate op args => match op with
    | .const _ => False
    | .and => IsConstFree (args 0) ∧ IsConstFree (args 1)
    | .or => IsConstFree (args 0) ∧ IsConstFree (args 1)

private def constVal? {n : ℕ} : Formula signature n → Option Bool
  | .gate op _ => match op with
    | .const b => some b
    | _ => none
  | _ => none

private theorem eq_const_of_constVal? {n : ℕ} {F : Formula signature n} {b : Bool}
    (h : constVal? F = some b) : F = const b := by
  cases F with
  | input _ => simp [constVal?] at h
  | gate op args =>
    cases op with
    | const c =>
      have hc : c = b := by simpa [constVal?] using h
      subst hc
      exact gate_const_eq c args
    | and => simp [constVal?] at h
    | or => simp [constVal?] at h

/-- Constant-propagating binary gate (`isAnd = true` for `and`, `false` for `or`). -/
private def mkBinConstFree {n : ℕ} (isAnd : Bool) (F G : Formula signature n) :
    Formula signature n :=
  let absorb := !isAnd
  match constVal? F, constVal? G with
  | some b, _ => if b = absorb then const absorb else G
  | none, some b => if b = absorb then const absorb else F
  | none, none => if isAnd then and F G else or F G

/-- Bottom-up elimination of constant gates from a monotone formula. -/
private def elimConst {n : ℕ} : Formula signature n → Formula signature n
  | .input i => .input i
  | .gate op args => match op with
    | .const b => const b
    | .and => mkBinConstFree true (elimConst (args 0)) (elimConst (args 1))
    | .or => mkBinConstFree false (elimConst (args 0)) (elimConst (args 1))

private theorem constVal?_const {n : ℕ} (b : Bool) :
    constVal? (const b : Formula signature n) = some b := rfl

private theorem isConstFree_of_constVal?_eq_none {n : ℕ} {F : Formula signature n}
    (h : (∃ b, F = const b) ∨ IsConstFree F) (hnone : constVal? F = none) : IsConstFree F := by
  rcases h with ⟨b, rfl⟩ | hcf
  · simp [constVal?_const] at hnone
  · exact hcf

private theorem mkBinConstFree_spec {n : ℕ} (isAnd : Bool) {L R : Formula signature n}
    (hL : (∃ b, L = const b) ∨ IsConstFree L)
    (hR : (∃ b, R = const b) ∨ IsConstFree R) :
    ((∃ b, mkBinConstFree isAnd L R = const b) ∨ IsConstFree (mkBinConstFree isAnd L R)) ∧
      (∀ x, (mkBinConstFree isAnd L R).eval interpretation x =
        if isAnd then L.eval interpretation x && R.eval interpretation x
        else L.eval interpretation x || R.eval interpretation x) ∧
      (mkBinConstFree isAnd L R).leafSize ≤ L.leafSize + R.leafSize := by
  have hcz (b : Bool) : (const b : Formula signature n).leafSize = 0 := rfl
  have hce (b : Bool) (x) : (const b : Formula signature n).eval interpretation x = b := rfl
  cases hcL : constVal? L with
  | some bL =>
    rw [eq_const_of_constVal? hcL]
    cases isAnd <;> cases bL
    · refine ⟨by simpa [mkBinConstFree, constVal?_const] using hR,
        fun _ => by simp [mkBinConstFree, constVal?_const, hce],
        by simp [mkBinConstFree, constVal?_const, hcz]⟩
    · simp [mkBinConstFree, constVal?_const, hce, hcz]
    · simp [mkBinConstFree, constVal?_const, hce, hcz]
    · refine ⟨by simpa [mkBinConstFree, constVal?_const] using hR,
        fun _ => by simp [mkBinConstFree, constVal?_const, hce],
        by simp [mkBinConstFree, constVal?_const, hcz]⟩
  | none =>
    cases hcR : constVal? R with
    | some bR =>
      rw [eq_const_of_constVal? hcR]
      cases isAnd <;> cases bR
      · refine ⟨by simpa [mkBinConstFree, hcL, constVal?_const] using hL,
          fun _ => by simp [mkBinConstFree, hcL, constVal?_const, hce],
          by simp [mkBinConstFree, hcL, constVal?_const, hcz]⟩
      · simp [mkBinConstFree, hcL, constVal?_const, hce, hcz]
      · simp [mkBinConstFree, hcL, constVal?_const, hce, hcz]
      · refine ⟨by simpa [mkBinConstFree, hcL, constVal?_const] using hL,
          fun _ => by simp [mkBinConstFree, hcL, constVal?_const, hce],
          by simp [mkBinConstFree, hcL, constVal?_const, hcz]⟩
    | none =>
      have hLcf := isConstFree_of_constVal?_eq_none hL hcL
      have hRcf := isConstFree_of_constVal?_eq_none hR hcR
      cases isAnd
      · have hm : mkBinConstFree false L R = or L R := by simp [mkBinConstFree, hcL, hcR]
        rw [hm]
        exact ⟨Or.inr ⟨hLcf, hRcf⟩, fun _ => rfl,
          (Fin.sum_univ_two _ : (or L R).leafSize = L.leafSize + R.leafSize).le⟩
      · have hm : mkBinConstFree true L R = and L R := by simp [mkBinConstFree, hcL, hcR]
        rw [hm]
        exact ⟨Or.inr ⟨hLcf, hRcf⟩, fun _ => rfl,
          (Fin.sum_univ_two _ : (and L R).leafSize = L.leafSize + R.leafSize).le⟩

private theorem elimConst_bin_spec {n : ℕ} (isAnd : Bool) {F₀ F₁ : Formula signature n}
    (ih₀ : ((∃ b, elimConst F₀ = const b) ∨ IsConstFree (elimConst F₀)) ∧
      (∀ x, (elimConst F₀).eval interpretation x = F₀.eval interpretation x) ∧
      (elimConst F₀).leafSize ≤ F₀.leafSize)
    (ih₁ : ((∃ b, elimConst F₁ = const b) ∨ IsConstFree (elimConst F₁)) ∧
      (∀ x, (elimConst F₁).eval interpretation x = F₁.eval interpretation x) ∧
      (elimConst F₁).leafSize ≤ F₁.leafSize) :
    ((∃ b, mkBinConstFree isAnd (elimConst F₀) (elimConst F₁) = const b) ∨
      IsConstFree (mkBinConstFree isAnd (elimConst F₀) (elimConst F₁))) ∧
      (∀ x, (mkBinConstFree isAnd (elimConst F₀) (elimConst F₁)).eval interpretation x =
        if isAnd then F₀.eval interpretation x && F₁.eval interpretation x
        else F₀.eval interpretation x || F₁.eval interpretation x) ∧
      (mkBinConstFree isAnd (elimConst F₀) (elimConst F₁)).leafSize ≤
        F₀.leafSize + F₁.leafSize := by
  obtain ⟨hc, he, hs⟩ := mkBinConstFree_spec isAnd ih₀.1 ih₁.1
  exact ⟨hc, fun x => by rw [he x, ih₀.2.1 x, ih₁.2.1 x],
    hs.trans (Nat.add_le_add ih₀.2.2 ih₁.2.2)⟩

private theorem elimConst_spec {n : ℕ} (F : Formula signature n) :
    ((∃ b, elimConst F = const b) ∨ IsConstFree (elimConst F)) ∧
      (∀ x, (elimConst F).eval interpretation x = F.eval interpretation x) ∧
      (elimConst F).leafSize ≤ F.leafSize := by
  induction F with
  | input i => exact ⟨Or.inr trivial, fun _ => rfl, le_rfl⟩
  | gate op args ih =>
    cases op with
    | const b => exact ⟨Or.inl ⟨b, rfl⟩, fun _ => by simp [elimConst, const], le_rfl⟩
    | and =>
      obtain ⟨hc, he, hs⟩ := elimConst_bin_spec true (ih 0) (ih 1)
      exact ⟨hc, fun x => by simpa [elimConst, Formula.eval, interpretation] using he x,
        hs.trans_eq (by simp [Formula.leafSize, Fin.sum_univ_two])⟩
    | or =>
      obtain ⟨hc, he, hs⟩ := elimConst_bin_spec false (ih 0) (ih 1)
      exact ⟨hc, fun x => by simpa [elimConst, Formula.eval, interpretation] using he x,
        hs.trans_eq (by simp [Formula.leafSize, Fin.sum_univ_two])⟩

/-- Singleton unit vector `e_i` on `Fin n`. -/
private def singleBit {n : ℕ} (i : Fin n) : BitString n :=
  fun j => decide (i = j)

/-- Collect `(X_g, Y_g)` bipartitions across all `AND` gates of a monotone formula. -/
private def andBipartitions {n : ℕ} : Formula signature n → List (Finset (Fin n) × Finset (Fin n))
  | .input _ => []
  | .gate op args => match op with
    | .const _ => []
    | .or => andBipartitions (args 0) ++ andBipartitions (args 1)
    | .and =>
        let L := args 0
        let R := args 1
        let X := Finset.univ.filter fun i =>
          L.eval interpretation (singleBit i) = true ∧ R.eval interpretation (singleBit i) = false
        let Y := Finset.univ.filter fun i =>
          R.eval interpretation (singleBit i) = true ∧ L.eval interpretation (singleBit i) = false
        (X, Y) :: (andBipartitions L ++ andBipartitions R)

private theorem andBipartitions_disjoint {n : ℕ} (G : Formula signature n) :
    ∀ p ∈ andBipartitions G, Disjoint p.1 p.2 := by
  induction G with
  | input _ => simp [andBipartitions]
  | gate op args ih =>
    cases op with
    | const _ => simp [andBipartitions]
    | or =>
      intro p hp
      simp only [andBipartitions, List.mem_append] at hp
      rcases hp with h | h
      · exact ih 0 p h
      · exact ih 1 p h
    | and =>
      intro p hp
      simp only [andBipartitions, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h | h
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact Bool.noConfusion (hi1.2.symm.trans hi2.1)
      · exact ih 0 p h
      · exact ih 1 p h

/-- Number of bipartitions in `bips` containing vertex `i`. -/
private def bipDeg {n : ℕ} (i : Fin n) : List (Finset (Fin n) × Finset (Fin n)) → ℕ
  | [] => 0
  | p :: ps => (if i ∈ p.1 ∨ i ∈ p.2 then 1 else 0) + bipDeg i ps

private theorem bipDeg_append {n : ℕ} (i : Fin n)
    (l₁ l₂ : List (Finset (Fin n) × Finset (Fin n))) :
    bipDeg i (l₁ ++ l₂) = bipDeg i l₁ + bipDeg i l₂ := by
  induction l₁ with
  | nil => simp [bipDeg]
  | cons p ps ih => simp [bipDeg, ih, Nat.add_assoc]

private theorem bipDeg_eq_card_fin {n : ℕ} (i : Fin n)
    (bips : List (Finset (Fin n) × Finset (Fin n))) :
    bipDeg i bips = #{j : Fin bips.length | i ∈ bips[j].1 ∨ i ∈ bips[j].2} := by
  induction bips with
  | nil => simp [bipDeg]
  | cons p ps ih =>
    simp only [bipDeg, ih, Finset.card_filter, Fin.sum_univ_succ, List.length_cons]
    rfl

/-- **4-case leaf-accounting invariant**: for every constant-free monotone formula `G` and every
coordinate `i : Fin n`, `bipDeg i (andBipartitions G) + 1_{G(e_i)} ≤ G.leafSizeIn {i}`. -/
private theorem bipDeg_add_ind_le_leafSizeIn {n : ℕ} {G : Formula signature n}
    (hG : IsConstFree G) (i : Fin n) :
    bipDeg i (andBipartitions G) + (if G.eval interpretation (singleBit i) then 1 else 0) ≤
      G.leafSizeIn {i} := by
  induction G with
  | input j =>
    rw [Formula.leafSizeIn_input, Formula.eval_input]
    simp only [andBipartitions, bipDeg, singleBit, Finset.mem_singleton]
    by_cases hij : j = i
    · subst hij
      simp
    · have hij' : i ≠ j := fun h => hij h.symm
      simp [hij, hij']
  | gate op args ih =>
    cases op with
    | const _ => exact hG.elim
    | or =>
      rw [Formula.leafSizeIn_gate, Fin.sum_univ_two, gate_or_eq, eval_or]
      refine Nat.le_trans ?_ (Nat.add_le_add (ih 0 hG.1) (ih 1 hG.2))
      simp only [andBipartitions, bipDeg_append, Matrix.cons_val_zero, Matrix.cons_val_one, or]
      have hbool : ∀ a b : Bool,
          (if a || b then (1 : ℕ) else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
        decide
      have hb := hbool ((args 0).eval interpretation (singleBit i))
        ((args 1).eval interpretation (singleBit i))
      omega
    | and =>
      have h0 := ih 0 hG.1
      have h1 := ih 1 hG.2
      rw [Formula.leafSizeIn_gate, Fin.sum_univ_two, gate_and_eq, eval_and]
      cases hL : (args 0).eval interpretation (singleBit i) <;>
        cases hR : (args 1).eval interpretation (singleBit i) <;>
        simp [andBipartitions, bipDeg, bipDeg_append, Matrix.cons_val_zero,
          Matrix.cons_val_one, and, hL, hR] at h0 h1 ⊢ <;>
        omega

/-- Edge separation: if `G` is constant-free, `G(e_u) = G(e_v) = false`, and `G(e_u ∨ e_v) = true`,
then some `AND`-gate bipartition separates `u` and `v`. -/
private theorem exists_bipartition_separates_of_constFree {n : ℕ} {G : Formula signature n}
    (hG : IsConstFree G) {u v : Fin n}
    (hu : G.eval interpretation (singleBit u) = false)
    (hv : G.eval interpretation (singleBit v) = false)
    (huv : G.eval interpretation (fun k => singleBit u k || singleBit v k) = true) :
    ∃ p ∈ andBipartitions G, (u ∈ p.1 ∧ v ∈ p.2) ∨ (v ∈ p.1 ∧ u ∈ p.2) := by
  induction G with
  | input j =>
    simp only [Formula.eval_input, Bool.or_eq_true] at hu hv huv
    rcases huv with h | h <;> simp_all
  | gate op args ih =>
    cases op with
    | const _ => exact hG.elim
    | or =>
      have h0le : (args 0).eval interpretation (singleBit u) = false ∧
          (args 0).eval interpretation (singleBit v) = false := by
        simp only [Formula.eval_gate, interpretation_or, Bool.or_eq_false_iff] at hu hv
        exact ⟨hu.1, hv.1⟩
      have h1le : (args 1).eval interpretation (singleBit u) = false ∧
          (args 1).eval interpretation (singleBit v) = false := by
        simp only [Formula.eval_gate, interpretation_or, Bool.or_eq_false_iff] at hu hv
        exact ⟨hu.2, hv.2⟩
      simp only [Formula.eval_gate, interpretation_or, Bool.or_eq_true] at huv
      simp only [andBipartitions, List.mem_append]
      rcases huv with h0 | h1
      · obtain ⟨p, hp, hsep⟩ := ih 0 hG.1 h0le.1 h0le.2 h0
        exact ⟨p, Or.inl hp, hsep⟩
      · obtain ⟨p, hp, hsep⟩ := ih 1 hG.2 h1le.1 h1le.2 h1
        exact ⟨p, Or.inr hp, hsep⟩
    | and =>
      simp only [Formula.eval_gate, interpretation_and, Bool.and_eq_true] at huv
      simp only [Formula.eval_gate, interpretation_and, Bool.and_eq_false_iff] at hu hv
      simp only [andBipartitions, List.mem_cons, List.mem_append]
      by_cases h0 : (args 0).eval interpretation (singleBit u) = false ∧
          (args 0).eval interpretation (singleBit v) = false
      · exact (ih 0 hG.1 h0.1 h0.2 huv.1).elim fun p hp =>
          ⟨p, Or.inr (Or.inl hp.1), hp.2⟩
      · by_cases h1 : (args 1).eval interpretation (singleBit u) = false ∧
            (args 1).eval interpretation (singleBit v) = false
        · obtain ⟨p, hp, hsep⟩ := ih 1 hG.2 h1.1 h1.2 huv.2
          exact ⟨p, Or.inr (Or.inr hp), hsep⟩
        · refine ⟨_, Or.inl rfl, ?_⟩
          cases hlu : (args 0).eval interpretation (singleBit u) <;>
            cases hru : (args 1).eval interpretation (singleBit u) <;>
            cases hlv : (args 0).eval interpretation (singleBit v) <;>
            cases hrv : (args 1).eval interpretation (singleBit v) <;>
            simp [hlu, hru, hlv, hrv] at hu hv h0 h1 ⊢

/-- **Unified `α`-independent Hansel Kraft inequality**: if a family `bips` of disjoint vertex
bipartitions separates every edge of `H : SimpleGraph (Fin n)` and every independent set of `H`
has size at most `α`, then `∑ i, (2 : ℝ) ^ (-(bipDeg i bips : ℤ)) ≤ α`. -/
private theorem sum_two_pow_neg_bipDeg_le_of_indep {n α : ℕ} (H : SimpleGraph (Fin n))
    (hα : ∀ S : Finset (Fin n), H.IsIndepSet (S : Set (Fin n)) → S.card ≤ α)
    (bips : List (Finset (Fin n) × Finset (Fin n)))
    (hdisj : ∀ p ∈ bips, Disjoint p.1 p.2)
    (hcov : ∀ u v : Fin n, H.Adj u v →
      ∃ p ∈ bips, (u ∈ p.1 ∧ v ∈ p.2) ∨ (v ∈ p.1 ∧ u ∈ p.2)) :
    ∑ i : Fin n, (2 : ℝ) ^ (-(bipDeg i bips : ℤ)) ≤ (α : ℝ) := by
  classical
  let r := bips.length
  let B (j : Fin r) : Finset (Fin n) × Finset (Fin n) := bips[j]
  let S (ε : Fin r → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i => ∀ j : Fin r, if ε j then i ∉ (B j).2 else i ∉ (B j).1
  have hS_indep (ε : Fin r → Bool) : H.IsIndepSet (S ε : Set (Fin n)) := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    obtain ⟨p, hp, hsep⟩ := hcov u v hadj
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hu_j := hu.2 ⟨j, hj⟩
    have hv_j := hv.2 ⟨j, hj⟩
    cases hε : ε ⟨j, hj⟩ <;> simp only [hε, ↓reduceIte, Bool.false_eq_true] at hu_j hv_j <;>
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hu_j h1
    · exact hv_j h1
    · exact hv_j h2
    · exact hu_j h2
  have hsum_eps : ∑ ε : Fin r → Bool, (S ε).card ≤ 2 ^ r * α :=
    (Finset.sum_le_sum fun ε _ => hα (S ε) (hS_indep ε)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul])
  let allowed (i : Fin n) (j : Fin r) : Finset Bool :=
    Finset.univ.filter fun b : Bool => if b then i ∉ (B j).2 else i ∉ (B j).1
  have hcard_allowed (i : Fin n) (j : Fin r) :
      (allowed i j).card = if i ∈ (B j).1 ∨ i ∈ (B j).2 then 1 else 2 := by
    by_cases h1 : i ∈ (B j).1 <;> by_cases h2 : i ∈ (B j).2
    · exact absurd h2 (Finset.disjoint_left.mp (hdisj _ (List.getElem_mem _)) h1)
    · have ha : allowed i j = {true} := by
        ext b
        cases b <;> simp [allowed, h1, h2]
      simp [ha, h1, h2]
    · have ha : allowed i j = {false} := by
        ext b
        cases b <;> simp [allowed, h1, h2]
      simp [ha, h1, h2]
    · have ha : allowed i j = Finset.univ := by
        ext b
        cases b <;> simp [allowed, h1, h2]
      simp [ha, h1, h2]
  have hpi_card (i : Fin n) :
      (Finset.univ.filter fun ε : Fin r → Bool =>
        ∀ j : Fin r, if ε j then i ∉ (B j).2 else i ∉ (B j).1).card =
        2 ^ (r - bipDeg i bips) := by
    let A : Finset (Fin r) := Finset.univ.filter fun j : Fin r => i ∈ (B j).1 ∨ i ∈ (B j).2
    have hfilt : (Finset.univ.filter fun ε : Fin r → Bool =>
        ∀ j : Fin r, if ε j then i ∉ (B j).2 else i ∉ (B j).1) = Fintype.piFinset (allowed i) := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    have hcompl : (Finset.univ.filter fun x : Fin r => x ∉ A) = Aᶜ := by
      ext x
      simp
    rw [hfilt, Fintype.card_piFinset,
      Finset.prod_congr (g := fun j => if j ∈ A then 1 else 2) rfl (fun j _ => by
        rw [hcard_allowed i j]
        simp [A]),
      Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      hcompl, Finset.card_compl, Fintype.card_fin, bipDeg_eq_card_fin i bips]
  have hnat : ∑ i : Fin n, 2 ^ (r - bipDeg i bips) ≤ 2 ^ r * α := by
    refine le_trans (le_of_eq ?_) hsum_eps
    simp_rw [← hpi_card, S, Finset.card_filter]
    exact Finset.sum_comm
  have hdeg_le (i : Fin n) : bipDeg i bips ≤ r :=
    (bipDeg_eq_card_fin i bips).symm ▸ (Finset.card_filter_le _ _).trans_eq (by simp [r])
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hterm (i : Fin n) :
      (2 : ℝ) ^ (-(bipDeg i bips : ℤ)) = ((2 ^ (r - bipDeg i bips) : ℕ) : ℝ) / (2 : ℝ) ^ r := by
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff hpow2_pos.ne',
      ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ) r,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ)]
    congr 1
    push_cast
    rw [Nat.cast_sub (hdeg_le i)]
    ring
  calc ∑ i : Fin n, (2 : ℝ) ^ (-(bipDeg i bips : ℤ))
      = ((∑ i : Fin n, 2 ^ (r - bipDeg i bips) : ℕ) : ℝ) / (2 : ℝ) ^ r := by
        rw [Nat.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ ≤ ((2 ^ r * α : ℕ) : ℝ) / (2 : ℝ) ^ r := by gcongr
    _ = (α : ℝ) := by push_cast; field_simp [hpow2_pos.ne']

private theorem graphEdgeFn_singleBit_false {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (u : Fin n) : graphEdgeFn H (singleBit u) = false := by
  rw [← Bool.not_eq_true, graphEdgeFn_eq_true_iff]
  rintro ⟨a, b, hab, ha, hb⟩
  simp only [singleBit, decide_eq_true_eq] at ha hb
  exact H.ne_of_adj hab (ha.symm.trans hb)

private theorem graphEdgeFn_pair_true {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {u v : Fin n} (huv : H.Adj u v) :
    graphEdgeFn H (fun k => singleBit u k || singleBit v k) = true := by
  rw [graphEdgeFn_eq_true_iff]
  exact ⟨u, v, huv, by simp [singleBit], by simp [singleBit]⟩

private theorem sum_two_pow_neg_leafSizeIn_le {n α : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hα : ∀ S : Finset (Fin n), H.IsIndepSet (S : Set (Fin n)) → S.card ≤ α)
    {G : Formula signature n} (hGc : IsConstFree G)
    (hG : G.Computes interpretation (graphEdgeFn H)) :
    ∑ i : Fin n, (2 : ℝ) ^ (-(G.leafSizeIn {i} : ℤ)) ≤ (α : ℝ) := by
  have hcov : ∀ u v : Fin n, H.Adj u v →
      ∃ p ∈ andBipartitions G, (u ∈ p.1 ∧ v ∈ p.2) ∨ (v ∈ p.1 ∧ u ∈ p.2) := by
    intro u v huv
    refine exists_bipartition_separates_of_constFree hGc ?_ ?_ ?_
    · rw [hG]; exact graphEdgeFn_singleBit_false H u
    · rw [hG]; exact graphEdgeFn_singleBit_false H v
    · rw [hG]; exact graphEdgeFn_pair_true H huv
  have hkraft := sum_two_pow_neg_bipDeg_le_of_indep H hα (andBipartitions G)
    (andBipartitions_disjoint G) hcov
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hkraft
  have hdeg := bipDeg_add_ind_le_leafSizeIn hGc i
  have hle : bipDeg i (andBipartitions G) ≤ G.leafSizeIn {i} :=
    Nat.le_trans (Nat.le_add_right _ _) hdeg
  have hle_z : (bipDeg i (andBipartitions G) : ℤ) ≤ (G.leafSizeIn {i} : ℤ) :=
    Int.ofNat_le.mpr hle
  rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_intCast (2 : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Int.neg_le_neg hle_z)

/-- **General graph-edge monotone formula lower bound**: for any `n : ℕ`, any simple graph
`H : SimpleGraph (Fin n)`, and any bound `α` on the independence number of `H`
(`∀ S : Finset (Fin n), H.IsIndepSet (S : Set (Fin n)) → S.card ≤ α`), every monotone formula
`F : Formula Monotone.signature n` computing `graphEdgeFn H` satisfies
`(n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ)) ≤ (F.leafSize : ℝ)`. -/
theorem leafSize_ge_of_graphEdgeFn {n α : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hα : ∀ S : Finset (Fin n), H.IsIndepSet (S : Set (Fin n)) → S.card ≤ α)
    {F : Formula signature n} (hF : F.Computes interpretation (graphEdgeFn H)) :
    (n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ)) ≤ (F.leafSize : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hα_pos : 1 ≤ α := by
      have hind : H.IsIndepSet (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      have hc := hα {⟨0, hn⟩} hind
      simpa using hc
    by_cases hedge : ∃ u v, H.Adj u v
    · obtain ⟨u, v, huv⟩ := hedge
      let G := elimConst F
      obtain ⟨hGc_or, hGeval, hGleaf⟩ := elimConst_spec F
      have hGcomp : G.Computes interpretation (graphEdgeFn H) := fun x =>
        (hGeval x).trans (hF x)
      have hGc : IsConstFree G := by
        rcases hGc_or with ⟨b, hb⟩ | hcf
        · exfalso
          have hfalse : G.eval interpretation (singleBit u) = false := by
            rw [hGcomp]; exact graphEdgeFn_singleBit_false H u
          have htrue : G.eval interpretation (fun k => singleBit u k || singleBit v k) = true := by
            rw [hGcomp]; exact graphEdgeFn_pair_true H huv
          dsimp only [G] at hfalse htrue
          rw [hb, eval_const] at hfalse htrue
          exact Bool.noConfusion (hfalse.symm.trans htrue)
        · exact hcf
      have hkraft := sum_two_pow_neg_leafSizeIn_le H hα hGc hGcomp
      have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hα_real : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
      have hjensen_pt (i : Fin n) :
          -(G.leafSizeIn {i} : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (α : ℝ)) ≤
            (2 : ℝ) ^ (-(G.leafSizeIn {i} : ℤ)) * ((n : ℝ) / (α : ℝ)) - 1 := by
        have hpos : 0 < (2 : ℝ) ^ (-(G.leafSizeIn {i} : ℤ)) * ((n : ℝ) / (α : ℝ)) := by
          positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_mul (by positivity) (div_ne_zero hn_real.ne' hα_real.ne'),
          Real.log_zpow] at hlog
        push_cast at hlog
        exact hlog
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hjensen_pt i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
      have hkraft_mul :
          (∑ i : Fin n, (2 : ℝ) ^ (-(G.leafSizeIn {i} : ℤ))) * ((n : ℝ) / (α : ℝ)) - (n : ℝ) ≤
            (α : ℝ) * ((n : ℝ) / (α : ℝ)) - (n : ℝ) := by
        gcongr
      have hzero : (α : ℝ) * ((n : ℝ) / (α : ℝ)) - (n : ℝ) = 0 := by
        field_simp [hα_real.ne']
        ring
      have hsum_neg :
          ∑ i : Fin n, -(G.leafSizeIn {i} : ℝ) = -(G.leafSize : ℝ) := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, G.sum_leafSizeIn_singleton, G.leafSizeIn_univ]
      rw [hsum_neg] at hsum
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hG_real : (n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ)) ≤ (G.leafSize : ℝ) := by
        rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
        linarith [hsum.trans hkraft_mul, hzero]
      exact hG_real.trans (by exact_mod_cast hGleaf)
    · push Not at hedge
      have hind : H.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
        intro u _ v _ _
        exact hedge u v
      have hn_le_α : n ≤ α := by simpa using hα Finset.univ hind
      have hα_real : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
      have hdiv_le : (n : ℝ) / (α : ℝ) ≤ 1 := by
        rw [div_le_one hα_real]
        exact_mod_cast hn_le_α
      have hlog_le : Real.logb 2 ((n : ℝ) / (α : ℝ)) ≤ 0 := by
        have hdiv_pos : 0 < (n : ℝ) / (α : ℝ) := by positivity
        exact Real.logb_nonpos one_lt_two hdiv_pos.le hdiv_le
      have hmul_le : (n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlog_le
      exact hmul_le.trans (Nat.cast_nonneg F.leafSize)

/-- Corollary of `leafSize_ge_of_graphEdgeFn` for extended-valued `Monotone.eformulaSize`: for any
graph `H : SimpleGraph (Fin n)` with independence number at most `α`,
`(Nat.ceil ((n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ))) : ℕ∞) ≤ eformulaSize (graphEdgeFn H)`. -/
theorem eformulaSize_ge_of_graphEdgeFn {n α : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hα : ∀ S : Finset (Fin n), H.IsIndepSet (S : Set (Fin n)) → S.card ≤ α) :
    (Nat.ceil ((n : ℝ) * Real.logb 2 ((n : ℝ) / (α : ℝ))) : ℕ∞) ≤
      eformulaSize (graphEdgeFn H) :=
  le_eformulaSize_iff.2 fun _ hF => by
    exact_mod_cast Nat.ceil_le.2 (leafSize_ge_of_graphEdgeFn H hα hF)

private theorem elimConst_threshold_two_spec {n : ℕ} (hn : 2 ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (threshold n 2)) :
    IsConstFree (elimConst F) ∧
      (elimConst F).Computes interpretation (graphEdgeFn (⊤ : SimpleGraph (Fin n))) ∧
      (elimConst F).leafSize ≤ F.leafSize := by
  let G := elimConst F
  obtain ⟨hGc_or, hGeval, hGleaf⟩ := elimConst_spec F
  have hF_top : F.Computes interpretation (graphEdgeFn (⊤ : SimpleGraph (Fin n))) := by
    rwa [graphEdgeFn_top_eq_threshold_two]
  have hGcomp : G.Computes interpretation (graphEdgeFn (⊤ : SimpleGraph (Fin n))) := fun x =>
    (hGeval x).trans (hF_top x)
  have hGc : IsConstFree G := by
    rcases hGc_or with ⟨b, hb⟩ | hcf
    · exfalso
      have hfalse : G.eval interpretation (singleBit ⟨0, by omega⟩) = false := by
        rw [hGcomp]; exact graphEdgeFn_singleBit_false ⊤ ⟨0, by omega⟩
      have htrue : G.eval interpretation
          (fun k => singleBit ⟨0, by omega⟩ k || singleBit ⟨1, by omega⟩ k) = true := by
        rw [hGcomp]
        exact graphEdgeFn_pair_true (⊤ : SimpleGraph (Fin n)) (by simp [Fin.ext_iff])
      dsimp only [G] at hfalse htrue
      rw [hb, eval_const] at hfalse htrue
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    · exact hcf
  exact ⟨hGc, hGcomp, hGleaf⟩

/-! ### Part 3: Exact `TH_2^n` monotone formula leaf size and `TH_k^n` lower bound -/

/-- Disjunction of a list of input variables (`const false` if empty). -/
@[expose]
def orChain {n : ℕ} : List (Fin n) → Formula signature n
  | [] => const false
  | [i] => .input i
  | i :: j :: rest => or (.input i) (orChain (j :: rest))

private theorem leafSize_orChain {n : ℕ} (vs : List (Fin n)) :
    (orChain vs).leafSize = vs.length := by
  induction vs with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil => rfl
    | cons j rest' =>
      simp only [orChain, or, Formula.leafSize_gate, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Formula.leafSize_input, ih, List.length_cons]
      omega

private theorem eval_orChain_eq_true_iff {n : ℕ} (vs : List (Fin n)) (x : BitString n) :
    (orChain vs).eval interpretation x = true ↔ ∃ i ∈ vs, x i = true := by
  induction vs with
  | nil => simp [orChain]
  | cons i rest ih =>
    cases rest with
    | nil => simp [orChain]
    | cons j rest' =>
      simp only [orChain, eval_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp,
        Formula.eval_input]

/-- Divide-and-conquer helper formula checking whether at least two variables in `vs` are `true`.
-/
@[expose]
def th2FormulaAux {n : ℕ} (vs : List (Fin n)) : Formula signature n :=
  if h : vs.length ≤ 1 then const false
  else
    let mid := vs.length / 2
    let L := vs.take mid
    let R := vs.drop mid
    or (and (orChain L) (orChain R)) (or (th2FormulaAux L) (th2FormulaAux R))
termination_by vs.length
decreasing_by
  · exact Nat.lt_of_le_of_lt (List.length_take_le _ _) (by omega)
  · simp only [List.length_drop]; omega

/-- Explicit divide-and-conquer monotone formula computing `Cslib.threshold n 2` with
`krichevskiiBound n` variable leaves. -/
@[expose]
def th2Formula (n : ℕ) : Formula signature n :=
  th2FormulaAux (List.finRange n)

private theorem leafSize_th2FormulaAux {n : ℕ} (vs : List (Fin n)) :
    (th2FormulaAux vs).leafSize = krichevskiiBound vs.length := by
  induction hlen : vs.length using Nat.strong_induction_on generalizing vs with
  | _ len ih =>
    rw [th2FormulaAux]
    split_ifs with h1
    · have hk0 : krichevskiiBound len = 0 := by
        rw [hlen] at h1
        interval_cases len <;> simp [krichevskiiBound]
      rw [hk0]
      rfl
    · dsimp only
      have hn2 : 2 ≤ vs.length := by omega
      let mid := vs.length / 2
      let L := vs.take mid
      let R := vs.drop mid
      have hL_len : L.length = mid := List.length_take_of_le (Nat.div_le_self _ 2)
      have hR_len : R.length = vs.length - mid := List.length_drop
      have hL_lt : L.length < len := by rw [hL_len, ← hlen]; omega
      have hR_lt : R.length < len := by rw [hR_len, ← hlen]; omega
      have hor_leaf (A B : Formula signature n) : (or A B).leafSize = A.leafSize + B.leafSize :=
        Fin.sum_univ_two _
      have hand_leaf (A B : Formula signature n) :
          (and A B).leafSize = A.leafSize + B.leafSize := Fin.sum_univ_two _
      rw [hor_leaf, hand_leaf, hor_leaf, leafSize_orChain, leafSize_orChain,
        ih L.length hL_lt L rfl, ih R.length hR_lt R rfl, hL_len, hR_len,
        show mid = vs.length / 2 from rfl, ← hlen, krichevskiiBound_recurrence hn2]
      have hadd : vs.length / 2 + (vs.length - vs.length / 2) = vs.length :=
        Nat.add_sub_of_le (Nat.div_le_self _ 2)
      omega

/-- `th2Formula n` has exactly `krichevskiiBound n` variable leaves. -/
theorem leafSize_th2Formula (n : ℕ) :
    (th2Formula n).leafSize = krichevskiiBound n := by
  simpa [th2Formula, List.length_finRange] using leafSize_th2FormulaAux (List.finRange n)

private theorem eval_th2FormulaAux_eq_true_iff {n : ℕ} (vs : List (Fin n)) (x : BitString n) :
    (th2FormulaAux vs).eval interpretation x = true ↔ 2 ≤ vs.countP (fun i => x i) := by
  induction hlen : vs.length using Nat.strong_induction_on generalizing vs with
  | _ len ih =>
    rw [th2FormulaAux]
    split_ifs with h1
    · have hc : vs.countP (fun i => x i) ≤ 1 :=
        (List.countP_le_length).trans h1
      simp only [eval_const, Bool.false_eq_true, false_iff]
      omega
    · dsimp only
      have hn2 : 2 ≤ vs.length := by omega
      have hlt : (vs.take (vs.length / 2)).length < len ∧
          (vs.drop (vs.length / 2)).length < len := by
        simp only [List.length_take, List.length_drop, ← hlen]
        omega
      have happ : vs = vs.take (vs.length / 2) ++ vs.drop (vs.length / 2) :=
        (List.take_append_drop _ vs).symm
      have hcount : vs.countP (fun i => x i) =
          (vs.take (vs.length / 2)).countP (fun i => x i) +
            (vs.drop (vs.length / 2)).countP (fun i => x i) := by
        conv_lhs => rw [happ]
        exact List.countP_append
      rw [eval_or, eval_and, eval_or, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        eval_orChain_eq_true_iff, eval_orChain_eq_true_iff,
        ih _ hlt.1 _ rfl, ih _ hlt.2 _ rfl, hcount]
      have hLpos : (∃ i ∈ vs.take (vs.length / 2), x i = true) ↔
          1 ≤ (vs.take (vs.length / 2)).countP (fun i => x i) := by
        rw [Nat.succ_le_iff, List.countP_pos_iff]
      have hRpos : (∃ i ∈ vs.drop (vs.length / 2), x i = true) ↔
          1 ≤ (vs.drop (vs.length / 2)).countP (fun i => x i) := by
        rw [Nat.succ_le_iff, List.countP_pos_iff]
      rw [hLpos, hRpos]
      omega

/-- `th2Formula n` computes `Cslib.threshold n 2` for every `n : ℕ`. -/
theorem th2Formula_computes (n : ℕ) :
    (th2Formula n).Computes interpretation (threshold n 2) := by
  intro x
  have hcnt : (List.finRange n).countP (fun i => x i) = BitString.weight x := by
    rw [List.countP_eq_length_filter, BitString.weight]
    exact ((List.nodup_finRange n).filter _).length_eq_card_of_mem_iff fun i => by simp
  rw [Bool.eq_iff_iff, th2Formula, eval_th2FormulaAux_eq_true_iff, hcnt, threshold_eq_true_iff]

/-- **Krichevskii–Hansel exact monotone formula leaf size** ([Hansel1964], [Krichevskii1964]):
for every `n : ℕ`, the minimum monotone formula leaf size `eformulaSize (threshold n 2)` equals
`krichevskiiBound n` (`0` for `n ≤ 1`, and `n * (Nat.log 2 n + 2) - 2 ^ (Nat.log 2 n + 1)` for
`2 ≤ n`). -/
theorem eformulaSize_threshold_two (n : ℕ) :
    eformulaSize (threshold n 2) = krichevskiiBound n := by
  refine le_antisymm ((eformulaSize_le (th2Formula_computes n)).trans_eq
    (by rw [leafSize_th2Formula n])) (le_eformulaSize_iff.2 fun F hF => ?_)
  rcases lt_or_ge n 2 with hn1 | hn2
  · interval_cases n <;> simp [krichevskiiBound_zero, krichevskiiBound_one]
  · let G := elimConst F
    obtain ⟨hGc, hGcomp, hGleaf⟩ := elimConst_threshold_two_spec hn2 hF
    have hα : ∀ S : Finset (Fin n),
        (⊤ : SimpleGraph (Fin n)).IsIndepSet (S : Set (Fin n)) → S.card ≤ 1 := by
      intro S hS
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      exact hS ha hb hab (by simp [hab])
    have hkraft := sum_two_pow_neg_leafSizeIn_le (⊤ : SimpleGraph (Fin n)) hα hGc hGcomp
    have hsum_kric := sum_ge_krichevskiiBound_of_kraft_le_one (fun i => G.leafSizeIn {i}) (by
      simpa using hkraft)
    rw [G.sum_leafSizeIn_singleton, G.leafSizeIn_univ] at hsum_kric
    exact_mod_cast hsum_kric.trans hGleaf

/-- Exact monotone formula leaf size of `threshold (2 ^ k) 2` equals `k * 2 ^ k` for every
`k : ℕ`. -/
theorem eformulaSize_threshold_two_pow (k : ℕ) :
    eformulaSize (threshold (2 ^ k) 2) = (k * 2 ^ k : ℕ) := by
  rw [eformulaSize_threshold_two, krichevskiiBound_pow_two]

/-- Asymptotic `n * log₂ n` lower bound for any monotone formula computing `threshold n 2`,
immediate from `eformulaSize_threshold_two` and `n_mul_logb_le_krichevskiiBound`. -/
theorem n_mul_logb_le_leafSize_threshold_two {n : ℕ} {F : Formula signature n}
    (hF : F.Computes interpretation (threshold n 2)) :
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (F.leafSize : ℝ) := by
  have hkric : krichevskiiBound n ≤ F.leafSize := by
    exact_mod_cast (eformulaSize_threshold_two n).symm.le.trans (eformulaSize_le hF)
  exact (n_mul_logb_le_krichevskiiBound n).trans (by exact_mod_cast hkric)

/-! ### General `TH_k^n` averaging lower bound -/

private theorem choose_mul_sub_eq_mul_choose_pred {n r : ℕ} (hn : 1 ≤ n) :
    n.choose r * (n - r) = n * (n - 1).choose r := by
  have h := Nat.choose_mul_succ_eq (n - 1) r
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [hn1] at h
  linarith

/-- Fixing a `(k - 2)`-subset `S` of variables to `true` reduces a monotone formula for
`threshold n k` to one for `threshold (n - k + 2) 2` on `Sᶜ`. -/
private theorem krichevskiiBound_le_sum_leafSizeIn_compl {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Formula signature n} (hF : F.Computes interpretation (threshold n k))
    {S : Finset (Fin n)} (hScard : S.card = k - 2) :
    krichevskiiBound (n - k + 2) ≤ ∑ i ∈ Sᶜ, F.leafSizeIn {i} := by
  classical
  set m := n - k + 2
  have hSc_card : Sᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
  let e : ↥Sᶜ ≃ Fin m := Sᶜ.equivFinOfCardEq hSc_card
  let sub : Fin n → Formula signature m := fun i =>
    if h : i ∈ Sᶜ then .input (e ⟨i, h⟩) else const true
  let G : Formula signature m := F.bind sub
  have hG_leaf : G.leafSize = ∑ i ∈ Sᶜ, F.leafSizeIn {i} := by
    rw [leafSize_bind]
    calc ∑ i : Fin n, F.leafSizeIn {i} * (sub i).leafSize
        = ∑ i : Fin n, if i ∈ Sᶜ then F.leafSizeIn {i} else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i ∈ Sᶜ
            · simp only [sub, hi, ↓reduceDIte, ↓reduceIte, Formula.leafSize_input, mul_one]
            · simp only [sub, hi, ↓reduceDIte, ↓reduceIte, const, Formula.leafSize_gate,
                Fin.sum_univ_zero, mul_zero]
      _ = ∑ i ∈ Sᶜ, F.leafSizeIn {i} := by rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hG_comp : G.Computes interpretation (threshold m 2) := by
    intro y
    let x : BitString n := fun i => if h : i ∈ Sᶜ then y (e ⟨i, h⟩) else true
    have hGeval : G.eval interpretation y = F.eval interpretation x := by
      rw [Formula.eval_bind]; congr 1; ext i
      by_cases hi : i ∈ Sᶜ <;> simp only [sub, x, hi, ↓reduceDIte] <;> rfl
    rw [hGeval, hF x, Bool.eq_iff_iff, threshold_eq_true_iff, threshold_eq_true_iff]
    have hw_split : BitString.weight x =
        (Sᶜ.filter fun i => x i = true).card + (S.filter fun i => x i = true).card := by
      rw [BitString.weight, ← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_compl]
        tauto
      · exact Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).1
    have hS_true : (S.filter fun i => x i = true).card = k - 2 := by
      rw [Finset.filter_eq_self.mpr fun i hi => by
        simp only [x, Finset.notMem_compl.mpr hi, ↓reduceDIte], hScard]
    have hSc_true : (Sᶜ.filter fun i => x i = true).card = BitString.weight y := by
      rw [BitString.weight]
      refine Finset.card_bij (fun i hi => e ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun i hi => ?_) (fun _ _ _ _ h => congrArg Subtype.val (e.injective h)) (fun j hj => ?_)
      · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        simp only [x, hi1, ↓reduceDIte] at hi2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
      · refine ⟨(e.symm j).val, Finset.mem_filter.mpr ⟨(e.symm j).property, ?_⟩, by simp⟩
        simp only [x, (e.symm j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2
    rw [hw_split, hSc_true, hS_true]
    omega
  rw [← hG_leaf]
  exact_mod_cast (eformulaSize_threshold_two m).symm.le.trans (eformulaSize_le hG_comp)

/-- **General `k`-threshold monotone formula lower bound:**
for all `2 ≤ k ≤ n` and every monotone formula `F : Formula Monotone.signature n` computing
`Cslib.threshold n k`, `(n - k + 2) * F.leafSize ≥ n * krichevskiiBound (n - k + 2)`, proved by
averaging over all `(k - 2)`-subsets fixed to `true`. -/
theorem leafSize_threshold_ge {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (threshold n k)) :
    n * krichevskiiBound (n - k + 2) ≤ (n - k + 2) * F.leafSize := by
  classical
  set r := k - 2
  set m := n - k + 2
  let P := (Finset.univ : Finset (Fin n)).powersetCard r
  have hsum_P := Finset.sum_le_sum (s := P) fun S hS =>
    krichevskiiBound_le_sum_leafSizeIn_compl hk hkn hF (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hsum_P
  have hrhs_swap :
      (∑ S ∈ P, ∑ i ∈ Sᶜ, F.leafSizeIn {i}) = (n - 1).choose r * F.leafSize := by
    have h1 : ∀ S ∈ P, ∑ i ∈ Sᶜ, F.leafSizeIn {i} =
        ∑ i : Fin n, if i ∉ S then F.leafSizeIn {i} else 0 := fun S _ => by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 (i : Fin n) :
        (∑ S ∈ P, if i ∉ S then F.leafSizeIn {i} else 0) =
          (n - 1).choose r * F.leafSizeIn {i} := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hf : P.filter (fun S => i ∉ S) = (Finset.univ.erase i).powersetCard r := by
        ext S
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        exact ⟨fun ⟨⟨_, hc⟩, hnot⟩ => ⟨fun x hx hxi => hnot (hxi ▸ hx), hc⟩,
          fun ⟨hsub, hc⟩ => ⟨⟨fun _ _ => trivial, hc⟩, fun hi => hsub hi rfl⟩⟩
      rw [hf, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum,
      F.sum_leafSizeIn_singleton, F.leafSizeIn_univ]
  rw [hrhs_swap] at hsum_P
  have hcomb : n.choose r * m = n * (n - 1).choose r := by
    rw [show m = n - r by omega]
    exact choose_mul_sub_eq_mul_choose_pred (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (by omega : r ≤ n))
  calc n.choose r * (n * krichevskiiBound m)
      = n * (n.choose r * krichevskiiBound m) := by ring
    _ ≤ n * ((n - 1).choose r * F.leafSize) := Nat.mul_le_mul_left n hsum_P
    _ = (n * (n - 1).choose r) * F.leafSize := by ring
    _ = n.choose r * (m * F.leafSize) := by rw [← hcomb]; ring

/-- Real logarithmic form of the `threshold n k` monotone formula lower bound: for `2 ≤ k ≤ n`
and any monotone formula `F` computing `threshold n k`,
`(n : ℝ) * Real.logb 2 ((n - k + 2 : ℕ) : ℝ) ≤ (F.leafSize : ℝ)`. -/
theorem n_mul_logb_le_leafSize_threshold {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Formula signature n} (hF : F.Computes interpretation (threshold n k)) :
    (n : ℝ) * Real.logb 2 ((n - k + 2 : ℕ) : ℝ) ≤ (F.leafSize : ℝ) := by
  have hm_pos : (0 : ℝ) < ((n - k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k + 2)
  have h1 : (n : ℝ) * (((n - k + 2 : ℕ) : ℝ) * Real.logb 2 ((n - k + 2 : ℕ) : ℝ)) ≤
      (n : ℝ) * (krichevskiiBound (n - k + 2) : ℝ) :=
    mul_le_mul_of_nonneg_left (n_mul_logb_le_krichevskiiBound (n - k + 2)) (Nat.cast_nonneg n)
  have h2 : (n : ℝ) * (krichevskiiBound (n - k + 2) : ℝ) ≤
      ((n - k + 2 : ℕ) : ℝ) * (F.leafSize : ℝ) := by
    exact_mod_cast leafSize_threshold_ge hk hkn hF
  have h3 : ((n - k + 2 : ℕ) : ℝ) * ((n : ℝ) * Real.logb 2 ((n - k + 2 : ℕ) : ℝ)) ≤
      ((n - k + 2 : ℕ) : ℝ) * (F.leafSize : ℝ) := by
    linarith [h1.trans h2]
  exact le_of_mul_le_mul_left h3 hm_pos

/-! ### Part 4: Linear `(3 * n - 5)`-gate monotone circuit separation -/

/-- Builder state for `th2Circuit`: accumulates the monotone `Program`, the prefix-OR wire
`pref` (`⋁_{j ≤ m} x_j`), and the threshold-2 wire `pairOut` (`∃ i < j ≤ m + 1, x_i ∧ x_j`). -/
structure PrefPairState (n : ℕ) where
  /-- Number of binary gates in `program`. -/
  gates : ℕ
  /-- Underlying monotone gate program. -/
  program : Program signature n gates
  /-- Wire computing the prefix disjunction over processed inputs. -/
  pref : Wire n gates
  /-- Wire computing the `2`-threshold indicator over processed inputs. -/
  pairOut : Wire n gates

/-- Initial two-variable step `x₀ ∧ x₁` for `th2Circuit`. -/
@[expose]
def initPrefPair (n : ℕ) (hn : 2 ≤ n) : PrefPairState n where
  gates := 1
  program := Program.empty.gate ⟨.and, ![.input ⟨0, by omega⟩, .input ⟨1, by omega⟩]⟩
  pref := .input ⟨0, by omega⟩
  pairOut := .gate (Fin.last 0)

/-- Extend `PrefPairState` by processing input `x_{k + 1}` with three binary gates. -/
@[expose]
def stepPrefPair (n : ℕ) (k : ℕ) (hk : k + 1 < n) (st : PrefPairState n) :
    PrefPairState n :=
  let p1 : Program signature n (st.gates + 1) :=
    st.program.gate ⟨.or, ![st.pref, .input ⟨k, by omega⟩]⟩
  let pref1 : Wire n (st.gates + 1) := .gate (Fin.last st.gates)
  let p2 : Program signature n (st.gates + 2) :=
    p1.gate ⟨.and, ![pref1, .input ⟨k + 1, hk⟩]⟩
  let pair2 : Wire n (st.gates + 2) := .gate (Fin.last (st.gates + 1))
  let p3 : Program signature n (st.gates + 3) :=
    p2.gate ⟨.or, ![st.pairOut.castSucc.castSucc, pair2]⟩
  ⟨st.gates + 3, p3, pref1.castSucc.castSucc, .gate (Fin.last (st.gates + 2))⟩

/-- Iterate `stepPrefPair` for `m` steps starting from `initPrefPair`. -/
@[expose]
def buildPrefPair (n : ℕ) (hn : 2 ≤ n) : (m : ℕ) → m + 1 < n → PrefPairState n
  | 0, _ => initPrefPair n hn
  | m + 1, hm => stepPrefPair n (m + 1) hm (buildPrefPair n hn m (by omega))

/-- Explicit linear-size binary monotone circuit computing `Cslib.threshold n 2` for `n ≥ 2` with
exactly `3 * n - 5` binary gates. -/
@[expose]
def th2Circuit (n : ℕ) (hn : 2 ≤ n) : Circuit signature n 1 :=
  let st := buildPrefPair n hn (n - 2) (by omega)
  { size := st.gates
    program := st.program
    outputs := fun _ => st.pairOut }

private theorem card_filter_val_eq_ite {n k : ℕ} (hk : k < n) (x : BitString n) :
    #{j : Fin n | j.val = k ∧ x j = true} = if x ⟨k, hk⟩ then 1 else 0 := by
  by_cases hx : x ⟨k, hk⟩
  · simp only [hx, ↓reduceIte, Finset.card_eq_one]
    refine ⟨⟨k, hk⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun hj => hj.1, fun hj => ⟨hj, (Fin.ext hj : j = ⟨k, hk⟩) ▸ hx⟩⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j = ⟨k, hk⟩ := Fin.ext hj.1
    exact hx (hjk ▸ hj.2)

private theorem card_filter_le_succ_split {n b : ℕ} (hb : b + 1 < n) (x : BitString n) :
    #{j : Fin n | j.val ≤ b + 1 ∧ x j = true} =
      #{j : Fin n | j.val ≤ b ∧ x j = true} + (if x ⟨b + 1, hb⟩ then 1 else 0) := by
  have hu : Finset.univ.filter (fun j : Fin n => j.val ≤ b + 1 ∧ x j = true) =
      (Finset.univ.filter fun j : Fin n => j.val ≤ b ∧ x j = true) ∪
        (Finset.univ.filter fun j : Fin n => j.val = b + 1 ∧ x j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hxj : x j <;> simp [hxj]
    omega
  rw [hu, Finset.card_union_of_disjoint, card_filter_val_eq_ite hb x]
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [Finset.mem_filter] at h1 h2
  omega

private theorem buildPrefPair_spec (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m + 1 < n) :
    let st := buildPrefPair n hn m hm
    st.gates = 3 * m + 1 ∧
      ∀ x : BitString n,
        st.program.trace interpretation x st.pref =
          decide (∃ j : Fin n, j.val ≤ m ∧ x j = true) ∧
        st.program.trace interpretation x st.pairOut =
          decide (2 ≤ #{j : Fin n | j.val ≤ m + 1 ∧ x j = true}) := by
  induction m with
  | zero =>
    dsimp only [buildPrefPair, initPrefPair]
    refine ⟨rfl, fun x => ⟨?_, ?_⟩⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Program.trace_input, Nat.le_zero]
      exact ⟨fun hx => ⟨⟨0, by omega⟩, rfl, hx⟩, fun ⟨j, hj, hxj⟩ => by
        have : j = ⟨0, by omega⟩ := Fin.ext hj
        simpa [this] using hxj⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
        Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Wire.elim_input,
        interpretation_and, Bool.and_eq_true]
      have hsplit := card_filter_le_succ_split (n := n) (b := 0) (by omega) x
      have h0 : #{j : Fin n | j.val ≤ 0 ∧ x j = true} = if x ⟨0, by omega⟩ then 1 else 0 := by
        simpa only [Nat.le_zero] using card_filter_val_eq_ite (k := 0) (by omega) x
      rw [hsplit, h0]
      cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> simp
  | succ m ih =>
    obtain ⟨hg, hev⟩ := ih (by omega)
    dsimp only [buildPrefPair, stepPrefPair]
    set st := buildPrefPair n hn m (by omega)
    refine ⟨by omega, fun x => ?_⟩
    obtain ⟨hpref_old, hout_old⟩ := hev x
    let p1 := st.program.gate ⟨.or, ![st.pref, .input ⟨m + 1, by omega⟩]⟩
    let pref1 : Wire n (st.gates + 1) := .gate (Fin.last st.gates)
    let p2 := p1.gate ⟨.and, ![pref1, .input ⟨m + 2, hm⟩]⟩
    let pair2 : Wire n (st.gates + 2) := .gate (Fin.last (st.gates + 1))
    let p3 := p2.gate ⟨.or, ![st.pairOut.castSucc.castSucc, pair2]⟩
    have hp1_pref1 : p1.trace interpretation x pref1 =
        (st.program.trace interpretation x st.pref || x ⟨m + 1, by omega⟩) := by
      change p1.eval interpretation x (Fin.last st.gates) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace]
    have hp3_pref : p3.trace interpretation x pref1.castSucc.castSucc =
        p1.trace interpretation x pref1 := by
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
    have hp2_pair2 : p2.trace interpretation x pair2 =
        (p1.trace interpretation x pref1 && x ⟨m + 2, hm⟩) := by
      change p2.eval interpretation x (Fin.last (st.gates + 1)) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace]
    have hp3_out : p3.trace interpretation x (.gate (Fin.last (st.gates + 2))) =
        (st.program.trace interpretation x st.pairOut || p2.trace interpretation x pair2) := by
      change p3.eval interpretation x (Fin.last (st.gates + 2)) = _
      rw [Program.eval_gate_last]
      have hL : Wire.elim x (p2.eval interpretation x) st.pairOut.castSucc.castSucc =
          st.program.trace interpretation x st.pairOut := by
        change p2.trace interpretation x st.pairOut.castSucc.castSucc = _
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      simp only [Line.eval, interpretation_or, Function.comp_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, hL]
      rfl
    have hex1 : (∃ j : Fin n, j.val ≤ m ∧ x j = true) ∨ x ⟨m + 1, by omega⟩ = true ↔
        ∃ j : Fin n, j.val ≤ m + 1 ∧ x j = true := by
      constructor
      · rintro (⟨j, hj, hxj⟩ | hx)
        · exact ⟨j, by omega, hxj⟩
        · exact ⟨⟨m + 1, by omega⟩, le_rfl, hx⟩
      · rintro ⟨j, hj, hxj⟩
        rcases lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, by omega, hxj⟩
        · refine Or.inr ?_
          have : j = ⟨m + 1, by omega⟩ := Fin.ext heq
          simpa [this] using hxj
    have hpref_new : p3.trace interpretation x pref1.castSucc.castSucc =
        decide (∃ j : Fin n, j.val ≤ m + 1 ∧ x j = true) := by
      rw [hp3_pref, hp1_pref1, hpref_old, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hex1
    have hcard_split :
        #{j : Fin n | j.val ≤ m + 2 ∧ x j = true} =
          #{j : Fin n | j.val ≤ m + 1 ∧ x j = true} + (if x ⟨m + 2, hm⟩ then 1 else 0) :=
      card_filter_le_succ_split (n := n) (b := m + 1) hm x
    have hnonempty_iff :
        (∃ j : Fin n, j.val ≤ m + 1 ∧ x j = true) ↔
          1 ≤ #{j : Fin n | j.val ≤ m + 1 ∧ x j = true} := by
      rw [Finset.one_le_card]
      simp [Finset.Nonempty]
    refine ⟨hpref_new, ?_⟩
    rw [hp3_out, hout_old, hp2_pair2, hp1_pref1, hpref_old, Bool.eq_iff_iff, Bool.or_eq_true,
      Bool.and_eq_true, Bool.or_eq_true]
    simp only [decide_eq_true_eq, hex1, hnonempty_iff, show m + 1 + 1 = m + 2 from rfl, hcard_split]
    set c := #{j : Fin n | j.val ≤ m + 1 ∧ x j = true}
    cases x ⟨m + 2, hm⟩ <;> simp only [↓reduceIte, Bool.false_eq_true,
      and_false, and_true, or_false] <;> omega

/-- `th2Circuit n hn` has exact gate count `3 * n - 5` for every `n ≥ 2`. -/
theorem th2Circuit_size (n : ℕ) (hn : 2 ≤ n) : (th2Circuit n hn).size = 3 * n - 5 := by
  have h := (buildPrefPair_spec n hn (n - 2) (by omega)).1
  change (buildPrefPair n hn (n - 2) (by omega)).gates = 3 * n - 5
  omega

/-- Every gate in `th2Circuit n hn` has fan-in at most `2`. -/
theorem th2Circuit_fanInAtMost (n : ℕ) (hn : 2 ≤ n) : (th2Circuit n hn).FanInAtMost 2 :=
  Circuit.fanInAtMost_of_arity_le (fun op => by cases op <;> simp) _

/-- `th2Circuit n hn` computes `single (Cslib.threshold n 2)` under `Monotone.interpretation`. -/
theorem th2Circuit_computes (n : ℕ) (hn : 2 ≤ n) :
    (th2Circuit n hn).Computes interpretation (single (threshold n 2)) := by
  intro x
  funext outIdx
  fin_cases outIdx
  have hout := ((buildPrefPair_spec n hn (n - 2) (by omega)).2 x).2
  have hle : ∀ j : Fin n, j.val ≤ n - 2 + 1 := fun j => by omega
  have hw : #{j : Fin n | j.val ≤ n - 2 + 1 ∧ x j = true} = BitString.weight x := by
    rw [BitString.weight]
    congr 1
    ext j
    simp [hle j]
  change (buildPrefPair n hn (n - 2) (by omega)).program.trace interpretation x
      (buildPrefPair n hn (n - 2) (by omega)).pairOut = threshold n 2 x
  rw [hout, hw, threshold_apply]

/-- For every `n ≥ 5`, `3 * n - 3 ≤ krichevskiiBound n` (tight at `n = 5`, where both sides equal
`12`). -/
private theorem three_mul_sub_three_le_krichevskiiBound :
    ∀ n : ℕ, 5 ≤ n → 3 * n - 3 ≤ krichevskiiBound n
  | n, hn => by
    rcases lt_or_ge n 10 with hlt10 | hge10
    · interval_cases n <;> simp only [krichevskiiBound] <;> decide
    · have hL := three_mul_sub_three_le_krichevskiiBound (n / 2) (by omega)
      have hR := three_mul_sub_three_le_krichevskiiBound (n - n / 2) (by omega)
      rw [krichevskiiBound_recurrence (by omega : 2 ≤ n)]
      have : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
      omega
termination_by n => n

/-- **Same-unit gate-count separation between monotone circuits and formulas:**
for every `n ≥ 5` and every monotone formula `F : Formula Monotone.signature n` computing
`Cslib.threshold n 2`, `th2Circuit n (by omega)` uses strictly fewer binary gates than `F`
(`(th2Circuit n _).size < F.size`, equivalently `< F.toCircuit.size`).
For `n ∈ {2, 3, 4}`, `3 * n - 5 = krichevskiiBound n - 1` matches the optimal formula gate count,
so `n = 5` (`10 < 11`) is the exact threshold of strict gate-count separation. -/
theorem th2Circuit_size_lt_formula_size {n : ℕ} (hn : 5 ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (threshold n 2)) :
    (th2Circuit n (by omega)).size < F.size := by
  have hleaf_le : F.leafSize ≤ F.size + 1 := by
    simpa using Formula.leafSize_le (r := 2) (fun op => by cases op <;> simp) F
  have hkric_le : krichevskiiBound n ≤ F.leafSize := by
    exact_mod_cast (eformulaSize_threshold_two n).symm.le.trans (eformulaSize_le hF)
  have hbound := three_mul_sub_three_le_krichevskiiBound n hn
  rw [th2Circuit_size n (by omega)]
  omega

/-- **Quantitative logarithmic separation between monotone circuits and formulas:**
for every `n ≥ 2` and every monotone formula `F : Formula Monotone.signature n` computing
`Cslib.threshold n 2`,
`Real.logb 2 (n : ℝ) * ((th2Circuit n hn).size : ℝ) < 3 * ((F.size : ℝ) + 1)`. -/
theorem th2Circuit_log_separation {n : ℕ} (hn : 2 ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (threshold n 2)) :
    Real.logb 2 (n : ℝ) * ((th2Circuit n hn).size : ℝ) < 3 * ((F.size : ℝ) + 1) := by
  have hleaf_le : (F.leafSize : ℝ) ≤ (F.size : ℝ) + 1 := by
    have hnat : F.leafSize ≤ F.size + 1 := by
      simpa using Formula.leafSize_le (r := 2) (fun op => by cases op <;> simp) F
    exact_mod_cast hnat
  have hnlog : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (F.leafSize : ℝ) :=
    n_mul_logb_le_leafSize_threshold_two hF
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hsize_lt : ((th2Circuit n hn).size : ℝ) < 3 * (n : ℝ) := by
    rw [th2Circuit_size n hn]
    have hlt : 3 * n - 5 < 3 * n := by omega
    cast_linarith
  have hmul : Real.logb 2 (n : ℝ) * ((th2Circuit n hn).size : ℝ) <
      Real.logb 2 (n : ℝ) * (3 * (n : ℝ)) :=
    mul_lt_mul_of_pos_left hsize_lt hlog_pos
  linarith

/-- **Super-constant multiplicative gate-count separation:** for every constant factor `C : ℝ`,
there exists `N : ℕ` such that for every `n ≥ N` (`2 ≤ n`) and every monotone formula
`F : Formula Monotone.signature n` computing `Cslib.threshold n 2`,
`C * ((th2Circuit n hn2).size : ℝ) < (F.size : ℝ)`. -/
theorem th2Circuit_superconstant_separation (C : ℝ) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn2 : 2 ≤ n), N ≤ n → ∀ (F : Formula signature n),
      F.Computes interpretation (threshold n 2) →
      C * ((th2Circuit n hn2).size : ℝ) < (F.size : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (3 * max C 0 + 3)
  let k' := max k 3
  refine ⟨2 ^ k', fun n hn2 hn F hF => ?_⟩
  have hk3 : 3 ≤ k' := le_max_right k 3
  have hn8 : 8 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk3) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : (k' : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_natCast]
    exact_mod_cast hn
  have hk'_ge : 3 * C + 3 ≤ (k' : ℝ) := by
    have hkk' : k ≤ k' := le_max_left k 3
    have hC : C ≤ max C 0 := le_max_left C 0
    cast_linarith
  have hsep := th2Circuit_log_separation hn2 hF
  have hs_ge : (1 : ℝ) ≤ ((th2Circuit n hn2).size : ℝ) := by
    rw [th2Circuit_size n hn2]
    exact_mod_cast (by omega : 1 ≤ 3 * n - 5)
  have hmul : (3 * C + 3) * ((th2Circuit n hn2).size : ℝ) ≤
      Real.logb 2 (n : ℝ) * ((th2Circuit n hn2).size : ℝ) :=
    mul_le_mul_of_nonneg_right (hk'_ge.trans hlog) (by linarith)
  nlinarith

end Cslib.Circuits.Monotone
