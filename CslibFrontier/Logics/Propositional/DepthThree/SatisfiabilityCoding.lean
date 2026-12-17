/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative
public import CslibFrontier.Logics.Propositional.SigmaThree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Circuit.Boolean.AltFormula.SigmaThree
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Unique
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# PPSZ `d`-isolated solution bounds and `Σ₃^k` lower bounds for codes

Summing the PPSZ success probability `PPSZ.round_success_of_isolated` over the `d`-isolated
satisfying assignments of a width-`k` CNF formula `φ` on `n` variables shows that there are at most
`2 ^ ((1 - PPSZ.qbar k d) n)` of them. Combining this with `PPSZ.mu_div_sub_qbar_le_eps` from
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative` yields the `Σ₃^k` lower
bounds of [Paturi, Pudlák, Saks, and Zane, Section 5][PaturiPudlakSaksZane2005]:

* `CNF.card_isIsolated_le`: for `k ≥ 3` and `d ≥ 1`, a width-`k` CNF formula on `n` variables has
  at most `2 ^ ((1 - μ_k / (k - 1) + ε_k^(d)) n)` `d`-isolated satisfying assignments, where
  `ε_k^(d) = 3 / ((d - 1) (k - 2) + 2)` (the `L = 0` case of Theorem 4, pp. 343, 361).
* `IsSigmaThree.card_isIsolated_mul_two_rpow_neg_le`: for `k ≥ 3` and `d ≥ 1`, any `Σ₃^k` formula
  computing `f` has at least `I_d(f) · 2 ^ (-(1 - μ_k / (k - 1) + ε_k^(d)) n)` CNF formulas
  (Corollary 16, pp. 362–363).
* `IsSigmaThree.two_rpow_le_length_of_code`, `two_rpow_le_sigmaThreeSize_of_code`,
  `two_rpow_le_altFormula_size_of_code`: for `k ≥ 3` and `n ≥ 2`, every `Σ₃^k` formula (and every
  depth-three alternating formula `AltFormula n 3` with disjunction at the root and bottom fan-in
  at most `k`) computing the characteristic function of a code `E ⊆ {0, 1}^n` of minimum Hamming
  distance `> log₂ n` with `|E| ≥ 2 ^ (n - n / log₂ n)` has at least
  `2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n)` CNF formulas / gates (Theorem 5, pp. 344, 363).

For single-bit (`1`-isolated) bounds and parity `Σ₃^k` / `Σ₃` bounds from
[Paturi, Pudlák, and Zane][PPZ1997] ([journal version][PaturiPudlakZane1999], Lemmas 2 and 4 and
Theorem 6), see `CslibFrontier.Logics.Propositional.CNF.Coding` and
`CslibFrontier.Logics.Propositional.Parity.DepthThree`.

## Main results

* `Cslib.Logic.PL.CNF.card_isIsolated_le_two_rpow`: raw `qbar` bound `2 ^ ((1 - qbar k d) n)` on
  `d`-isolated solutions of a `k`-CNF formula for arbitrary `k, d : ℕ`.
* `Cslib.Logic.PL.card_true_le_sigmaThreeSize_mul_two_rpow`: minimum-distance `Σ₃^k` transfer
  `#{x | f x = true} ≤ sigmaThreeSize k f * 2 ^ ((1 - qbar k d) n)` for arbitrary `k, d : ℕ`.
* `Cslib.Logic.PL.CNF.card_isIsolated_le`: width-`k` CNF bound on `d`-isolated solutions
  (`L = 0` case of PPSZ Theorem 4).
* `Cslib.Logic.PL.IsSigmaThree.card_isIsolated_mul_two_rpow_neg_le`: `Σ₃^k` lower bound from
  `d`-isolated true inputs (PPSZ Corollary 16).
* `Cslib.Logic.PL.IsSigmaThree.two_rpow_le_length_of_code`: plain-`ℝ` `Σ₃^k` lower bound for
  error-correcting codes (PPSZ Theorem 5).
* `Cslib.Logic.PL.two_rpow_le_sigmaThreeSize_of_code`: `ℕ∞`/`ℝ≥0∞` `Σ₃^k(f)` lower bound for
  error-correcting codes (PPSZ Theorem 5).
* `Cslib.Logic.PL.two_rpow_le_altFormula_size_of_code`: plain-`ℝ` `AltFormula n 3` gate-count lower
  bound for error-correcting codes (PPSZ Theorem 5 via `AltFormula.isSigmaThree_iff`).

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential Lower Bounds for Depth 3 Boolean
  Circuits*][PaturiSaksZane2000]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PPZ1997]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PaturiPudlakZane1999]
-/

public section

namespace Cslib.Logic.PL

open Finset Cslib.Complexity
open scoped ENNReal

variable {n k d Δ : ℕ}

/-- **PPSZ `d`-isolated satisfiability coding bound** ([PaturiPudlakSaksZane2005, Section 5];
`k = 2` recovers [PaturiSaksZane2000]): a width-`k` CNF formula on `n` variables has at most
`2 ^ ((1 - PPSZ.qbar k d) n)` `d`-isolated satisfying assignments, by summing
`PPSZ.round_success_of_isolated` against `Probability.PMF.toOuterMeasure_toReal_le_one`. -/
theorem CNF.card_isIsolated_le_two_rpow (φ : CNF (Fin n)) (hlen : ∀ c ∈ φ, c.length ≤ k)
    (d : ℕ) [DecidablePred fun σ : BitString n => φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d] :
    (#{σ : BitString n | φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d} : ℝ) ≤
      (2 : ℝ) ^ ((1 - PPSZ.qbar k d) * n) := by
  classical
  set T : Finset (BitString n) :=
    univ.filter fun σ : BitString n => φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d
  set μ := PPSZ.round φ (∑ i ∈ range d, (k - 1) ^ i)
  let emb : BitString n → Fin n → Option Bool := fun σ x => some (σ x)
  have hemb : Function.Injective emb := fun σ₁ σ₂ h =>
    funext fun x => Option.some.inj (congrFun h x)
  have hsum : (#T : ℝ) * (2 : ℝ) ^ (-((1 - PPSZ.qbar k d) * n)) ≤ 1 := by
    calc (#T : ℝ) * (2 : ℝ) ^ (-((1 - PPSZ.qbar k d) * n))
        ≤ ∑ σ ∈ T, (μ (emb σ)).toReal :=
          (card_nsmul_le_sum T _ _ fun σ hσ =>
            PPSZ.round_success_of_isolated (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2 hlen
              le_rfl).trans_eq' (nsmul_eq_mul _ _)
      _ = (∑ σ ∈ T, μ (emb σ)).toReal :=
          (ENNReal.toReal_sum fun σ _ => μ.apply_ne_top (emb σ)).symm
      _ = (μ.toOuterMeasure (T.image emb : Set _)).toReal := by
          rw [PMF.toOuterMeasure_apply_finset, sum_image fun _ _ _ _ h => hemb h]
      _ ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _
  refine le_of_mul_le_mul_right ?_
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((1 - PPSZ.qbar k d) * n)))
  rwa [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]

/-- If `σ` satisfies `φ` and every other satisfying assignment of `φ` is at Hamming distance
strictly greater than `d`, then `PPSZ.IsIsolated φ σ d`. -/
private theorem isIsolated_of_lt_hammingDist {φ : CNF (Fin n)} {σ : BitString n}
    (hdist : ∀ τ, φ.eval τ = true → τ ≠ σ → d < hammingDist σ τ) :
    PPSZ.IsIsolated φ σ d := fun D ⟨i, hi⟩ hDle hflip => by
  have hne : BitString.flipOn D σ ≠ σ := fun h => by
    have := congrFun h i
    simp [BitString.flipOn_apply_of_mem hi] at this
  have hhd : hammingDist σ (BitString.flipOn D σ) = #D := by
    rw [hammingDist]
    refine congrArg card (ext fun j => ?_)
    by_cases hj : j ∈ D <;> simp [BitString.flipOn, hj]
  exact (hdist _ hflip hne).not_ge (hhd.trans_le hDle)

/-- Summing per-formula upper bounds `#(A φ) ≤ B` over a `biUnion` cover of `S` by `Fs`. -/
private theorem card_le_length_mul {Fs : List (CNF (Fin n))} {S : Finset (BitString n)}
    {A : CNF (Fin n) → Finset (BitString n)} {B : ℝ} (hB : 0 ≤ B)
    (hcov : ∀ σ ∈ S, ∃ φ ∈ Fs, σ ∈ A φ) (hA : ∀ φ ∈ Fs, (#(A φ) : ℝ) ≤ B) :
    (#S : ℝ) ≤ Fs.length * B := by
  have hsub : S ⊆ Fs.toFinset.biUnion A := fun σ hσ => by
    obtain ⟨φ, hφ, hσA⟩ := hcov σ hσ
    exact mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hσA⟩
  calc (#S : ℝ)
      ≤ ∑ φ ∈ Fs.toFinset, (#(A φ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ #Fs.toFinset * B :=
        (sum_le_card_nsmul _ _ _ fun φ hφ => hA φ (List.mem_toFinset.mp hφ)).trans_eq
          (nsmul_eq_mul _ _)
    _ ≤ Fs.length * B := mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le Fs) hB

/-- **Bound on `d`-isolated solutions of a `k`-CNF formula** (the `L = 0` case of
[Paturi, Pudlák, Saks, and Zane, Section 1, Theorem 4 (p. 343) and Section 5 (p. 361)]
[PaturiPudlakSaksZane2005], without extra wide clauses): for `k ≥ 3` and `d ≥ 1`, any width-`k`
CNF formula `φ` on `n` variables has at most
`2 ^ ((1 - μ_k / (k - 1) + 3 / ((d - 1) (k - 2) + 2)) n)` `d`-isolated satisfying assignments. -/
theorem CNF.card_isIsolated_le (hk : 3 ≤ k) (hd : 1 ≤ d) (φ : CNF (Fin n))
    (hlen : ∀ c ∈ φ, c.length ≤ k)
    [DecidablePred fun σ : BitString n => φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d] :
    (#{σ : BitString n | φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d} : ℝ) ≤
      (2 : ℝ) ^
        ((1 - PPSZ.mu k / ((k : ℝ) - 1) + 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2)) * n) := by
  refine (CNF.card_isIsolated_le_two_rpow φ hlen d).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [PPSZ.mu_div_sub_qbar_le_eps hk hd]) n.cast_nonneg

/-- **Minimum-distance `Σ₃^k` transfer via PPSZ `d`-isolated coding**: for any `k, d : ℕ`,
if distinct true inputs of `f : BitString n → Bool` have Hamming distance strictly greater than `d`,
then `#{x | f x = true} ≤ sigmaThreeSize k f * 2 ^ ((1 - PPSZ.qbar k d) * n)`. -/
theorem card_true_le_sigmaThreeSize_mul_two_rpow (f : BitString n → Bool)
    (hdist : ∀ x y : BitString n, f x = true → f y = true → x ≠ y → d < hammingDist x y) :
    (#{x : BitString n | f x = true} : ℝ≥0∞) ≤
      (sigmaThreeSize k f : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((1 - PPSZ.qbar k d) * n)) := by
  classical
  cases hsz : sigmaThreeSize k f using ENat.recTopCoe with
  | top =>
    rw [ENat.toENNReal_top, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  | coe m =>
    have hnot : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ sigmaThreeSize k f := by
      rw [hsz, ENat.natCast_le_natCast]
      omega
    rw [le_sigmaThreeSize_iff] at hnot
    push Not at hnot
    obtain ⟨Fs, hFs, hlen⟩ := hnot
    have hlen' : Fs.length ≤ m := by
      have := ENat.natCast_lt_natCast.mp hlen
      omega
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((card_le_length_mul
      (A := fun φ => univ.filter fun σ : BitString n => φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d)
      (by positivity)
      (fun σ hσ => by
        obtain ⟨φ, hφ, hφσ⟩ := List.any_eq_true.mp ((hFs.2 σ).symm.trans (mem_filter.mp hσ).2)
        refine ⟨φ, hφ, mem_filter.mpr ⟨mem_univ _, hφσ,
          isIsolated_of_lt_hammingDist fun τ hφτ hne =>
            hdist σ τ (mem_filter.mp hσ).2
              ((hFs.2 τ).trans (List.any_eq_true.mpr ⟨φ, hφ, hφτ⟩)) hne.symm⟩⟩)
      fun φ hφ => CNF.card_isIsolated_le_two_rpow φ (hFs.1 φ hφ) d).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen') (by positivity)

/-- **`Σ₃^k` lower bound from `d`-isolated true inputs**
[Paturi, Pudlák, Saks, and Zane, Section 5, Corollary 16 (pp. 362–363)][PaturiPudlakSaksZane2005]:
for `k ≥ 3` and `d ≥ 1`, any `Σ₃^k` formula `Fs` computing `f : BitString n → Bool` has at least
`I_d(f) · 2 ^ (-(1 - μ_k / (k - 1) + ε_k^(d)) n)` CNF formulas, where `I_d(f)` is the number of
true inputs of `f` having no other true input within Hamming distance `d` and
`ε_k^(d) = 3 / ((d - 1) (k - 2) + 2)`. -/
theorem IsSigmaThree.card_isIsolated_mul_two_rpow_neg_le (hk : 3 ≤ k) (hd : 1 ≤ d)
    {f : BitString n → Bool} {Fs : List (CNF (Fin n))} (hFs : IsSigmaThree k f Fs) :
    (#{σ : BitString n | f σ = true ∧ ∀ τ, f τ = true → τ ≠ σ → d < hammingDist σ τ} : ℝ) *
      (2 : ℝ) ^
        (-((1 - PPSZ.mu k / ((k : ℝ) - 1) + 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2)) * n)) ≤
      Fs.length := by
  classical
  set E := (1 - PPSZ.mu k / ((k : ℝ) - 1) + 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2)) * n
  have hcard : (#{σ : BitString n |
      f σ = true ∧ ∀ τ, f τ = true → τ ≠ σ → d < hammingDist σ τ} : ℝ) ≤
      Fs.length * (2 : ℝ) ^ E :=
    card_le_length_mul
      (A := fun φ => univ.filter fun σ : BitString n =>
        φ.eval σ = true ∧ PPSZ.IsIsolated φ σ d)
      (by positivity)
      (fun σ hσ => by
        obtain ⟨hfσ, hiso⟩ := (mem_filter.mp hσ).2
        obtain ⟨φ, hφ, hφσ⟩ := List.any_eq_true.mp ((hFs.2 σ).symm.trans hfσ)
        refine ⟨φ, hφ, mem_filter.mpr ⟨mem_univ _, hφσ, isIsolated_of_lt_hammingDist fun τ hφτ =>
          hiso τ ((hFs.2 τ).trans (List.any_eq_true.mpr ⟨φ, hφ, hφτ⟩))⟩⟩)
      fun φ hφ => CNF.card_isIsolated_le hk hd φ (hFs.1 φ hφ)
  rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hcard

/-- **`Σ₃^k` lower bound for error-correcting codes**
[Paturi, Pudlák, Saks, and Zane, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)]
[PaturiPudlakSaksZane2005]: for `k ≥ 3` and `n ≥ 2`, if `f : BitString n → Bool` is the
characteristic function of an error-correcting code of minimum Hamming distance `> log₂ n` with at
least `2 ^ (n - n / log₂ n)` codewords, then every `Σ₃^k` formula `Fs` computing `f` has at least
`2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n)` CNF formulas. -/
theorem IsSigmaThree.two_rpow_le_length_of_code (hk : 3 ≤ k) (hn : 2 ≤ n)
    {f : BitString n → Bool}
    (hdist : ∀ x y, f x = true → f y = true → x ≠ y → Real.logb 2 n < hammingDist x y)
    (hcard : (2 : ℝ) ^ ((n : ℝ) - n / Real.logb 2 n) ≤ #{x : BitString n | f x = true})
    {Fs : List (CNF (Fin n))} (hFs : IsSigmaThree k f Fs) :
    (2 : ℝ) ^ (PPSZ.mu k / ((k : ℝ) - 1) * n - 4 * n / Real.logb 2 n) ≤ Fs.length := by
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := zero_lt_one.trans_le hlog1
  set d : ℕ := ⌊Real.logb 2 (n : ℝ)⌋₊
  have hd1 : 1 ≤ d := Nat.le_floor (by exact_mod_cast hlog1)
  have hiso_eq : (univ.filter fun σ : BitString n =>
      f σ = true ∧ ∀ τ, f τ = true → τ ≠ σ → d < hammingDist σ τ) =
      univ.filter fun x : BitString n => f x = true := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    refine fun hσ τ hτ hne =>
      Nat.cast_lt.mp ((Nat.floor_le hlog_pos.le).trans_lt (hdist σ τ hσ hτ hne.symm))
  have hcor := hFs.card_isIsolated_mul_two_rpow_neg_le hk hd1
  rw [hiso_eq] at hcor
  have heps : 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤ 3 / Real.logb 2 n := by
    have hlt : Real.logb 2 (n : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    exact div_le_div_of_nonneg_left (by norm_num) hlog_pos (by cast_nlinarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcor)
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hmul : 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2) * n ≤ 3 * n / Real.logb 2 n :=
    (mul_le_mul_of_nonneg_right heps n.cast_nonneg).trans_eq (by ring)
  have h4 : (n : ℝ) / Real.logb 2 n + 3 * n / Real.logb 2 n = 4 * n / Real.logb 2 n := by ring
  linarith

/-- **`Σ₃^k(f)` lower bound for error-correcting codes**
[Paturi, Pudlák, Saks, and Zane, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)]
[PaturiPudlakSaksZane2005]: for `k ≥ 3` and `n ≥ 2`, if `f : BitString n → Bool` is the
characteristic function of an error-correcting code of minimum Hamming distance `> log₂ n` with at
least `2 ^ (n - n / log₂ n)` codewords, then
`2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n) ≤ sigmaThreeSize k f` (and hence any `Σ₃^k` formula `Fs`
computing `f` satisfies the same bound via `sigmaThreeSize_le_length`). -/
theorem two_rpow_le_sigmaThreeSize_of_code (hk : 3 ≤ k) (hn : 2 ≤ n) {f : BitString n → Bool}
    (hdist : ∀ x y, f x = true → f y = true → x ≠ y → Real.logb 2 n < hammingDist x y)
    (hcard : (2 : ℝ) ^ ((n : ℝ) - n / Real.logb 2 n) ≤ #{x : BitString n | f x = true}) :
    ENNReal.ofReal ((2 : ℝ) ^ (PPSZ.mu k / ((k : ℝ) - 1) * n - 4 * n / Real.logb 2 n)) ≤
      (sigmaThreeSize k f : ℝ≥0∞) := by
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize (k := k) (by omega) f
  rw [← hlen, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hFs.two_rpow_le_length_of_code hk hn hdist hcard)

/-- **Depth-three alternating-formula lower bound for error-correcting codes**
[Paturi, Pudlák, Saks, and Zane, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)]
[PaturiPudlakSaksZane2005]: for `k ≥ 3` and `n ≥ 2`, every depth-three alternating formula
`Fs : AltFormula n 3` with disjunction at the root and bottom fan-in at most `k` computing an
error-correcting code of minimum Hamming distance `> log₂ n` with at least
`2 ^ (n - n / log₂ n)` codewords has gate count
`Fs.size ≥ 2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n)`. -/
theorem two_rpow_le_altFormula_size_of_code (hk : 3 ≤ k) (hn : 2 ≤ n) {f : BitString n → Bool}
    (hdist : ∀ x y, f x = true → f y = true → x ≠ y → Real.logb 2 n < hammingDist x y)
    (hcard : (2 : ℝ) ^ ((n : ℝ) - n / Real.logb 2 n) ≤ #{x : BitString n | f x = true})
    (Fs : Circuits.Boolean.AltFormula n 3) (hb : Fs.bottomFanIn ≤ k)
    (he : ∀ x, f x = Circuits.Boolean.AltFormula.eval .or Fs x) :
    (2 : ℝ) ^ (PPSZ.mu k / ((k : ℝ) - 1) * n - 4 * n / Real.logb 2 n) ≤ Fs.size :=
  ((Circuits.Boolean.AltFormula.isSigmaThree_iff.mpr ⟨hb, he⟩).two_rpow_le_length_of_code
    hk hn hdist hcard).trans (Nat.cast_le.mpr (Circuits.Boolean.AltFormula.length_lt_size Fs).le)

end Cslib.Logic.PL
