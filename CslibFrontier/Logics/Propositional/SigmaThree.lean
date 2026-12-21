/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.SubcubeFree
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Tactic.RealLog

/-!
# Depth-three formulas of bottom fan-in `k`

A `Σ₃^k` formula for `f` is an OR of formulas in conjunctive normal form of width at most `k`
computing `f` (`IsSigmaThree`), and `Σ₃^k(f)` is the least number of formulas in one
(`sigmaThreeSize`); dually `Π₃^k(f) = Σ₃^k(¬f)` (`IsPiThree`, `piThreeSize_eq_sigmaThreeSize_not`).
If the true inputs of `f` contain no subcube of dimension `D`, neither do the solutions of any
formula in an OR computing `f`, so the bound on such formulas gives
`|f⁻¹(1)| ≤ Σ₃^k(f) · 2 ^ ((1 - 1 / k + ε) N + C D)` (`card_filter_le_sigmaThreeSize_mul`). For a
family of functions with `2 ^ (n - o(n))` true inputs containing no subcube of dimension `o(n)` (a
*subcube disperser*), `Σ₃^k(f) ≥ 2 ^ ((1 / k - ε) n)` for all large `n`
(`eventually_two_rpow_le_sigmaThreeSize`). The exponent `1 / k` cannot be improved: parity has no
subcube of dimension one among its true inputs, and is an OR of `2 ^ (n / k - 1)` formulas of
width `k` when `k` divides `n` (`CNF.exists_any_eval_eq_parity`).

## Main definitions

* `Cslib.Logic.PL.IsSigmaThree`, `Cslib.Logic.PL.IsPiThree`: depth-three formulas of bottom
  fan-in `k`.
* `Cslib.Logic.PL.sigmaThreeSize`, `Cslib.Logic.PL.piThreeSize`: `Σ₃^k(f)` and `Π₃^k(f)`.
* `Cslib.Logic.PL.CNF.minterm`: the CNF formula of unit clauses accepting a single input.

## Main results

* `Cslib.Logic.PL.piThreeSize_eq_sigmaThreeSize_not`: De Morgan duality.
* `Cslib.Logic.PL.card_filter_le_sigmaThreeSize_mul`: the finite bound.
* `Cslib.Logic.PL.eventually_two_rpow_le_sigmaThreeSize`,
  `Cslib.Logic.PL.eventually_two_rpow_le_piThreeSize`: subcube dispersers need `2 ^ ((1/k - ε) n)`
  formulas.

## References

* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability coding lemma*][PaturiPudlakZane1999]
* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Finset Filter Asymptotics BitString
open scoped ENNReal

variable {N : ℕ}

/-- `Fs` is a `Σ₃^k` formula for `f`: an OR of formulas in conjunctive normal form of width at
most `k` computing `f`. -/
def IsSigmaThree (k : ℕ) (f : BitString N → Bool) (Fs : List (CNF (Fin N))) : Prop :=
  (∀ F ∈ Fs, ∀ c ∈ F, c.length ≤ k) ∧ ∀ x, f x = Fs.any fun F => F.eval x

/-- `Gs` is a `Π₃^k` formula for `f`: an AND of formulas in disjunctive normal form of width at
most `k` computing `f`. -/
def IsPiThree (k : ℕ) (f : BitString N → Bool) (Gs : List (DNF (Fin N))) : Prop :=
  (∀ G ∈ Gs, ∀ t ∈ G, t.length ≤ k) ∧ ∀ x, f x = Gs.all fun G => G.eval x

/-- `Σ₃^k(f)`: the least number of formulas in a `Σ₃^k` formula for `f` (taking value `⊤` when no
`Σ₃^k` formula computes `f`, e.g. at `k = 0` for non-constant `f`); finite for `k ≥ 1`
(`exists_isSigmaThree`). -/
noncomputable def sigmaThreeSize (k : ℕ) (f : BitString N → Bool) : ℕ∞ :=
  ⨅ Fs : {Fs : List (CNF (Fin N)) // IsSigmaThree k f Fs}, (Fs.val.length : ℕ∞)

/-- `Π₃^k(f)`: the least number of formulas in a `Π₃^k` formula for `f` (taking value `⊤` when no
`Π₃^k` formula computes `f`). -/
noncomputable def piThreeSize (k : ℕ) (f : BitString N → Bool) : ℕ∞ :=
  ⨅ Gs : {Gs : List (DNF (Fin N)) // IsPiThree k f Gs}, (Gs.val.length : ℕ∞)

/-- The formula accepting exactly `x`: one unit clause per variable. -/
def CNF.minterm (x : BitString N) : CNF (Fin N) :=
  (List.finRange N).map fun i => [(i, x i)]

/-- `CNF.minterm x` evaluates to `true` on `y` iff `y = x`. -/
theorem CNF.eval_minterm_eq_true_iff (x y : BitString N) :
    (CNF.minterm x).eval y = true ↔ y = x := by
  simp [funext_iff, CNF.minterm, CNF.eval_map_eq_true_iff]

/-- Every function has a `Σ₃^k` formula for `k ≥ 1`: the OR of the minterms of its true
inputs. -/
theorem exists_isSigmaThree {k : ℕ} (hk : 1 ≤ k) (f : BitString N → Bool) :
    ∃ Fs, IsSigmaThree k f Fs :=
  ⟨({x | f x = true} : Finset (BitString N)).toList.map CNF.minterm,
    fun _ hF _ hc => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hF
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc
      simpa using hk,
    fun _ => Bool.eq_iff_iff.2 (by simp [CNF.eval_minterm_eq_true_iff])⟩

/-- For `k ≥ 1`, there exists a `Σ₃^k` formula for `f` attaining `sigmaThreeSize k f`. -/
theorem exists_isSigmaThree_length_eq_sigmaThreeSize {k : ℕ} (hk : 1 ≤ k)
    (f : BitString N → Bool) :
    ∃ Fs, IsSigmaThree k f Fs ∧ (Fs.length : ℕ∞) = sigmaThreeSize k f :=
  ENat.exists_eq_iInf_subtype_natCast (exists_isSigmaThree hk f)

/-- Every `Σ₃^k` formula for `f` has at least `sigmaThreeSize k f` CNF formulas. -/
theorem sigmaThreeSize_le_length {k : ℕ} {f : BitString N → Bool} {Fs : List (CNF (Fin N))}
    (h : IsSigmaThree k f Fs) : sigmaThreeSize k f ≤ Fs.length :=
  ENat.iInf_subtype_natCast_le h

/-- Lower bounds on `sigmaThreeSize k f` are lower bounds on every `Σ₃^k` formula for `f`. -/
theorem le_sigmaThreeSize_iff {k : ℕ} {f : BitString N → Bool} {t : ℕ∞} :
    t ≤ sigmaThreeSize k f ↔ ∀ Fs, IsSigmaThree k f Fs → t ≤ Fs.length :=
  ENat.le_iInf_subtype_natCast_iff

/-- **De Morgan duality**: an AND of formulas in disjunctive normal form computes `f` exactly when
the OR of their negations, of the same widths, computes `¬f`. -/
theorem isPiThree_iff_isSigmaThree_map_negate {k : ℕ} {f : BitString N → Bool}
    (Gs : List (DNF (Fin N))) :
    IsPiThree k f Gs ↔ IsSigmaThree k (fun x => !f x) (Gs.map DNF.negate) := by
  unfold IsPiThree IsSigmaThree
  refine and_congr ⟨fun h F hF c hc => ?_, fun h G hG t ht => ?_⟩ (forall_congr' fun x => ?_)
  · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    simpa [Term.negate] using h G hG t ht
  · simpa [Term.negate] using h _ (List.mem_map_of_mem hG) _ (List.mem_map_of_mem ht)
  · rw [List.any_map]
    simp only [Function.comp_def, DNF.eval_negate, List.any_eq_not_all_not, Bool.not_not]
    cases f x <;> cases Gs.all fun G => G.eval x <;> simp

/-- `Π₃^k(f) = Σ₃^k(¬f)`. -/
theorem piThreeSize_eq_sigmaThreeSize_not (k : ℕ) (f : BitString N → Bool) :
    piThreeSize k f = sigmaThreeSize k (fun x => !f x) :=
  le_antisymm
    (le_sigmaThreeSize_iff.mpr fun Fs hFs =>
      (ENat.iInf_subtype_natCast_le (d := List.length)
        ((isPiThree_iff_isSigmaThree_map_negate (Fs.map CNF.negate)).mpr (by
          rwa [List.map_map, show DNF.negate ∘ CNF.negate = id from funext CNF.negate_negate,
            List.map_id]))).trans_eq (by simp))
    (ENat.le_iInf_subtype_natCast_iff.mpr fun Gs hGs =>
      (sigmaThreeSize_le_length ((isPiThree_iff_isSigmaThree_map_negate Gs).mp hGs)).trans_eq
        (by simp))

/-- **The finite bound**: for `k ≥ 1` and `ε > 0` there is `C ≥ 0` such that every OR of `t`
formulas of width at most `k` computing a function whose true inputs contain no subcube of
dimension `D` has `|f⁻¹(1)| ≤ t · 2 ^ ((1 - 1 / k + ε) N + C D)`. -/
private theorem IsSigmaThree.card_filter_le_length_mul (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : BitString N → Bool) (D : ℕ) (Fs : List (CNF (Fin N))),
      IsSigmaThree k f Fs → ¬ ContainsSubcube {x | f x = true} D →
      (#{x | f x = true} : ℝ) ≤ Fs.length * 2 ^ ((1 - 1 / (k : ℝ) + ε) * N + C * D) := by
  obtain ⟨C, hC, hA⟩ := CNF.card_filter_eval_le_of_not_containsSubcube k hk hε
  refine ⟨C, hC, fun N f D Fs hFs hfree => ?_⟩
  set E := (1 - 1 / (k : ℝ) + ε) * N + C * D
  have hsub : ({x | f x = true} : Finset (BitString N)) ⊆
      Fs.toFinset.biUnion fun F => {x | F.eval x = true} := fun x hx => by
    obtain ⟨F, hF, hFx⟩ := List.any_eq_true.mp ((hFs.2 x).symm.trans (mem_filter.mp hx).2)
    exact mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr hF, mem_filter.mpr ⟨mem_univ _, hFx⟩⟩
  calc (#{x | f x = true} : ℝ)
      ≤ ∑ F ∈ Fs.toFinset, (#{x | F.eval x = true} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _F ∈ Fs.toFinset, (2 : ℝ) ^ E := sum_le_sum fun F hF =>
        hA N F D (hFs.1 F (List.mem_toFinset.mp hF)) fun h => hfree (h.mono fun x hx =>
          (hFs.2 x).trans (List.any_eq_true.mpr ⟨F, List.mem_toFinset.mp hF, hx⟩))
    _ ≤ Fs.length * 2 ^ E := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le Fs

/-- **The finite bound for `Σ₃^k`**: for `k ≥ 1` and `ε > 0` there is `C ≥ 0` such that every `f`
whose true inputs contain no subcube of dimension `D` has
`|f⁻¹(1)| ≤ Σ₃^k(f) · 2 ^ ((1 - 1 / k + ε) N + C D)`. -/
theorem card_filter_le_sigmaThreeSize_mul (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : BitString N → Bool) (D : ℕ),
      ¬ ContainsSubcube {x | f x = true} D →
      (#{x | f x = true} : ℝ≥0∞) ≤
        (sigmaThreeSize k f : ℝ≥0∞) *
          ENNReal.ofReal (2 ^ ((1 - 1 / (k : ℝ) + ε) * N + C * D)) := by
  obtain ⟨C, hC, hbound⟩ := IsSigmaThree.card_filter_le_length_mul k hk hε
  refine ⟨C, hC, fun N f D hfree => ?_⟩
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize hk f
  rw [← hlen, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hbound N f D Fs hFs hfree)

/-- **Subcube dispersers need many formulas**: if the true inputs of `f n` eventually contain no
subcube of dimension `D n = o(n)` and number `2 ^ (n - o(n))`, then for every `k ≥ 1` and `ε > 0`,
`Σ₃^k(f n) ≥ 2 ^ ((1 / k - ε) n)` for all large `n`. -/
theorem eventually_two_rpow_le_sigmaThreeSize {f : (n : ℕ) → BitString n → Bool} {D : ℕ → ℕ}
    (hD : (fun n => (D n : ℝ)) =o[atTop] (fun n => (n : ℝ)))
    (hfree : ∀ᶠ n in atTop, ¬ ContainsSubcube {x | f n x = true} (D n))
    (hdense : (fun n : ℕ => (n : ℝ) * Real.log 2 - Real.log (#{x | f n x = true} : ℕ))
      =o[atTop] (fun n => (n : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((1 / (k : ℝ) - ε) * n)) ≤ (sigmaThreeSize k (f n) : ℝ≥0∞) := by
  obtain ⟨C, hC, hA⟩ := IsSigmaThree.card_filter_le_length_mul k hk (ε := ε / 3) (by positivity)
  set δ := min (ε / 3) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ n : ℕ in atTop, C * D n ≤ ε / 3 * n := by
    filter_upwards [hD.bound (show 0 < ε / (3 * (C + 1)) by positivity)] with n hn
    simp only [Real.norm_natCast] at hn
    have : C * (ε / (3 * (C + 1)) * n) ≤ ε / 3 * n := by
      rw [show C * (ε / (3 * (C + 1)) * n) = C / (C + 1) * (ε / 3 * n) by field_simp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    linarith [mul_le_mul_of_nonneg_left hn hC]
  have h2 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.log 2 - Real.log (#{x | f n x = true} : ℕ) ≤ δ * Real.log 2 * n := by
    filter_upwards [hdense.bound (mul_pos hδ0 hlog2)] with n hn
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn)
  filter_upwards [h1, h2, hfree, eventually_ge_atTop 1] with n h1 h2 hfree hn
  set s := #{x | f n x = true}
  have hlogs : (1 - δ) * n * Real.log 2 ≤ Real.log s := by
    linarith [show (1 - δ) * (n : ℝ) * Real.log 2 = n * Real.log 2 - δ * Real.log 2 * n by ring]
  have hspos : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, Real.log_zero] at hlogs
    have h1δ : 0 < 1 - δ := by linarith [min_le_right (ε / 3) (1 / 2)]
    linarith [mul_pos (mul_pos h1δ (Nat.cast_pos.2 (by omega : 0 < n))) hlog2])
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize hk (f n)
  have hbound := hA n (f n) (D n) Fs hFs hfree
  have hsig : (0 : ℝ) < Fs.length := pos_of_mul_pos_left (hspos.trans_le hbound) (by positivity)
  have hδn : δ * (n : ℝ) ≤ ε / 3 * n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
  rw [← hlen, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by real_log [hlogs, hbound, h1, hδn])

/-- **Dually for `Π₃^k`**: if the false inputs of `f n` eventually contain no subcube of dimension
`o(n)` and number `2 ^ (n - o(n))`, then `Π₃^k(f n) ≥ 2 ^ ((1 / k - ε) n)` for all large `n`. -/
theorem eventually_two_rpow_le_piThreeSize {f : (n : ℕ) → BitString n → Bool} {D : ℕ → ℕ}
    (hD : (fun n => (D n : ℝ)) =o[atTop] (fun n => (n : ℝ)))
    (hfree : ∀ᶠ n in atTop, ¬ ContainsSubcube {x | f n x = false} (D n))
    (hdense : (fun n : ℕ => (n : ℝ) * Real.log 2 - Real.log (#{x | f n x = false} : ℕ))
      =o[atTop] (fun n => (n : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((1 / (k : ℝ) - ε) * n)) ≤ (piThreeSize k (f n) : ℝ≥0∞) := by
  simpa only [piThreeSize_eq_sigmaThreeSize_not] using
    eventually_two_rpow_le_sigmaThreeSize (f := fun n x => !f n x) hD
      (by simpa only [Bool.not_eq_true'] using hfree)
      (by simpa only [Bool.not_eq_true'] using hdense) hk hε

end Cslib.Logic.PL
