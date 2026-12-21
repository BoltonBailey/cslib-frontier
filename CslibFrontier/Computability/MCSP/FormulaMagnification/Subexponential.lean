/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.FormulaMagnification
public import CslibFrontier.Foundations.Data.Nat.Subexponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.RealLog

/-!
# Formula magnification with subexponential parameters

Oliveira and Santhanam's Theorem 17(iii) [OliveiraSanthanam2018, Section 3.1, p. 15]
magnifies an `N ^ (1 + ε)` formula lower bound for approximate MCSP, with circuit-size threshold
`s(n) = 2 ^ o(n)` and inverse approximation error `1 / δ(n) = 2 ^ o(n)`, to a superpolynomial
formula lower bound for an NP language. This module supplies the asymptotic step after the
finite, explicit reduction in `FormulaMagnification`.

The encoded query length `approxMCSPQueryEncLength n (s n) (k n)` is subexponentially bounded
whenever `s` and `k` are. Consequently, polynomial-size formulas for `SuccinctMCSP` would give,
for every positive integer `d` and all sufficiently large `n`, separating formulas of leaf size
at most `2 ^ (n + n / d)`. Arbitrarily large input lengths with a lower bound exceeding this
quantity therefore imply `NP ⊄ FormulaPolyOn SuccinctMCSP.enc`.

Here `N = 2 ^ n`, and integer division makes `2 ^ (n + n / d)` differ from `N ^ (1 + 1 / d)`
by a factor smaller than two. Positive integers `d` give arbitrarily small positive excess
exponents. The `rpow` corollaries give the source's real-exponent bound `N ^ (1 + ε)` directly,
for every real `ε > 0`. The inverse-error parameter is the integer `k`, representing `δ = 1 / k`,
and the approximate-MCSP no-set uses the existing non-strict agreement bound. The circuit thresholds
may differ (`s₁ ≤ s₂`); taking them equal recovers the source's single threshold. No
constructibility assumptions on the parameter schedules are needed here: the NP conclusion
uses the single, unrestricted language `SuccinctMCSP`, whose instances carry their thresholds
and samples explicitly.

## Main results

* `Cslib.Circuits.Boolean.subexponentiallyBounded_ofFunctionEncLength`,
  `Cslib.Circuits.Boolean.subexponentiallyBounded_approxMCSPQueryEncLength`: the encoded length of
  a `SuccinctMCSP` query, and in particular the query length of the magnification reduction,
  remains subexponential.
* `Cslib.Circuits.Boolean.eventually_exists_formula_separating_approxMCSP_of_mem_FormulaPolyOn`:
  polynomial-size formulas for `SuccinctMCSP` yield the eventual `2 ^ (n + n / d)` upper bound.
* `Cslib.Circuits.Boolean.not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_subexp_hard`,
  `Cslib.Circuits.Boolean.not_NP_subset_FormulaPolyOn_of_approxMCSP_subexp_hard`: the
  subexponential-parameter consequence of Theorem 17(iii).
* `Circuits.Boolean.eventually_exists_formula_separating_approxMCSP_rpow_of_mem_FormulaPolyOn`,
  `Cslib.Circuits.Boolean.not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_rpow_hard`,
  `Cslib.Circuits.Boolean.not_NP_subset_FormulaPolyOn_of_approxMCSP_rpow_hard`: the forward bound
  and hardness consequences with the source's real exponent `N ^ (1 + ε)`.

## References

* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter

/-- The encoded length `SuccinctMCSP.ofFunctionEncLength n (q n) (s n)` of a `SuccinctMCSP`
query is subexponential when both its number of samples `q` and its circuit-size threshold `s`
are subexponential. -/
theorem subexponentiallyBounded_ofFunctionEncLength {q s : ℕ → ℕ}
    (hq : SubexponentiallyBounded q) (hs : SubexponentiallyBounded s) :
    SubexponentiallyBounded (fun n => SuccinctMCSP.ofFunctionEncLength n (q n) (s n)) := by
  exact ((((SubexponentiallyBounded.const 4).mul .id).add (.const 3)).add
    (hq.mul (((SubexponentiallyBounded.const 8).mul .id).add (.const 10)))).add hs

/-- The encoded query length in the approximate-MCSP formula reduction is subexponential
when both the circuit-size threshold and the inverse-error parameter are subexponential. -/
theorem subexponentiallyBounded_approxMCSPQueryEncLength {s k : ℕ → ℕ}
    (hs : SubexponentiallyBounded s) (hk : SubexponentiallyBounded k) :
    SubexponentiallyBounded (fun n => approxMCSPQueryEncLength n (s n) (k n)) :=
  subexponentiallyBounded_ofFunctionEncLength
    (hk.mul ((subexponentiallyBounded_computableFunctionsLogBound hs).add (.const 2))) hs

/-- **Forward form of Oliveira–Santhanam Theorem 17(iii)**
[OliveiraSanthanam2018, Section 3.1, Lemma 16 and Theorem 17(iii), pp. 14–15].
If the circuit-size threshold `s₂` and inverse-error parameter `k` are subexponential, then
polynomial-size formulas for `SuccinctMCSP` yield approximate-MCSP separating formulas of leaf
size at most `2 ^ (n + n / d)` for every positive integer `d` and all sufficiently large `n`. -/
theorem eventually_exists_formula_separating_approxMCSP_of_mem_FormulaPolyOn
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    (hmem : SuccinctMCSP ∈ FormulaPolyOn SuccinctMCSP.enc) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n in atTop, ∃ F : Formula signature (2 ^ n),
      F.leafSize ≤ 2 ^ (n + n / d) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) := by
  obtain ⟨c, hc⟩ := mem_FormulaPolyOn_iff_exists_mem_FormulaSIZEOn.mp hmem
  have hsubexp := (SubexponentiallyBounded.const 2).mul
    ((SubexponentiallyBounded.const c).mul
      (((subexponentiallyBounded_approxMCSPQueryEncLength hs₂_subexp hk_subexp).add
        (.const 1)).pow c))
  filter_upwards [hsubexp.eventually_le_two_pow_div d hd] with n hn
  obtain ⟨F, hF, hyes, hno⟩ :=
    exists_formula_separating_approxMCSP_of_mem_FormulaSIZEOn (k := k) hs
      (fun _ _ hm => by gcongr) hc n
  exact ⟨F, by
    rw [pow_add]
    nlinarith [Nat.one_le_two_pow (n := n), Nat.mul_le_mul_left (2 ^ n) hn], hyes, hno⟩

private theorem not_of_eventually_exists_le {α : Type*} [LinearOrder α] {B : ℕ → α}
    {P : ∀ n, Formula signature (2 ^ n) → Prop} {size : ∀ n, Formula signature (2 ^ n) → α}
    (hev : ∀ᶠ n in atTop, ∃ F, size n F ≤ B n ∧ P n F)
    (hhard : ∀ N, ∃ n ≥ N, ∀ F, P n F → B n < size n F) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hhardn⟩ := hhard N
  obtain ⟨F, hF, hP⟩ := hN n hn
  exact (hhardn F hP).not_ge hF

/-- **Oliveira–Santhanam Theorem 17(iii), for `SuccinctMCSP`**
[OliveiraSanthanam2018, Section 3.1, Theorem 17(iii), p. 15].
For subexponential circuit-size and inverse-error parameters, a formula lower bound exceeding
`2 ^ (n + n / d)` at arbitrarily large lengths, for some positive `d`, implies that
`SuccinctMCSP` has no polynomial-size De Morgan formulas under its existing encoding. -/
theorem not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_subexp_hard
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    {d : ℕ} (hd : 0 < d)
    (hhard : ∀ N : ℕ, ∃ n ≥ N, ∀ F : Formula signature (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) →
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) →
      2 ^ (n + n / d) < F.leafSize) :
    SuccinctMCSP ∉ FormulaPolyOn SuccinctMCSP.enc := fun hmem =>
  not_of_eventually_exists_le
    (eventually_exists_formula_separating_approxMCSP_of_mem_FormulaPolyOn
      hs hs₂_subexp hk_subexp hmem d hd)
    fun N => let ⟨n, hn, h⟩ := hhard N; ⟨n, hn, fun F ⟨h1, h2⟩ => h F h1 h2⟩

/-- **Oliveira–Santhanam Theorem 17(iii): `NP ⊄ Formula[poly]`**
[OliveiraSanthanam2018, Section 3.1, Theorem 17(iii), p. 15].
The subexponential-parameter approximate-MCSP lower bound rules out containment of NP in
polynomial-size De Morgan formulas, with `SuccinctMCSP` supplying the NP witness. -/
theorem not_NP_subset_FormulaPolyOn_of_approxMCSP_subexp_hard
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    {d : ℕ} (hd : 0 < d)
    (hhard : ∀ N : ℕ, ∃ n ≥ N, ∀ F : Formula signature (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) →
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) →
      2 ^ (n + n / d) < F.leafSize) :
    ¬ (Complexity.NP SuccinctMCSP.enc ⊆ FormulaPolyOn SuccinctMCSP.enc) :=
  fun hsub => not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_subexp_hard
    hs hs₂_subexp hk_subexp hd hhard (hsub SuccinctMCSP.mem_NP)

/-- **Real-exponent forward form of Oliveira–Santhanam Theorem 17(iii)**
[OliveiraSanthanam2018, Section 3.1, Theorem 17(iii), p. 15].
Under subexponential circuit-size and inverse-error parameters, polynomial-size formulas for
`SuccinctMCSP` give approximate-MCSP separators of leaf size at most `N ^ (1 + ε)` eventually,
for every real `ε > 0`, where `N = 2 ^ n`. -/
theorem eventually_exists_formula_separating_approxMCSP_rpow_of_mem_FormulaPolyOn
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    (hmem : SuccinctMCSP ∈ FormulaPolyOn SuccinctMCSP.enc) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ F : Formula signature (2 ^ n),
      (F.leafSize : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (1 + ε) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) := by
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_exists_formula_separating_approxMCSP_of_mem_FormulaPolyOn
    hs hs₂_subexp hk_subexp hmem (d + 1) (Nat.succ_pos d)] with n ⟨F, hF, hyes, hno⟩
  have hdiv : ((n / (d + 1) : ℕ) : ℝ) ≤ (n : ℝ) * ε :=
    Nat.cast_div_le.trans <| by
      simpa only [div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg n)
  refine ⟨F, (Nat.cast_le.mpr hF).trans ?_, hyes, hno⟩
  push_cast
  real_log [hdiv]

/-- **Oliveira–Santhanam Theorem 17(iii), with a real excess exponent**
[OliveiraSanthanam2018, Section 3.1, Theorem 17(iii), p. 15].
For subexponential circuit-size and inverse-error parameters, approximate-MCSP formula lower
bounds exceeding `N ^ (1 + ε)` at arbitrarily large lengths, with a fixed real `ε > 0`, imply
that `SuccinctMCSP` has no polynomial-size De Morgan formulas. -/
theorem not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_rpow_hard
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    {ε : ℝ} (hε : 0 < ε)
    (hhard : ∀ N : ℕ, ∃ n ≥ N, ∀ F : Formula signature (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) →
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) →
      ((2 ^ n : ℕ) : ℝ) ^ (1 + ε) < (F.leafSize : ℝ)) :
    SuccinctMCSP ∉ FormulaPolyOn SuccinctMCSP.enc := fun hmem =>
  not_of_eventually_exists_le
    (eventually_exists_formula_separating_approxMCSP_rpow_of_mem_FormulaPolyOn
      hs hs₂_subexp hk_subexp hmem hε)
    fun N => let ⟨n, hn, h⟩ := hhard N; ⟨n, hn, fun F ⟨h1, h2⟩ => h F h1 h2⟩

/-- **Oliveira–Santhanam Theorem 17(iii): `N ^ (1 + ε)` hardness implies
`NP ⊄ Formula[poly]`**, with real `ε > 0`
[OliveiraSanthanam2018, Section 3.1, Theorem 17(iii), p. 15]. -/
theorem not_NP_subset_FormulaPolyOn_of_approxMCSP_rpow_hard
    {s₁ s₂ k : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n)
    (hs₂_subexp : SubexponentiallyBounded s₂) (hk_subexp : SubexponentiallyBounded k)
    {ε : ℝ} (hε : 0 < ε)
    (hhard : ∀ N : ℕ, ∃ n ≥ N, ∀ F : Formula signature (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet s₁ →
        F.eval interpretation T = true) →
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ ApproxMCSP.noSet s₂ k →
        F.eval interpretation T = false) →
      ((2 ^ n : ℕ) : ℝ) ^ (1 + ε) < (F.leafSize : ℝ)) :
    ¬ (Complexity.NP SuccinctMCSP.enc ⊆ FormulaPolyOn SuccinctMCSP.enc) :=
  fun hsub => not_succinctMCSP_mem_FormulaPolyOn_of_approxMCSP_rpow_hard
    hs hs₂_subexp hk_subexp hε hhard (hsub SuccinctMCSP.mem_NP)

end Cslib.Circuits.Boolean
