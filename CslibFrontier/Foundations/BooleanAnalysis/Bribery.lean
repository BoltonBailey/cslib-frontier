/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Resilience
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Bribing monotone elections

A monotone Boolean function `f` on `n` voters is an election scheme. Read as signs, its mean is the
bias of the election, and bribing a set `J` of voters to vote `false` (the sign `1`) replaces `f` by
`x ↦ f(J.piecewise (fun _ => false) x)`, which the book writes `f_{J̄|(1,…,1)}` (its
Definition 3.18, with the complement `J̄` free). Fixing one voter `i` to `false` moves
the mean of any function by its Fourier coefficient on `{i}` (`BitString.expect_update_false`),
which for a monotone function is the influence `Infᵢ[f]`, and the variance of a function with values
`±1` and mean `μ` is `1 - μ²` (`BitString.expect_sub_expect_sq_signVal`). Bribing voters of maximum
influence one at a time, the Kahn–Kalai–Linial theorem shows that `O(n / log n)` voters suffice to
push a mean of at least `-a` up to at least `a`, for any constant `0 ≤ a < 1`
(`BitString.exists_card_le_and_le_expect_signVal_piecewise_false`), and symmetrically for bribes to
vote `true` (`BitString.exists_card_le_and_expect_signVal_piecewise_true_le`)
[O'Donnell, Proposition 9.27][ODonnell2014]. The book takes `a = .99`. Each bribe of a voter of
maximum influence raises the mean `m` by at least `(1 - m²) log n / (4 n)`
(`BitString.exists_add_le_expect_signVal_piecewise_insert`). Tracking `1 + m` while `m < 0` and
`1 - m` once `m ≥ 0`, which grow and shrink geometrically, `O(log (2 / (ε δ)) n / log n)` bribes
make the mean at least `1 - ε` for a function of variance at least `δ`
(`BitString.exists_card_le_and_one_sub_le_expect_signVal_piecewise_false`)
[O'Donnell, Exercise 9.27(a)][ODonnell2014]. The book asks for `0 < ε < 1 / 2` and
`O(log (1 / (ε δ)) n / log n)` bribes; the bounds here are explicit, hold for `0 < ε ≤ 1`, use
`log (2 / (ε δ))` so that they stay true up to `ε = δ = 1`, and need `n ≥ 2` so that `log n > 0`.

Joining a coalition that forces `false` and one that forces `true` gives a coalition of
`O(log (2 / (ε δ)) n / log n)` voters whose coalitional influence (`BitString.coalitionInfluence`,
see `BitString.coalitionInfluenceToward`) is at least `1 - ε`
(`BitString.exists_card_le_and_one_sub_le_coalitionInfluence`)
[O'Donnell, Exercise 9.27(b)][ODonnell2014].

## Main results

* `Cslib.BitString.exists_add_le_expect_signVal_piecewise_insert`: one bribe.
* `Cslib.BitString.exists_card_le_and_le_expect_signVal_piecewise_false`,
  `Cslib.BitString.exists_card_le_and_expect_signVal_piecewise_true_le`: Proposition 9.27.
* `Cslib.BitString.exists_card_le_and_one_sub_le_expect_signVal_piecewise_false`,
  `Cslib.BitString.exists_card_le_and_expect_signVal_piecewise_true_le_sub_one`: Exercise 9.27(a).
* `Cslib.BitString.exists_card_le_and_one_sub_le_coalitionInfluence`: Exercise 9.27(b).

## Usage

Open `Cslib.BitString` and write `n` for `Fintype.card ι`. An election is a function
`f : (ι → Bool) → Bool` that is `Monotone` for Mathlib's coordinatewise order with
`false < true`, read as signs through `fun x => signVal (f x)` (`signVal true = -1`); the book's
vote `1` is `false`. Bribing `J` to vote `false` is `fun x => f (J.piecewise (fun _ => false) x)`.
Every theorem takes `hf : Monotone f`, and all but the one-bribe step take
`hn : 2 ≤ Fintype.card ι`.

* Proposition 9.27: for `0 ≤ a < 1` and `-a ≤ 𝔼 x, signVal (f x)`,
  `Cslib.BitString.exists_card_le_and_le_expect_signVal_piecewise_false` gives `J` with
  `#J ≤ 8 a n / ((1 - a²) log n) + 1` after which the mean is at least `a`; the book's case is
  `a = .99`. `Cslib.BitString.exists_card_le_and_expect_signVal_piecewise_true_le` bribes toward
  `true`.
* The step `Cslib.BitString.exists_add_le_expect_signVal_piecewise_insert` raises a mean `m` by
  `(1 - m²) log n / (4 n)`. The constant `1/4` is that of the Kahn–Kalai–Linial theorem
  `Cslib.BitString.exists_expect_sub_expect_sq_mul_log_card_div_le_influence` in
  `CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial`, and fixing one voter moves the mean
  by its coefficient on `{i}` (`Cslib.BitString.expect_update_false` in
  `CslibFrontier.Foundations.BooleanAnalysis.Decomposition`).
* Exercise 9.27(a): with `0 < δ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2` and
  `0 < ε ≤ 1`, `Cslib.BitString.exists_card_le_and_one_sub_le_expect_signVal_piecewise_false` and
  `Cslib.BitString.exists_card_le_and_expect_signVal_piecewise_true_le_sub_one` reach mean
  `1 - ε` or `ε - 1` with at most `8 n log (2 / (ε δ)) / log n + 2` bribes.
* Exercise 9.27(b): `Cslib.BitString.exists_card_le_and_one_sub_le_coalitionInfluence` joins the
  two bribed sets into a coalition of at most `16 n log (2 / (ε δ)) / log n + 4` voters whose
  `coalitionInfluence (Probability.PMF.uniformOfFintype (ι → Bool)) J f` (from
  `CslibFrontier.Probability.Resilience`) is at least `1 - ε`. The directed influences it adds up
  are in `CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Duality -/

omit [Fintype ι] [DecidableEq ι] in
/-- The dual `x ↦ ¬f(¬x)` of a monotone function is monotone. -/
private theorem monotone_dual {f : (ι → Bool) → Bool} (hf : Monotone f) :
    Monotone fun x : ι → Bool => !f fun j => !x j :=
  fun _ _ hxy => compl_le_compl (hf fun j => compl_le_compl (hxy j))

/-- Bribing `J` to vote `false` in the dual has the opposite mean of bribing `J` to vote `true` in
`f`. -/
private theorem expect_dual_piecewise_false (f : (ι → Bool) → Bool) (J : Finset ι) :
    𝔼 x, signVal (!f fun j => !(J.piecewise (fun _ => false) x) j) =
      -𝔼 x, signVal (f (J.piecewise (fun _ => true) x)) := by
  have h (x : ι → Bool) : (fun j => !(J.piecewise (fun _ => false) x) j) =
      J.piecewise (fun _ => true) fun j => !x j :=
    funext fun j => by by_cases hj : j ∈ J <;> simp [piecewise, hj]
  simp only [h, signVal_not, expect_neg_distrib,
    Fintype.expect_comp_not (fun x => signVal (f (J.piecewise (fun _ => true) x)))]

/-- **One bribe**, from the proof of [O'Donnell, Proposition 9.27][ODonnell2014]: for monotone `f`
on `n` voters and any bribed set `J`, writing `m(J)` for the mean of `f` read as signs after `J`
votes `false`, some voter `i` has `m(J ∪ {i}) ≥ m(J) + (1 - m(J)²) log n / (4 n)`. Fixing `i`
raises the mean by the influence of `i`, and the Kahn–Kalai–Linial theorem gives a voter of
influence at least the variance `1 - m(J)²` times `log n / (4 n)`. -/
theorem exists_add_le_expect_signVal_piecewise_insert [Nonempty ι] {f : (ι → Bool) → Bool}
    (hf : Monotone f) (J : Finset ι) :
    ∃ i, (𝔼 x, signVal (f (J.piecewise (fun _ => false) x))) +
        (1 - (𝔼 x, signVal (f (J.piecewise (fun _ => false) x))) ^ 2) *
          log (Fintype.card ι) / (4 * Fintype.card ι) ≤
      𝔼 x, signVal (f ((insert i J).piecewise (fun _ => false) x)) := by
  set g : (ι → Bool) → Bool := fun x => f (J.piecewise (fun _ => false) x)
  have hg : Monotone g := fun x y hxy => hf fun j => by
    by_cases hj : j ∈ J <;> simp [piecewise, hj, hxy j]
  obtain ⟨i, hi⟩ := exists_expect_sub_expect_sq_mul_log_card_div_le_influence g
  rw [expect_sub_expect_sq_signVal] at hi
  have hpw (x : ι → Bool) : (insert i J).piecewise (fun _ => false) x =
      J.piecewise (fun _ => false) (Function.update x i false) :=
    funext fun j => by by_cases hji : j = i <;> by_cases hj : j ∈ J <;> simp [piecewise, hji, hj]
  refine ⟨i, ?_⟩
  simp only [hpw]
  rw [expect_update_false (fun x => signVal (g x)) i,
    ← influence_eq_fourierCoeff_singleton_of_monotone hg]
  linarith

/-- Iterating single bribes `k` times maintains any scalar invariant `P k m` on the bribed mean `m`
that either stays true without bribing or advances whenever `m` increases by at least
`(1 - m²) log n / (4 n)`. -/
private theorem exists_card_le_of_bribe_step {f : (ι → Bool) → Bool} (hf : Monotone f)
    (hn : 2 ≤ Fintype.card ι) {P : ℕ → ℝ → Prop}
    (h0 : -1 ≤ 𝔼 x, signVal (f x) → 𝔼 x, signVal (f x) ≤ 1 → P 0 (𝔼 x, signVal (f x)))
    (hstep : ∀ k m, -1 ≤ m → m ≤ 1 → P k m →
      (∀ m', m + (1 - m ^ 2) * (log (Fintype.card ι) / (4 * Fintype.card ι)) ≤ m' →
        P (k + 1) m') ∨ P (k + 1) m) (k : ℕ) :
    ∃ J : Finset ι, #J ≤ k ∧ 𝔼 x, signVal (f (J.piecewise (fun _ => false) x)) ≤ 1 ∧
      P k (𝔼 x, signVal (f (J.piecewise (fun _ => false) x))) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hbound (J : Finset ι) : -1 ≤ 𝔼 x, signVal (f (J.piecewise (fun _ => false) x)) ∧
      𝔼 x, signVal (f (J.piecewise (fun _ => false) x)) ≤ 1 :=
    abs_le.1 (by simpa using abs_fourierCoeff_signVal_le_one _ ∅)
  induction k with
  | zero =>
    have hm0 : -1 ≤ 𝔼 x, signVal (f x) ∧ 𝔼 x, signVal (f x) ≤ 1 := by simpa using hbound ∅
    exact ⟨∅, by simp, by simpa using hm0.2, by simpa using h0 hm0.1 hm0.2⟩
  | succ k ih =>
    obtain ⟨J, hJ, hm2, hP⟩ := ih
    rcases hstep k _ (hbound J).1 hm2 hP with h | h
    · obtain ⟨i, hi⟩ := exists_add_le_expect_signVal_piecewise_insert hf J
      exact ⟨insert i J, (card_insert_le i J).trans (by omega), (hbound _).2,
        h _ (by simpa [mul_div_assoc] using hi)⟩
    · exact ⟨J, hJ.trans k.le_succ, hm2, h⟩

/-- **Bribing a monotone election** [O'Donnell, Proposition 9.27][ODonnell2014]: let `f` be
monotone on `n ≥ 2` voters, read as signs, with mean `𝔼 f ≥ -a` for some `0 ≤ a < 1`. Then some
set `J` of at most `8 a n / ((1 - a²) log n) + 1 = O(n / log n)` voters, when bribed to vote
`false` (the sign `1`), makes the mean at least `a`. Bribe a voter of maximum influence, one at a
time: while the mean lies in `[-a, a)` the variance is at least `1 - a²`, so each bribe raises the
mean by at least `(1 - a²) log n / (4 n)` (`exists_add_le_expect_signVal_piecewise_insert`). -/
theorem exists_card_le_and_le_expect_signVal_piecewise_false {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hn : 2 ≤ Fintype.card ι) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hμ : -a ≤ 𝔼 x, signVal (f x)) :
    ∃ J : Finset ι, (#J : ℝ) ≤ 8 * a * Fintype.card ι / ((1 - a ^ 2) * log (Fintype.card ι)) + 1 ∧
      a ≤ 𝔼 x, signVal (f (J.piecewise (fun _ => false) x)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hlog : 0 < log n := log_pos (Nat.one_lt_cast.2 hn)
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  set c := (1 - a ^ 2) * (log n / (4 * n))
  have hc : 0 < c := by positivity
  obtain ⟨J, hJ, -, hJm⟩ := exists_card_le_of_bribe_step hf hn
    (P := fun k m => a ≤ m ∨ -a + k * c ≤ m)
    (fun _ _ => Or.inr (by simpa using hμ)) (fun k m _ _ hP => by
      by_cases haJ : a ≤ m
      · exact Or.inr (Or.inl haJ)
      refine Or.inl fun m' hm' => Or.inr ?_
      have hlow := hP.resolve_left haJ
      have hmsq : m ^ 2 ≤ a ^ 2 := by nlinarith [show (0 : ℝ) ≤ k * c by positivity]
      have hci : c ≤ (1 - m ^ 2) * (log n / (4 * n)) :=
        show (1 - a ^ 2) * (log n / (4 * n)) ≤ _ by gcongr
      cast_linarith) ⌈2 * a / c⌉₊
  have hk : 2 * a ≤ ⌈2 * a / c⌉₊ * c := (div_le_iff₀ hc).1 (Nat.le_ceil _)
  refine ⟨J, ?_, hJm.elim id fun h => by linarith⟩
  have hceil : (#J : ℝ) ≤ 2 * a / c + 1 :=
    (Nat.cast_le.2 hJ).trans (Nat.ceil_lt_add_one (by positivity)).le
  exact hceil.trans_eq (by
    simp only [c]
    field_simp
    ring)

/-- **Bribing a monotone election the other way** [O'Donnell, Proposition 9.27][ODonnell2014]: if
`f` is monotone on `n ≥ 2` voters with mean `𝔼 f ≤ a` for some `0 ≤ a < 1`, then some set `J` of at
most `8 a n / ((1 - a²) log n) + 1` voters, when bribed to vote `true` (the sign `-1`), makes the
mean at most `-a`. This is `exists_card_le_and_le_expect_signVal_piecewise_false` for the dual
`x ↦ ¬f(¬x)`. -/
theorem exists_card_le_and_expect_signVal_piecewise_true_le {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hn : 2 ≤ Fintype.card ι) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hμ : 𝔼 x, signVal (f x) ≤ a) :
    ∃ J : Finset ι, (#J : ℝ) ≤ 8 * a * Fintype.card ι / ((1 - a ^ 2) * log (Fintype.card ι)) + 1 ∧
      𝔼 x, signVal (f (J.piecewise (fun _ => true) x)) ≤ -a := by
  obtain ⟨J, hJ, hJm⟩ := exists_card_le_and_le_expect_signVal_piecewise_false (monotone_dual hf)
    hn ha0 ha1 (by simpa [Fintype.expect_comp_not (fun x => signVal (f x))] using neg_le_neg hμ)
  exact ⟨J, hJ, by linarith [expect_dual_piecewise_false f J]⟩

/-- **Bribing a monotone election to near-unanimity** [O'Donnell, Exercise 9.27(a)][ODonnell2014]:
let `f` be monotone on `n ≥ 2` voters with variance at least `δ > 0`, read as signs, and let
`0 < ε ≤ 1`. Then some set `J` of at most `8 n log (2 / (ε δ)) / log n + 2` voters, when bribed to
vote `false`, makes the mean at least `1 - ε`. Write `c = log n / (4 n)` and `m` for the mean.
While `m < 0`, each bribe multiplies `1 + m` by at least `1 + c`, starting from
`1 + m ≥ δ / 2`; once `m ≥ 0`, each bribe multiplies `1 - m` by at most `1 - c`. -/
theorem exists_card_le_and_one_sub_le_expect_signVal_piecewise_false {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hn : 2 ≤ Fintype.card ι) {δ ε : ℝ} (hδ : 0 < δ)
    (hV : δ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ J : Finset ι,
      (#J : ℝ) ≤ 8 * Fintype.card ι * log (2 / (ε * δ)) / log (Fintype.card ι) + 2 ∧
        1 - ε ≤ 𝔼 x, signVal (f (J.piecewise (fun _ => false) x)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set c := log n / (4 * n)
  have hlog : 0 < log n := log_pos (Nat.one_lt_cast.2 hn)
  have hc : 0 < c := by positivity
  have hc8 : c ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 <| by
    linarith [log_le_sub_one_of_pos (show 0 < n / 2 by positivity),
      log_le_sub_one_of_pos two_pos, log_div (by positivity : n ≠ 0) two_ne_zero]
  rw [expect_sub_expect_sq_signVal] at hV
  have hδ1 : δ ≤ 1 := by nlinarith [sq_nonneg (𝔼 x, signVal (f x))]
  set k := ⌈log (4 / δ / (ε / 2)) / (3 / 2 * c)⌉₊
  obtain ⟨J, hJ, hmJ, hpos, hle⟩ := exists_card_le_of_bribe_step hf hn
    (P := fun k m => 0 < 1 + m ∧ (1 - m) / (1 + m) ≤ 4 / δ * (1 - 3 / 2 * c) ^ k)
    (fun hm01 hm02 => ⟨by nlinarith, (pow_zero (1 - 3 / 2 * c)).symm ▸ (mul_one (4 / δ)).symm ▸
      (div_le_div_iff₀ (by nlinarith) hδ).2 (by nlinarith)⟩)
    (fun _ m hm1 hm2 ⟨hpos, hle⟩ => Or.inl fun m' hm' => by
      have h1m := sub_nonneg.2 hm2
      have hden0 : 0 < 1 + (1 - m) * c := by nlinarith
      have hnum : 1 - m' ≤ (1 - m) * ((1 - 3 / 2 * c) * (1 + (1 - m) * c)) := by
        nlinarith [mul_nonneg h1m (mul_nonneg hc.le (show 0 ≤ 1 - 3 * (1 - m) * c by nlinarith))]
      have hrat := (div_le_div₀ (mul_nonneg h1m (mul_nonneg (by linarith) hden0.le))
        hnum (mul_pos hpos hden0) (by nlinarith : (1 + m) * (1 + (1 - m) * c) ≤ 1 + m')).trans_eq
        (by field_simp : _ = (1 - 3 / 2 * c) * ((1 - m) / (1 + m)))
      exact ⟨by nlinarith [mul_nonneg h1m hpos.le],
        hrat.trans <| (mul_le_mul_of_nonneg_left hle (by linarith)).trans_eq (by ring)⟩) k
  refine ⟨J, ?_, ?_⟩
  · have hlog3 : log (4 / δ / (ε / 2)) ≤ 3 * log (2 / (ε * δ)) := by real_log [hε1, hδ1]
    have hceil := (Nat.cast_le (α := ℝ).2 hJ).trans
      (Nat.ceil_lt_add_one (div_nonneg (log_nonneg (by real_log [hε1, hδ1])) (by positivity))).le
    have hbound : 3 * log (2 / (ε * δ)) / (3 / 2 * c) = 8 * n * log (2 / (ε * δ)) / log n := by
      simp only [c]
      field_simp
      ring
    linarith [div_le_div_of_nonneg_right hlog3 (by positivity : 0 ≤ 3 / 2 * c)]
  · have := (div_le_iff₀ hpos).1 <| hle.trans <|
      (mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp (by linarith) (mul_comm _ _).le)
        (by positivity)).trans <| Real.mul_exp_neg_le_of_log le_rfl (by positivity)
        (by positivity) (by positivity) (Nat.le_ceil _)
    nlinarith

/-- **Bribing a monotone election to near-unanimity the other way**
[O'Donnell, Exercise 9.27(a)][ODonnell2014]: under the hypotheses of
`exists_card_le_and_one_sub_le_expect_signVal_piecewise_false`, a set of at most
`8 n log (2 / (ε δ)) / log n + 2` voters bribed to vote `true` makes the mean at most `ε - 1`.
This is that theorem for the dual `x ↦ ¬f(¬x)`, which has the same variance. -/
theorem exists_card_le_and_expect_signVal_piecewise_true_le_sub_one {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hn : 2 ≤ Fintype.card ι) {δ ε : ℝ} (hδ : 0 < δ)
    (hV : δ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ J : Finset ι,
      (#J : ℝ) ≤ 8 * Fintype.card ι * log (2 / (ε * δ)) / log (Fintype.card ι) + 2 ∧
        𝔼 x, signVal (f (J.piecewise (fun _ => true) x)) ≤ ε - 1 := by
  have hV' : δ ≤ 𝔼 x : ι → Bool,
      (signVal (!f fun j => !x j) - 𝔼 y : ι → Bool, signVal (!f fun j => !y j)) ^ 2 := by
    have hmean : 𝔼 x : ι → Bool, signVal (!f fun j => !x j) = -𝔼 x, signVal (f x) := by
      simpa using expect_dual_piecewise_false f ∅
    rwa [expect_sub_expect_sq_signVal, hmean, neg_sq, ← expect_sub_expect_sq_signVal]
  obtain ⟨J, hJ, hJm⟩ :=
    exists_card_le_and_one_sub_le_expect_signVal_piecewise_false (monotone_dual hf) hn hδ hV' hε hε1
  exact ⟨J, hJ, by linarith [expect_dual_piecewise_false f J]⟩

/-- **A small coalition controls a monotone election** [O'Donnell, Exercise 9.27(b)]
[ODonnell2014]: if `f` is monotone on `n ≥ 2` voters with variance at least `δ > 0`, read as signs,
and `0 < ε ≤ 1`, then some coalition `J` of at most `16 n log (2 / (ε δ)) / log n + 4` voters has
coalitional influence at least `1 - ε`. It is the union of a coalition that can force `false` and
one that can force `true`, each with probability at least `1 - ε / 2`
(Exercises 9.25(c)–(d) and 9.27(a)). -/
theorem exists_card_le_and_one_sub_le_coalitionInfluence {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hn : 2 ≤ Fintype.card ι) {δ ε : ℝ} (hδ : 0 < δ)
    (hV : δ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ J : Finset ι,
      (#J : ℝ) ≤ 16 * Fintype.card ι * log (2 / (ε * δ)) / log (Fintype.card ι) + 4 ∧
        1 - ε ≤ coalitionInfluence (Probability.PMF.uniformOfFintype (ι → Bool)) J f := by
  obtain ⟨J₁, hJ₁, hm₁⟩ :=
    exists_card_le_and_one_sub_le_expect_signVal_piecewise_false hf hn hδ hV hε hε1
  obtain ⟨J₂, hJ₂, hm₂⟩ :=
    exists_card_le_and_expect_signVal_piecewise_true_le_sub_one hf hn hδ hV hε hε1
  refine ⟨J₁ ∪ J₂, ?_, ?_⟩
  · have h2 : 16 * (Fintype.card ι : ℝ) * log (2 / (ε * δ)) / log (Fintype.card ι) =
        2 * (8 * Fintype.card ι * log (2 / (ε * δ)) / log (Fintype.card ι)) := by ring
    cast_linarith [card_union_le J₁ J₂]
  rw [coalitionInfluence_eq_add]
  refine le_trans ?_ (add_le_add (coalitionInfluenceToward_mono true subset_union_right f)
    (coalitionInfluenceToward_mono false subset_union_left f))
  rw [coalitionInfluenceToward_eq_of_monotone hf, coalitionInfluenceToward_eq_of_monotone hf]
  have hbool (b c : Bool) : (if b = c then (1 : ℝ) else 0) = (1 + signVal c * signVal b) / 2 := by
    cases b <;> cases c <;> norm_num
  simp only [hbool, signVal_true, signVal_false, neg_one_mul, one_mul, ← expect_div,
    expect_add_distrib, expect_neg_distrib, Fintype.expect_const]
  linarith

end Cslib.BitString
