/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.AssignSL
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Frozen
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# PPSZ for satisfiable formulas

This file proves that PPSZ with w-implication (`Cslib.Complexity.PPSZ.round`), unmodified, finds a
satisfying assignment of every satisfiable k-CNF formula, `k ≥ 3`, with the probability that the
analysis of [Paturi, Pudlák, Saks, Zane][PaturiPudlakSaksZane2005] gives for uniquely satisfiable
formulas: at least `2^{-(1 - qbar k h) n}` for `w ≥ ∑ i < h, (k - 1) ^ i`
(`round_success_of_satisfiable`), and at least `2^{-(1 - μ_k / (k - 1) + ε) n}` in the `ε`-form
(`round_success_limit`). The theorem behind it is Hertli's theorem in the form of
[Scheder, Steinberger, Theorem 6 (p. 9:5)][SchederSteinberger2017]: if every frozen variable of
every restriction of `φ` is guessed with probability at most `p`, and `p ≥ p* = 1 - 1 / (2 ln 2)`,
then one round succeeds with probability at least `2^{-p n}` (`round_success_ge_of_guess_le`).

## The proof

The proof is Hertli's cost-function induction [Hertli, §3][Hertli2011], adapted to the
unmodified algorithm (original adaptation). [Hertli][Hertli2011] analyses a modified PPSZ that
sets every w-implied literal before choosing the next variable, and remarks that his approach
does not work for the original algorithm; here guesses of frozen variables are charged in each
step instead.

* **The success recursion** (`succSum_eq`). Fix the first `i` positions of the order. The sum
  `succSum`, over the satisfying extensions `α` of the partial assignment `τ` built so far and over
  the orders with this prefix, of `2^{-u}` (where `u` counts the guessed steps from position `i`
  on) splits by the variable `y` at position `i` and its value `b`: the step on `y` costs a factor
  `2^{-e}`, where `e = guessBit φ w τ y` is `1` if no value is w-implied on `y` and `0` otherwise.
  At `i = 0` the sum is `n!` times the success probability (`round_apply_eq`). This replaces
  [Hertli, Observation 9][Hertli2011] and is
  [Scheder, Steinberger, Observation 1][SchederSteinberger2017] unrolled one step.
* **The cost** (`cost`, `totalCost`), after [Hertli, Definition 14 (p. 7)][Hertli2011]: an
  assigned variable costs `0`, a liquid unassigned variable costs `p`, and a frozen one costs its
  guess probability averaged over the AssignSL distribution `assignProb`.
* **The cost decrease** (`sum_guessBit_add_totalCost_le`), the generalization of
  [Hertli, Theorem 17 and Lemmas 18, 19 (pp. 7, 9–10)][Hertli2011]: summed over the satisfying
  literals `l`, `e_l + c(τ[l])` is at most `s · c(τ) + (2 - 2p)(s - m)`, where `s` counts the
  satisfying literals and `m` the unassigned variables. For a frozen variable the inequality is
  proved in multiplied form (`sum_cost_update_add_le_of_frozen`, original), from Observation 13,
  Lemma 10, Lemma 11 and Lemma 16 of [Hertli][Hertli2011] (`card_satLits_mul_assignProb`,
  `guessProb_le_of_subset`, `sum_guessProb_sub`, `assignProb_le_assignProb_update`).
* **The induction** (`factorial_mul_le_succSum`), after [Hertli, Theorem 15 (pp. 7–8)][Hertli2011]:
  `succSum ≥ m! · 2^{-c(τ)}`, by the arithmetic–geometric mean inequality over the satisfying
  literals and `(2 - 2p)(s - m) ≤ s log₂ (s / m)`, which
  holds for `p ≥ p*` since `ln (s / m) ≥ 1 - m / s`.
* **The threshold**: `qbar k h ≤ qbar 3 h ≤ 2 - 2 ln 2 ≤ 1 / (2 ln 2)` for `k ≥ 3`
  (`one_sub_one_div_two_mul_log_two_le_one_sub_qbar`), so `p = 1 - qbar k h` clears `p*`; the guess
  bound for frozen variables is `guessProb_le_of_frozen`.

## Main definitions

* `Cslib.Complexity.PPSZ.cost`, `Cslib.Complexity.PPSZ.totalCost`: Hertli's cost.
* `Cslib.Complexity.PPSZ.succSum`: the success sum over the orders with a fixed prefix.

## Main results

* `Cslib.Complexity.PPSZ.sum_guessBit_add_totalCost_le`: the cost decrease.
* `Cslib.Complexity.PPSZ.factorial_mul_le_succSum`: Hertli's Theorem 15 for the unmodified
  algorithm.
* `Cslib.Complexity.PPSZ.round_success_ge_of_guess_le`: Hertli's theorem in the form of
  Scheder and Steinberger's Theorem 6.
* `Cslib.Complexity.PPSZ.round_success_of_satisfiable`: PPSZ for satisfiable k-CNF formulas,
  `k ≥ 3`, at a fixed depth.
* `Cslib.Complexity.PPSZ.round_success_of_satisfiable_three`: the depth-two bound
  `2^{-(39/70) n}` for satisfiable 3-CNF formulas.
* `Cslib.Complexity.PPSZ.round_success_limit`: the `ε`-form `2^{-(1 - μ_k / (k - 1) + ε) n}`.

## References

* [T. Hertli, *3-SAT faster and simpler*][Hertli2011]
* [D. Scheder, J. Steinberger, *PPSZ for general k-SAT*][SchederSteinberger2017]
* [R. Paturi, P. Pudlák, M. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
-/

@[expose] public section

namespace Cslib.Complexity.PPSZ

open Cslib.Logic.PL Function
open Finset hiding restrict
open Cslib.BitString.PartialAssignment (Agrees free mem_free free_update)
open Cslib.Complexity.PPZ (restrict prefixSet EqOnPrefix prefixSet_zero prefixSet_self
  card_prefixSet eqOnPrefix_swap_iff prefixSet_swap)

variable {n : ℕ} {φ : CNF (Fin n)} {w : ℕ} {p : ℝ}

/-- A partial assignment is the restriction of each of its extensions to its assigned
variables. -/
private theorem restrict_compl_free {τ : Fin n → Option Bool} {σ : Fin n → Bool}
    (h : Agrees τ σ) : restrict σ (free τ)ᶜ = τ := by
  funext y
  cases hy : τ y <;> simp [restrict, hy, h y]

/-! ### The cost -/

/-- `1` if no value is w-implied on `y` under `τ`, so that PPSZ guesses `y` at this step, and `0`
otherwise. -/
noncomputable def guessBit (φ : CNF (Fin n)) (w : ℕ) (τ : Fin n → Option Bool) (y : Fin n) : ℕ :=
  if implied φ w τ y = none then 1 else 0

open Classical in
/-- **Hertli's cost** of the variable `x` under the partial assignment `τ`, after
[Hertli, Definition 14 (p. 7)][Hertli2011]: `0` if `x` is assigned, `p` if `x` is unassigned and
not frozen, and, if `x` is frozen, its guess probability `guessProb` for the unmodified algorithm
with the assigned variables fixed, averaged over the output distribution `assignProb` of
AssignSL. Hertli uses the guess probability of his modified algorithm and takes `p = S_k`, the
guess bound of frozen variables; here `p` is a parameter. -/
noncomputable def cost (φ : CNF (Fin n)) (w : ℕ) (p : ℝ) (τ : Fin n → Option Bool) (x : Fin n) :
    ℝ :=
  if Frozen φ τ x then ∑ α, assignProb φ τ α * guessProb φ w (free τ)ᶜ α x
  else if τ x = none then p else 0

/-- **Hertli's cost** of a partial assignment [Hertli, Definition 14 (p. 7)][Hertli2011]: the sum
of the costs of the variables. -/
noncomputable def totalCost (φ : CNF (Fin n)) (w : ℕ) (p : ℝ) (τ : Fin n → Option Bool) : ℝ :=
  ∑ x, cost φ w p τ x

/-- The cost of a frozen variable. -/
theorem cost_of_frozen {τ : Fin n → Option Bool} {x : Fin n} (h : Frozen φ τ x) :
    cost φ w p τ x = ∑ α, assignProb φ τ α * guessProb φ w (free τ)ᶜ α x := by
  rw [cost, ite_eq_left h]

/-- The cost of an unassigned variable that is not frozen is `p`. -/
theorem cost_of_not_frozen {τ : Fin n → Option Bool} {x : Fin n} (h : ¬ Frozen φ τ x)
    (hx : τ x = none) : cost φ w p τ x = p := by
  rw [cost, ite_eq_right h, ite_eq_left hx]

/-- An assigned variable costs nothing. -/
theorem cost_of_ne_none {τ : Fin n → Option Bool} {x : Fin n} (hx : τ x ≠ none) :
    cost φ w p τ x = 0 := by
  rw [cost, ite_eq_right fun h => hx h.1, ite_eq_right hx]

/-- **The cost of a variable is at most `p`** if every frozen variable is guessed with probability
at most `p`: the cost of a frozen variable is an average of its guess probabilities. -/
theorem cost_le (hp : 0 ≤ p)
    (herr : ∀ (T : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin n), φ.eval σ = true →
      Frozen φ (restrict σ T) x → guessProb φ w T σ x ≤ p)
    {τ : Fin n → Option Bool} (hτ : ∃ σ, IsSatExtension φ τ σ) (x : Fin n) :
    cost φ w p τ x ≤ p := by
  by_cases hfr : Frozen φ τ x
  · rw [cost_of_frozen hfr, ← one_mul p, ← sum_assignProb hτ, sum_mul]
    refine sum_le_sum fun α _ => ?_
    by_cases hα : IsSatExtension φ τ α
    · have := assignProb_nonneg φ τ α
      gcongr
      exact herr _ α x hα.2 ((restrict_compl_free hα.1).symm ▸ hfr)
    · simp [assignProb_eq_zero hα]
  · by_cases hx : τ x = none <;> simp [cost, hfr, hx, hp]

/-! ### The cost decrease -/

/-- **The decrease for a frozen variable**, the generalization of
[Hertli, Lemma 19 (p. 9)][Hertli2011] in multiplied form (original). Let `x` be frozen under `τ`,
let `s` be the number of satisfying literals and `f = guessBit φ w τ x`. Summed over the
satisfying literals `l`, the costs of `x` under `τ[l]` are at most `s · c(τ, x) - f`. Hertli
assumes `f = 1` and divides by the output probabilities of AssignSL; here, for each output `α`,
with `P = R(τ)(α)`, `w_y = R(τ[y ↦ α y])(α)`, `u` the guess probability and `u_y` the one with
`y` also fixed, the inequality `∑_{y ≠ x} w_y u_y + P f ≤ s P u` follows from Observation 13
(`s P = ∑_y w_y`), Lemma 11 (`∑_{y ≠ x} (u - u_y) = f - u`), Lemma 10 (`u_y ≤ u`) and Lemma 16
(`P ≤ w_y`, also for `y = x`). -/
theorem sum_cost_update_add_le_of_frozen {τ : Fin n → Option Bool} {σ : Fin n → Bool}
    (hσ : IsSatExtension φ τ σ) {x : Fin n} (hfr : Frozen φ τ x) :
    ∑ l ∈ satLits φ τ, cost φ w p (update τ l.1 (some l.2)) x + (guessBit φ w τ x : ℝ) ≤
      (satLits φ τ).card * cost φ w p τ x := by
  have hxW : x ∈ free τ := mem_free.2 hfr.1
  rw [← sum_filter_of_ne (p := fun l : Fin n × Bool => l.1 ≠ x) fun l _ hl h =>
      hl (cost_of_ne_none (by simp [h])),
    sum_congr rfl fun l hl => by
      rw [cost_of_frozen (hfr.update (Ne.symm (mem_filter.1 hl).2)
        (mem_satLits.1 (mem_filter.1 hl).1).1 l.2), free_update, compl_erase],
    sum_comm, ← one_mul (guessBit φ w τ x : ℝ), ← sum_assignProb ⟨σ, hσ⟩, sum_mul,
    ← sum_add_distrib, cost_of_frozen hfr, mul_sum]
  refine sum_le_sum fun α _ => ?_
  by_cases hα : IsSatExtension φ τ α
  · rw [← sum_filter_of_ne (p := fun l : Fin n × Bool => l.2 = α l.1) fun l hl h0 =>
        ((isSatExtension_update_iff (mem_satLits.1 (mem_filter.1 hl).1).1).1
          (isSatExtension_of_assignProb_ne_zero (left_ne_zero_of_mul h0))).2.symm,
      show ((satLits φ τ).filter (·.1 ≠ x)).filter (fun l => l.2 = α l.1) =
          ((free τ).erase x).image fun y => (y, α y) by
        ext ⟨y, b⟩
        simp only [mem_filter, mem_satLits, mem_image, mem_erase, mem_free, Prod.mk.injEq]
        exact ⟨fun ⟨⟨⟨hy, _⟩, hne⟩, hb⟩ => ⟨y, ⟨hne, hy⟩, rfl, hb.symm⟩,
          fun ⟨_, ⟨hne, hy⟩, h1, h2⟩ => ⟨⟨⟨h1 ▸ hy, α, hα, h1 ▸ h2⟩, h1 ▸ hne⟩, by rw [← h2, h1]⟩⟩,
      sum_image fun _ _ _ _ h => congrArg Prod.fst h,
      ← mul_assoc, card_satLits_mul_assignProb, ← add_sum_erase _ _ hxW, add_mul]
    set P := assignProb φ τ α
    set u := guessProb φ w (free τ)ᶜ α x
    set g := fun y => guessProb φ w (insert y (free τ)ᶜ) α x
    set q := fun y => assignProb φ (update τ y (some (α y))) α
    have h11 : ∑ y ∈ (free τ).erase x, (u - g y) = (guessBit φ w τ x : ℝ) - u := by
      simpa only [compl_compl, restrict_compl_free hα.1, guessBit,
        implied_eq_none_iff hα.2 hα.1, ite_not, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        sum_guessProb_sub (φ := φ) (w := w) (σ := α) (notMem_compl.2 hxW)
    have hle : ∑ y ∈ (free τ).erase x, P * (u - g y) ≤ ∑ y ∈ (free τ).erase x, q y * (u - g y) := by
      gcongr with y
      · exact sub_nonneg.2 (guessProb_le_of_subset (subset_insert y _))
      · exact assignProb_le_assignProb_update φ τ α y
    rw [← mul_sum, h11] at hle
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    nlinarith [assignProb_le_assignProb_update φ τ α x,
      guessProb_nonneg (φ := φ) (w := w) (T := (free τ)ᶜ) (σ := α) (x := x)]
  · rw [assignProb_eq_zero hα, sum_eq_zero fun l hl => by
      rw [assignProb_eq_zero fun h =>
        hα ((isSatExtension_update_iff (mem_satLits.1 (mem_filter.1 hl).1).1).1 h).1, zero_mul]]
    simp

/-- **The cost decrease**, the generalization of [Hertli, Theorem 17 (p. 7)][Hertli2011] to the
unmodified algorithm (original). If `τ` has a satisfying extension and every frozen variable is
guessed with probability at most `p ≥ 0`, then summed over the `s` satisfying literals `l`,
`e_l + c(τ[l])` is at most `s · c(τ) + (2 - 2p)(s - m)`, where `e_l = guessBit φ w τ l.1` and `m`
is the number of unassigned variables. A liquid variable contributes `2 + (s - 2) p`
([Hertli, Lemma 18 (p. 9)][Hertli2011]), a frozen one at most `s · c(τ, x)`
(`sum_cost_update_add_le_of_frozen`), and `s - m` is the number of liquid variables. -/
theorem sum_guessBit_add_totalCost_le (hp : 0 ≤ p)
    (herr : ∀ (T : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin n), φ.eval σ = true →
      Frozen φ (restrict σ T) x → guessProb φ w T σ x ≤ p)
    {τ : Fin n → Option Bool} (hτ : ∃ σ, IsSatExtension φ τ σ) :
    ∑ l ∈ satLits φ τ, ((guessBit φ w τ l.1 : ℝ) + totalCost φ w p (update τ l.1 (some l.2))) ≤
      (satLits φ τ).card * totalCost φ w p τ +
        (2 - 2 * p) * ((satLits φ τ).card - (free τ).card) := by
  obtain ⟨σ, hσ⟩ := hτ
  have h2 : ((satLits φ τ).card : ℝ) - (free τ).card =
      ∑ x, ((#((satLits φ τ).filter (·.1 = x)) : ℝ) - if τ x = none then 1 else 0) := by
    simp [sum_sub_distrib, free, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _]
  rw [sum_add_distrib, ← sum_fiberwise' (satLits φ τ) Prod.fst fun x => (guessBit φ w τ x : ℝ)]
  simp only [sum_const, nsmul_eq_mul, totalCost]
  rw [sum_comm, ← sum_add_distrib, mul_sum, h2, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hxn : τ x = none
  · by_cases hfr : Frozen φ τ x
    · have hfib : (satLits φ τ).filter (·.1 = x) = {(x, σ x)} := Finset.ext fun ⟨_, _⟩ => by
        simp only [mem_filter, mem_satLits, mem_singleton, Prod.mk.injEq]
        grind [satLit_iff_of_frozen hσ hfr]
      simpa [hfib, hxn, add_comm] using sum_cost_update_add_le_of_frozen (w := w) (p := p) hσ hfr
    · obtain ⟨σ₁, σ₂, h₁, h₂, h12⟩ := exists_ne_of_not_frozen hxn hfr
      have hfib : (satLits φ τ).filter (·.1 = x) = {(x, true), (x, false)} :=
        Finset.ext fun ⟨_, b⟩ => by
          simp only [mem_filter, mem_satLits, SatLit, mem_insert, mem_singleton, Prod.mk.injEq,
            ← and_or_left]
          exact ⟨fun h => ⟨h.2, by grind⟩, fun ⟨h, _⟩ => ⟨⟨h ▸ hxn,
            if hb : σ₁ x = b then ⟨σ₁, h₁, h ▸ hb⟩ else ⟨σ₂, h₂, by grind⟩⟩, h⟩⟩
      have hgb : guessBit φ w τ x = 1 :=
        ite_eq_left ((implied_eq_none_iff h₁.2 h₁.1).2 fun hI => h12 (hI.eq h₂.2 h₂.1).symm)
      have hsum : ∑ l ∈ satLits φ τ, cost φ w p (update τ l.1 (some l.2)) x ≤
          ∑ l ∈ satLits φ τ, if l.1 = x then 0 else p := by
        gcongr with l hl
        split_ifs with hlx
        · rw [cost_of_ne_none (by simp [hlx])]
        · exact cost_le hp herr (mem_satLits.1 hl).update_isSatExtension x
      simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul] at hsum
      have hpart := card_filter_add_card_filter_not (s := satLits φ τ)
        (fun l : Fin n × Bool => l.1 = x)
      rw [← hpart, hfib, card_pair (by simp), hgb, ite_eq_left hxn, cost_of_not_frozen hfr hxn]
      cast_nlinarith
  · have hfib : (satLits φ τ).filter (·.1 = x) = ∅ :=
      filter_eq_empty_iff.2 fun _ hl hlx => hxn (hlx ▸ (mem_satLits.1 hl).1)
    rw [hfib, sum_eq_zero fun _ hl => cost_of_ne_none
      (by rwa [update_of_ne fun h : x = _ => hxn (h ▸ (mem_satLits.1 hl).1)])]
    simp [hxn, cost_of_ne_none hxn]

/-! ### The success recursion -/

/-- The number of steps from position `i` on at which the run in the order `π` that agrees with
`α` guesses: no value is w-implied on the variable at that position. These are the unforced steps
(`unforcedCount`, that is `Cslib.Complexity.PPZ.unforcedCountWith` with the oracle `implied φ w`)
from position `i` on (`guessCount_add_unforcedCount`). -/
noncomputable def guessCount (φ : CNF (Fin n)) (w : ℕ) (α : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  #(univ.filter fun j : Fin n =>
    i ≤ (j : ℕ) ∧ implied φ w (restrict α (prefixSet π j)) (π j) = none)

/-- The guesses from position `i` on and the unforced steps before position `i` are all the
unforced steps. -/
theorem guessCount_add_unforcedCount (α : Fin n → Bool) (π : Equiv.Perm (Fin n)) (i : ℕ) :
    guessCount φ w α π i + unforcedCount φ w α π i = unforcedCount φ w α π n := by
  unfold guessCount unforcedCount PPZ.unforcedCountWith
  rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => by omega)]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_union]
  grind

/-- Splitting off the step at position `i`. -/
private theorem guessCount_eq {i : ℕ} (hi : i < n) (α : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    guessCount φ w α π i = guessCount φ w α π (i + 1) +
      if implied φ w (restrict α (prefixSet π i)) (π ⟨i, hi⟩) = none then 1 else 0 := by
  have := guessCount_add_unforcedCount (φ := φ) (w := w) α π i
  have := guessCount_add_unforcedCount (φ := φ) (w := w) α π (i + 1)
  have := PPZ.unforcedCountWith_succ (implied φ w) α π hi
  unfold unforcedCount at *
  split_ifs at * <;> omega

/-- **The success sum** at the partial assignment `τ` after the first `i` positions of the order
`π₀`: the sum, over the satisfying extensions `α` of `τ` and over the orders `π` that agree with
`π₀` on the first `i` positions, of `2^{-u}`, where `u = guessCount φ w α π i` counts the guesses
from position `i` on. At `i = 0` it is `n!` times the probability that one round outputs a
satisfying assignment (`succSum_zero`). -/
noncomputable def succSum (φ : CNF (Fin n)) (w : ℕ) (π₀ : Equiv.Perm (Fin n)) (i : ℕ)
    (τ : Fin n → Option Bool) : ℝ :=
  ∑ α ∈ univ.filter (IsSatExtension φ τ), ∑ π ∈ univ.filter (EqOnPrefix · π₀ i),
    (1 / 2 : ℝ) ^ guessCount φ w α π i

/-- The success sum is nonnegative. -/
theorem succSum_nonneg (π₀ : Equiv.Perm (Fin n)) (i : ℕ) (τ : Fin n → Option Bool) :
    0 ≤ succSum φ w π₀ i τ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

/-- **The success recursion** (original), the exact form of [Hertli, Observation 9][Hertli2011]
for the unmodified algorithm and [Scheder, Steinberger, Observation 1][SchederSteinberger2017]
unrolled one step. If `τ` assigns exactly the first `i < n` variables of `π₀`, the success sum
splits by the unassigned variable `y` at position `i` and its value `b`: the step on `y` costs
the factor `2^{-guessBit φ w τ y}`. -/
theorem succSum_eq {π₀ : Equiv.Perm (Fin n)} {i : ℕ} (hi : i < n) {τ : Fin n → Option Bool}
    (hτ : free τ = (prefixSet π₀ i)ᶜ) :
    succSum φ w π₀ i τ = ∑ y ∈ free τ, (1 / 2 : ℝ) ^ guessBit φ w τ y *
      ∑ b : Bool, succSum φ w (Equiv.swap (π₀ ⟨i, hi⟩) y * π₀) (i + 1) (update τ y (some b)) := by
  have hnot : ∀ y ∈ free τ, y ∉ prefixSet π₀ i := fun _ hy => mem_compl.1 (hτ ▸ hy)
  unfold succSum
  rw [sum_congr rfl fun α hα => by
    rw [← sum_fiberwise_of_maps_to (g := fun π => π ⟨i, hi⟩) (t := free τ) fun _ hπ =>
        hτ.symm ▸ mem_compl.2 ((mem_filter.1 hπ).2.apply_notMem_prefixSet hi),
      sum_congr rfl fun y hy => by
        rw [show (univ.filter (EqOnPrefix · π₀ i)).filter (fun π => π ⟨i, hi⟩ = y) =
            univ.filter (EqOnPrefix · (Equiv.swap (π₀ ⟨i, hi⟩) y * π₀) (i + 1)) from
          Finset.ext fun _ => by simp [(eqOnPrefix_swap_iff hi (hnot y hy)).symm],
          sum_congr rfl fun π hπ => by
            have hag := (eqOnPrefix_swap_iff hi (hnot y hy)).1 (mem_filter.1 hπ).2
            rw [guessCount_eq hi, pow_add, mul_comm, hag.1.prefixSet_eq,
              ← compl_compl (prefixSet π₀ i), ← hτ, restrict_compl_free (mem_filter.1 hα).2.1,
              hag.2, show (if implied φ w τ y = none then 1 else 0) = guessBit φ w τ y from rfl],
          ← mul_sum]], sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum, ← sum_fiberwise (univ.filter (IsSatExtension φ τ)) (· y)]
  exact congrArg _ (sum_congr rfl fun b _ => sum_congr
    (Finset.ext fun α => by simp [isSatExtension_update_iff (mem_free.1 hy)]) fun _ _ => rfl)

/-- **The success sum at the start** is `n!` times the probability that one round of PPSZ outputs
a satisfying assignment. -/
theorem succSum_zero (π₀ : Equiv.Perm (Fin n)) :
    succSum φ w π₀ 0 (fun _ => none) = n.factorial *
      ∑ σ ∈ univ.filter (fun σ => φ.eval σ = true), ((round φ w) fun x => some (σ x)).toReal := by
  have hN : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold succSum
  rw [mul_sum]
  refine sum_congr (filter_congr fun α _ => ⟨fun h => h.2, fun h => ⟨fun _ _ h => (by cases h), h⟩⟩)
    fun α hα => ?_
  rw [round_apply_eq (mem_filter.1 hα).2, mul_sum,
    filter_true_of_mem fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)]
  exact sum_congr rfl fun π _ => by
    simp only [guessCount, unforcedCount, PPZ.unforcedCountWith, Nat.zero_le, Fin.is_lt, true_and,
      ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-! ### The induction -/

/-- **The weighted arithmetic–geometric mean inequality** in the form used by the induction:
`|S| · 2^{-(∑ a) / |S|} ≤ ∑ 2^{-a}`. -/
private theorem card_mul_two_rpow_neg_le_sum {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (a : ι → ℝ) :
    (S.card : ℝ) * (2 : ℝ) ^ (-((∑ l ∈ S, a l) / S.card)) ≤ ∑ l ∈ S, (2 : ℝ) ^ (-a l) := by
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted S (fun _ => (S.card : ℝ)⁻¹)
    (fun l => (2 : ℝ) ^ (-a l)) (fun _ _ => by positivity) (by simp [hs.ne'])
    fun _ _ => by positivity
  simp_rw [← Real.rpow_mul zero_le_two, ← Real.rpow_sum_of_pos two_pos, ← sum_mul,
    sum_neg_distrib, ← div_eq_mul_inv, neg_div, ← mul_sum] at h
  exact (le_inv_mul_iff₀ hs).1 h

/-- Every `p ≥ 1 - 1 / (2 ln 2)` is nonnegative. -/
private theorem nonneg_of_one_sub_one_div_two_mul_log_two_le
    (hp : 1 - 1 / (2 * Real.log 2) ≤ p) : 0 ≤ p := by
  have : 1 ≤ 2 * Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  linarith [(div_le_one (by positivity)).2 this]

/-- **Hertli's Theorem 15 for the unmodified algorithm** [Hertli, Theorem 15 (p. 7)][Hertli2011]
(original adaptation): if every frozen variable of every restriction of `φ` is guessed with
probability at most `p ≥ 1 - 1 / (2 ln 2)`, then for every partial assignment `τ` with a
satisfying extension that assigns exactly the first `i` variables of `π₀`, with `m = n - i`
variables left, `succSum φ w π₀ i τ ≥ m! · 2^{-c(τ)}`. The unmodified algorithm's success
probability on the restricted formula is `succSum / m!`; Hertli's Theorem 15 bounds the success
probability of his modified algorithm. The proof is by induction on `m`, through the success
recursion (`succSum_eq`), the arithmetic–geometric mean inequality over the satisfying literals
(`card_mul_two_rpow_neg_le_sum`), the cost decrease (`sum_guessBit_add_totalCost_le`) and
`ln (s / m) ≥ 1 - m / s`. -/
theorem factorial_mul_le_succSum (hp : 1 - 1 / (2 * Real.log 2) ≤ p)
    (herr : ∀ (T : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin n), φ.eval σ = true →
      Frozen φ (restrict σ T) x → guessProb φ w T σ x ≤ p) :
    ∀ (m i : ℕ) (π₀ : Equiv.Perm (Fin n)) (τ : Fin n → Option Bool), i + m = n →
      free τ = (prefixSet π₀ i)ᶜ → (∃ σ, IsSatExtension φ τ σ) →
      (m.factorial : ℝ) * (2 : ℝ) ^ (-totalCost φ w p τ) ≤ succSum φ w π₀ i τ
  | 0, i, π₀, τ, hi, hτ, ⟨σ, hσ⟩ => by
    cases (by omega : n = i)
    have hc : totalCost φ w p τ = 0 := sum_eq_zero fun x _ => cost_of_ne_none fun hx => by
      simpa [hτ, prefixSet_self] using mem_free.2 hx
    simp only [hc, neg_zero, Real.rpow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, succSum]
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by positivity)
      (mem_filter.2 ⟨mem_univ _, hσ⟩))
    refine le_trans ?_ (single_le_sum (fun _ _ => by positivity)
      (mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩))
    simp [guessCount, Nat.not_le_of_lt (Fin.is_lt _)]
  | m + 1, i, π₀, τ, hi, hτ, hsat => by
    set S := satLits φ τ
    set f : Fin n × Bool → ℝ := fun l =>
      (guessBit φ w τ l.1 : ℝ) + totalCost φ w p (update τ l.1 (some l.2))
    have hin : i < n := by omega
    have hWcard : (free τ).card = m + 1 := by
      rw [hτ, card_compl, Fintype.card_fin, card_prefixSet π₀ hin.le]
      omega
    have hM : (0 : ℝ) < (free τ).card := by rw [hWcard]; positivity
    have hMs : ((free τ).card : ℝ) ≤ #S := mod_cast card_free_le_card_satLits hsat
    have hs : (0 : ℝ) < S.card := hM.trans_le hMs
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hs hM)
    rw [inv_div, Real.log_div hs.ne' hM.ne'] at h1
    have hcost := sum_guessBit_add_totalCost_le
      (nonneg_of_one_sub_one_div_two_mul_log_two_le hp) herr hsat
    have hp' := hp
    field_simp at h1 hp'
    rw [succSum_eq hin hτ, sum_congr rfl fun _ _ => mul_sum .., ← sum_product']
    calc ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (-totalCost φ w p τ)
        ≤ m.factorial * (S.card * (2 : ℝ) ^ (-((∑ l ∈ S, f l) / S.card))) := by
          rw [Nat.factorial_succ, Nat.cast_mul, ← hWcard]
          real_log
      _ ≤ m.factorial * ∑ l ∈ S, (2 : ℝ) ^ (-f l) := by
          gcongr
          exact card_mul_two_rpow_neg_le_sum S (card_pos.1 (by exact_mod_cast hs)) f
      _ = ∑ l ∈ S, (1 / 2 : ℝ) ^ guessBit φ w τ l.1 *
            ((m.factorial : ℝ) * (2 : ℝ) ^ (-totalCost φ w p (update τ l.1 (some l.2)))) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by real_log
      _ ≤ _ := by
          refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (fun _ hl => mem_product.2 ⟨mem_free.2 (mem_satLits.1 hl).1, mem_univ _⟩)
            fun _ _ _ => mul_nonneg (by positivity) (succSum_nonneg _ _ _))
          gcongr
          refine factorial_mul_le_succSum hp herr m (i + 1) _ _ (by omega) ?_
            (mem_satLits.1 hl).update_isSatExtension
          rw [free_update,
            prefixSet_swap hin (mem_compl.1 (hτ ▸ mem_free.2 (mem_satLits.1 hl).1)),
            compl_insert, hτ]

/-! ### The threshold -/

/-- `2 - 2 ln 2 ≤ 1 / (2 ln 2)`, equivalently `(2 ln 2 - 1)² ≥ 0`. -/
theorem two_sub_two_mul_log_two_le : 2 - 2 * Real.log 2 ≤ 1 / (2 * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * Real.log 2 - 1)]

/-- **The threshold** (original): for `k ≥ 3` and every depth `h`, `p = 1 - qbar k h` is at least
`p* = 1 - 1 / (2 ln 2)` of [Scheder, Steinberger, Theorem 6 (p. 9:5)][SchederSteinberger2017],
since `qbar k h ≤ qbar 3 h ≤ 2 - 2 ln 2 ≤ 1 / (2 ln 2)`. The condition `k ≥ 3` is the one used
here; it is sufficient, not necessary. -/
theorem one_sub_one_div_two_mul_log_two_le_one_sub_qbar {k : ℕ} (hk : 3 ≤ k) (h : ℕ) :
    1 - 1 / (2 * Real.log 2) ≤ 1 - qbar k h := by
  have := (antitone_qbar_width h hk).trans (qbar_three_le h)
  linarith [two_sub_two_mul_log_two_le]

/-! ### PPSZ for satisfiable formulas -/

/-- **Hertli's theorem**, as stated in
[Scheder, Steinberger, Theorem 6 (p. 9:5)][SchederSteinberger2017] (attributed there to Hertli),
for PPSZ with w-implication, proved along the route of [Hertli, Theorem 15 (p. 7)][Hertli2011]:
if every frozen variable of every restriction of `φ` to a satisfying assignment is guessed with
probability at most `p`, and `p ≥ p* = 1 - 1 / (2 ln 2) = (2 - log₂ e) / 2`, then for
satisfiable `φ` one round of PPSZ outputs a satisfying assignment with probability at least
`2^{-p n}`.

The hypothesis `herr` is the condition `E_π[J_x] ≤ p` of
[Scheder, Steinberger, Definition 2 (p. 9:4)][SchederSteinberger2017], restricted to frozen `x`,
for all the restrictions `φ|σ_T` of `φ` (`restrict σ T` with `σ` satisfying `φ`); every
satisfiable restriction of `φ` is of this form. For frozen `x`, `E_π[J_x]` is `guessProb`;
Definition 2 also bounds `E_π[J_x]` for liquid `x`, which `herr` drops. So for a class closed
under restrictions [Scheder, Steinberger, Definition 8 (p. 9:6)][SchederSteinberger2017], the
setting of their Lemma 15 and of [Hertli][Hertli2011], this theorem is at least as strong as
their Theorem 6; it is not a statement about a class that is not closed under restrictions. The
algorithm is the unmodified PPSZ, as in [Scheder, Steinberger][SchederSteinberger2017];
[Hertli][Hertli2011] analyses a modified algorithm, and the adaptation of his proof is
original. -/
theorem round_success_ge_of_guess_le (hp : 1 - 1 / (2 * Real.log 2) ≤ p)
    (hsat : φ.Satisfiable)
    (herr : ∀ (T : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin n), φ.eval σ = true →
      Frozen φ (restrict σ T) x → guessProb φ w T σ x ≤ p) :
    (2 : ℝ) ^ (-(p * n)) ≤
      ∑ σ ∈ univ.filter (fun σ => φ.eval σ = true), ((round φ w) fun x => some (σ x)).toReal := by
  obtain ⟨σ, hσ⟩ := hsat
  have hsat' : ∃ σ, IsSatExtension φ (fun _ => none) σ := ⟨σ, fun _ _ h => (by cases h), hσ⟩
  have hcost : totalCost φ w p (fun _ => none) ≤ p * n :=
    (sum_le_card_nsmul _ _ p fun x _ =>
      cost_le (nonneg_of_one_sub_one_div_two_mul_log_two_le hp) herr hsat' x).trans_eq
      (by simp [mul_comm])
  refine le_trans ?_ (le_of_mul_le_mul_left
    ((factorial_mul_le_succSum hp herr n 0 1 _ (zero_add n)
      (by simp [prefixSet_zero]) hsat').trans_eq (succSum_zero (φ := φ) (w := w) 1))
    (by positivity))
  gcongr
  exact one_le_two

/-- **PPSZ for satisfiable k-CNF formulas** at a fixed depth, the finite-depth form of
[Hertli, p. 5 and Theorem 15][Hertli2011] and
[Scheder, Steinberger, Theorem 6][SchederSteinberger2017] (original): for `k ≥ 3`,
`w ≥ ∑ i < h, (k - 1) ^ i` and every satisfiable CNF formula on `n` variables whose clauses have
at most `k` literals, one round of PPSZ with w-implication outputs a satisfying assignment with
probability at least `2^{-(1 - qbar k h) n}`, the bound of the uniquely satisfiable case
(`round_success_of_unique`). -/
theorem round_success_of_satisfiable {k h : ℕ} (hk : 3 ≤ k) (hsat : φ.Satisfiable)
    (hlen : ∀ c ∈ φ, c.length ≤ k) (hw : ∑ i ∈ range h, (k - 1) ^ i ≤ w) :
    (2 : ℝ) ^ (-((1 - qbar k h) * n)) ≤
      ∑ σ ∈ univ.filter (fun σ => φ.eval σ = true), ((round φ w) fun x => some (σ x)).toReal :=
  round_success_ge_of_guess_le (one_sub_one_div_two_mul_log_two_le_one_sub_qbar hk h) hsat
    fun _ _ _ hσ hfr => guessProb_le_of_frozen hσ hfr hlen hw

/-- **PPSZ for satisfiable 3-CNF formulas at depth two** (original): for `w ≥ 3`, one round of
PPSZ with w-implication outputs a satisfying assignment of a satisfiable 3-CNF formula with
probability at least `2^{-(39/70) n}`, as in the unique case (`round_success_of_unique_three`). -/
theorem round_success_of_satisfiable_three (hw : 3 ≤ w) (hsat : φ.Satisfiable)
    (hlen : ∀ c ∈ φ, c.length ≤ 3) :
    (2 : ℝ) ^ (-(39 / 70 * n : ℝ)) ≤
      ∑ σ ∈ univ.filter (fun σ => φ.eval σ = true), ((round φ w) fun x => some (σ x)).toReal := by
  have h39 : 1 - qbar 3 2 = (39 / 70 : ℝ) := by rw [qbar_three_two]; norm_num
  simpa only [h39] using round_success_of_satisfiable (h := 2) le_rfl hsat hlen
    (by simpa [sum_range_succ] using hw)

/-- **PPSZ for satisfiable k-SAT** [Hertli, p. 5][Hertli2011],
[Scheder, Steinberger, Theorem 6 with Theorem 4][SchederSteinberger2017], for PPSZ with
w-implication. Let `k ≥ 3`. For every `ε > 0` there is a bound `w` such that, for every `n`, one
round of PPSZ with w-implication outputs a satisfying assignment of any satisfiable CNF formula on
`n` variables whose clauses have at most `k` literals with probability at least
`2^{-(1 - μ_k / (k - 1) + ε) n}`.

This is the `ε`-form of the bound `2^{-(1 - μ_k / (k - 1)) n - o(n)}` of the sources, as in
`round_success_unique_limit`; the uniform `o(n)` form with `w` growing with `n` is not formalized
here. The condition `k ≥ 3` is the one under which the threshold `p*` is cleared here. -/
theorem round_success_limit {k : ℕ} (hk : 3 ≤ k) :
    ∀ ε > 0, ∃ w : ℕ, ∀ (n : ℕ) (φ : CNF (Fin n)), φ.Satisfiable → (∀ c ∈ φ, c.length ≤ k) →
      (2 : ℝ) ^ (-((1 - mu k / ((k : ℝ) - 1) + ε) * n)) ≤
        ∑ σ ∈ univ.filter (fun σ => φ.eval σ = true), ((round φ w) fun x => some (σ x)).toReal := by
  intro ε hε
  obtain ⟨h, hh⟩ := exists_le_qbar (by omega : 2 ≤ k) hε
  exact ⟨∑ i ∈ range h, (k - 1) ^ i, fun n φ hsat hlen =>
    (two_rpow_neg_mul_le n (by linarith)).trans (round_success_of_satisfiable hk hsat hlen le_rfl)⟩

end Cslib.Complexity.PPSZ
