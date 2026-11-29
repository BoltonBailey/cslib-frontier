/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Affine
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.GameTheory.Strategic.Stability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of stability of affine congestion games

Rosenthal's potential approximates the social cost of an atomic congestion game. With nondecreasing
latencies every summand `latency e (k + 1)`, `k < load s e`, is at most `latency e (load s e)`, so
`rosenthalPotential s ≤ socialCost s`. With nonnegative affine latencies
`latency e k = a e * k + b e`, the potential of a resource with load `n` is
`a e * n (n + 1) / 2 + b e * n ≥ n * latency e n / 2`, so `socialCost s ≤ 2 * rosenthalPotential s`.
These are the bounds `C(f) / 2 ≤ Φ(f) ≤ C(f)` of [Roughgarden2013CS364A], Exercise Set #7,
Exercise 55. By the potential function method ([TardosWexler2007], Theorem 19.13, as
`Cslib.GameTheory.CostGame.IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le` with
`A = 2` and `B = 1`), the price of stability of affine congestion games is at most `2`.

Combining the potential minimizer inequality `Φ(s) ≤ Φ(s')` with the pure Nash equilibrium
condition at `s` yields the exact price-of-stability upper bound `1 + 1 / √3 ≈ 1.577 < 2` of
Caragiannis, Flammini, Kaklamanis, Kanellopoulos and Moscardelli
[CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011] (and Christodoulou and Koutsoupias
[ChristodoulouKoutsoupias2005ESA], who proved `1 + 1 / √3` as a lower bound and `8 / 5` as an
upper bound; primary PDFs not inspected, so no internal theorem locators are cited). For every
pure Nash equilibrium `s` and profile `s'` with `rosenthalPotential s ≤ rosenthalPotential s'`,
`socialCost s ≤ (1 + 1 / √3) * socialCost s'`
(`socialCost_le_one_add_inv_sqrt_three_mul_of_rosenthalPotential_le`). This sharpens both the
global-minimizer bound (`exists_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul`) and the
better-response dynamics bound
(`exists_reflTransGen_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul`) from `2` to
`1 + 1 / √3`.

A two-player, two-resource witness (`exists_forall_isPureNash_affine_four_thirds_lt`) shows that
the price of stability of unweighted affine congestion games is strictly greater than `1` and at
least `4 / 3` even for two players.

## Main results

* `Cslib.GameTheory.CongestionGame.rosenthalPotential_le_socialCost`: with nondecreasing
  latencies, Rosenthal's potential is at most the social cost.
* `Cslib.GameTheory.CongestionGame.socialCost_le_two_mul_rosenthalPotential`
  ([Roughgarden2013CS364A], Exercise 55): with nonnegative affine latencies, the social cost is at
  most twice Rosenthal's potential.
* `Cslib.GameTheory.CongestionGame.exists_isPureNash_socialCost_le_two_mul`: elementary factor-`2`
  price-of-stability bound for affine congestion games via the potential function method.
* `Cslib.GameTheory.CongestionGame.exists_reflTransGen_isPureNash_socialCost_le_two_mul`:
  better-response dynamics reach a pure Nash equilibrium within factor `2`.
* `socialCost_le_one_add_inv_sqrt_three_mul_of_rosenthalPotential_le`,
  `exists_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul`,
  `exists_reflTransGen_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul`
  (in `Cslib.GameTheory.CongestionGame`;
  [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): **the price of stability of
  unweighted affine congestion games is at most `1 + 1 / √3 < 2`**, both for a potential minimizer
  and along better-response dynamics from any profile.
* `Cslib.GameTheory.CongestionGame.exists_forall_isPureNash_affine_four_thirds_lt`: two-player
  affine congestion games already have price of stability approaching `4 / 3`.

## References

* [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]
* [ChristodoulouKoutsoupias2005ESA]
* [Roughgarden2013CS364A]
* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory.CongestionGame

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq E]
  (C : CongestionGame ι S E)

/-- With nondecreasing latencies, **Rosenthal's potential is at most the social cost**: the
potential `∑ k < load s e, latency e (k + 1)` of each resource is at most
`load s e * latency e (load s e)`. -/
theorem rosenthalPotential_le_socialCost [Fintype E] (hmono : ∀ e, Monotone (C.latency e))
    (s : ∀ i, S i) : C.rosenthalPotential s ≤ C.toCostGame.socialCost s := by
  rw [socialCost_toCostGame, rosenthalPotential_def]
  refine Finset.sum_le_sum fun e _ => ?_
  calc ∑ k ∈ Finset.range (C.load s e), C.latency e (k + 1)
      ≤ ∑ _k ∈ Finset.range (C.load s e), C.latency e (C.load s e) :=
        Finset.sum_le_sum fun k hk => hmono e (Finset.mem_range.1 hk)
    _ = (C.load s e : ℝ) * C.latency e (C.load s e) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Twice the affine Rosenthal potential summand of a resource with load `n`:
`2 * ∑ k < n, (a * (k + 1) + b) = a * n * (n + 1) + 2 * b * n`. -/
private theorem two_mul_sum_range_affine (a b : ℝ) (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (a * ((k + 1 : ℕ) : ℝ) + b) =
      a * (n : ℝ) * ((n : ℝ) + 1) + 2 * b * (n : ℝ) := by
  simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_add, mul_left_comm 2 a, Finset.two_mul_sum_range_natCast_succ]
  ring

/-- With nonnegative affine latencies, **the social cost is at most twice Rosenthal's potential**
([Roughgarden2013CS364A], Exercise Set #7, Exercise 55, the inequality `C(f) ≤ 2 Φ(f)`): a
resource with load `n` and latency `a * k + b` contributes `n * (a * n + b)` to the social cost and
`a * n * (n + 1) / 2 + b * n` to the potential. -/
theorem socialCost_le_two_mul_rosenthalPotential [Fintype E] (h : C.HasAffineLatencies)
    (s : ∀ i, S i) : C.toCostGame.socialCost s ≤ 2 * C.rosenthalPotential s := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  rw [socialCost_toCostGame, rosenthalPotential_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  simp_rw [hl]
  rw [two_mul_sum_range_affine]
  have hn : (0 : ℝ) ≤ C.load s e := Nat.cast_nonneg _
  nlinarith [mul_nonneg (ha e) hn, mul_nonneg (hb e) hn]

variable [DecidableEq ι] [Finite E] [∀ i, Finite (S i)]

/-- **The price of stability of affine congestion games is at most `2`**: an atomic congestion
game with nonnegative affine latencies, finitely many resources and finitely many (and at least
one) strategies per player has a pure Nash equilibrium `s` with `socialCost s ≤ 2 * socialCost s'`
for every profile `s'`. This is the potential function method ([TardosWexler2007], Theorem 19.13)
with the bounds of [Roughgarden2013CS364A], Exercise 55; the equilibrium is a global minimizer of
Rosenthal's potential. See `exists_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul` for the
sharper bound `1 + 1 / √3 < 2`. -/
theorem exists_isPureNash_socialCost_le_two_mul [∀ i, Nonempty (S i)] (h : C.HasAffineLatencies) :
    ∃ s, C.toCostGame.IsPureNash s ∧
      ∀ s', C.toCostGame.socialCost s ≤ 2 * C.toCostGame.socialCost s' := by
  have := Fintype.ofFinite E
  obtain ⟨s, hs, hle⟩ := C.isExactPotential_rosenthalPotential.isGeneralizedOrdinalPotential
    |>.exists_isPureNash_socialCost_le zero_le_two (C.socialCost_le_two_mul_rosenthalPotential h)
      (fun s => by
        rw [one_mul]
        exact C.rosenthalPotential_le_socialCost h.monotone_latency s)
  exact ⟨s, hs, fun s' => by simpa only [mul_one] using hle s'⟩

/-- **Better-response dynamics from any profile reach a good equilibrium** in affine congestion
games: from every profile `s₀`, a finite sequence of improving unilateral deviations reaches a
pure Nash equilibrium `t` with `socialCost t ≤ 2 * socialCost s₀`. See
`exists_reflTransGen_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul` for the sharper bound
`1 + 1 / √3 < 2`. -/
theorem exists_reflTransGen_isPureNash_socialCost_le_two_mul (h : C.HasAffineLatencies)
    (s₀ : ∀ i, S i) :
    ∃ t, Relation.ReflTransGen (flip C.toCostGame.Improves) s₀ t ∧ C.toCostGame.IsPureNash t ∧
      C.toCostGame.socialCost t ≤ 2 * C.toCostGame.socialCost s₀ := by
  have := Fintype.ofFinite E
  obtain ⟨t, hpath, ht, hle⟩ := C.isExactPotential_rosenthalPotential.isGeneralizedOrdinalPotential
    |>.exists_reflTransGen_isPureNash_socialCost_le zero_le_two
      (C.socialCost_le_two_mul_rosenthalPotential h)
      (fun s => by
        rw [one_mul]
        exact C.rosenthalPotential_le_socialCost h.monotone_latency s) s₀
  exact ⟨t, hpath, ht, by simpa only [mul_one] using hle⟩

/-! ### Tight `1 + 1 / √3` price of stability for unweighted affine congestion games -/

/-- Elementary natural-number quadratic inequality behind the `1 + 1 / √3` price of stability
of unweighted affine congestion games: with `c = 1 / √3`,
`n² - (1 + c) m² ≤ c (n² - m (n + 1)) + (n (n + 1) - m (m + 1)) / 2` for all `n, m : ℕ`. -/
private theorem affine_pos_quad_ineq (n m : ℕ) :
    let c := 1 / Real.sqrt 3
    (n : ℝ) ^ 2 - (1 + c) * (m : ℝ) ^ 2 ≤
      c * ((n : ℝ) ^ 2 - (m : ℝ) * ((n : ℝ) + 1)) +
        ((n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) / 2 := by
  intro c
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hc_pos : 0 < c := by positivity
  have hc_sq : 3 * c ^ 2 = 1 := by
    simp only [c, one_div, inv_pow, hsq3]
    norm_num
  have h2c1 : 0 < 2 * c - 1 := by
    have h4c : 1 < (2 * c) ^ 2 := by nlinarith
    nlinarith
  have h2c1_add : 0 < 2 * c + 1 := by positivity
  suffices h : 0 ≤ (2 * c - 1) * (n : ℝ) ^ 2 + (n : ℝ) - 2 * c * (m : ℝ) * (n : ℝ) +
      (2 * c + 1) * (m : ℝ) ^ 2 - (2 * c + 1) * (m : ℝ) by linarith
  cases n with
  | zero =>
    cases m with
    | zero => simp
    | succ b =>
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have heq : (2 * c - 1) * ((0 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) -
          2 * c * ((b + 1 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) +
          (2 * c + 1) * ((b + 1 : ℕ) : ℝ) ^ 2 - (2 * c + 1) * ((b + 1 : ℕ) : ℝ) =
          (2 * c + 1) * ((b : ℝ) + 1) * (b : ℝ) := by
        push_cast; ring
      rw [heq]
      positivity
  | succ a =>
    cases m with
    | zero =>
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have heq : (2 * c - 1) * ((a + 1 : ℕ) : ℝ) ^ 2 + ((a + 1 : ℕ) : ℝ) -
          2 * c * ((0 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) +
          (2 * c + 1) * ((0 : ℕ) : ℝ) ^ 2 - (2 * c + 1) * ((0 : ℕ) : ℝ) =
          (2 * c - 1) * ((a : ℝ) + 1) ^ 2 + ((a : ℝ) + 1) := by
        push_cast; ring
      rw [heq]
      positivity
    | succ b =>
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hquad : 0 ≤ (2 * c - 1) * (a : ℝ) ^ 2 - 2 * c * (a : ℝ) * (b : ℝ) +
          (2 * c + 1) * (b : ℝ) ^ 2 := by
        have hmul : (2 * c + 1) *
            ((2 * c - 1) * (a : ℝ) ^ 2 - 2 * c * (a : ℝ) * (b : ℝ) +
              (2 * c + 1) * (b : ℝ) ^ 2) =
            (c * (a : ℝ) - (2 * c + 1) * (b : ℝ)) ^ 2 + (3 * c ^ 2 - 1) * (a : ℝ) ^ 2 := by
          ring
        rw [hc_sq, sub_self, zero_mul, add_zero] at hmul
        nlinarith [sq_nonneg (c * (a : ℝ) - (2 * c + 1) * (b : ℝ))]
      have heq : (2 * c - 1) * ((a + 1 : ℕ) : ℝ) ^ 2 + ((a + 1 : ℕ) : ℝ) -
          2 * c * ((b + 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) +
          (2 * c + 1) * ((b + 1 : ℕ) : ℝ) ^ 2 - (2 * c + 1) * ((b + 1 : ℕ) : ℝ) =
          ((2 * c - 1) * (a : ℝ) ^ 2 - 2 * c * (a : ℝ) * (b : ℝ) + (2 * c + 1) * (b : ℝ) ^ 2) +
            (2 * c - 1) * (a : ℝ) + (b : ℝ) := by
        push_cast; ring
      rw [heq]
      nlinarith

omit [Finite E] [∀ i, Finite (S i)] in
/-- **Sharp `1 + 1 / √3` bound for any pure Nash equilibrium beating `s'` in potential**
([CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): in an unweighted atomic congestion
game with nonnegative affine latencies, any pure Nash equilibrium `s` with
`rosenthalPotential s ≤ rosenthalPotential s'` satisfies
`socialCost s ≤ (1 + 1 / √3) * socialCost s'`. -/
theorem socialCost_le_one_add_inv_sqrt_three_mul_of_rosenthalPotential_le [Fintype E]
    (h : C.HasAffineLatencies) {s s' : ∀ i, S i} (hs : C.toCostGame.IsPureNash s)
    (hpot : C.rosenthalPotential s ≤ C.rosenthalPotential s') :
    C.toCostGame.socialCost s ≤ (1 + 1 / Real.sqrt 3) * C.toCostGame.socialCost s' := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  set c := 1 / Real.sqrt 3
  have hc_pos : 0 < c := by positivity
  have hnash : C.toCostGame.socialCost s ≤
      ∑ e, (C.load s' e : ℝ) * C.latency e (C.load s e + 1) := by
    calc C.toCostGame.socialCost s
        = ∑ i, C.toCostGame.cost i s := rfl
      _ ≤ ∑ i, C.toCostGame.cost i (Function.update s i (s' i)) :=
          Finset.sum_le_sum fun i _ => hs i (s' i)
      _ ≤ ∑ i, ∑ e ∈ C.resources i (s' i), C.latency e (C.load s e + 1) :=
          Finset.sum_le_sum fun i _ => by
            rw [toCostGame_cost, Function.update_self]
            refine Finset.sum_le_sum fun e _ => ?_
            rw [hl, hl]
            have hle : (C.load (Function.update s i (s' i)) e : ℝ) ≤
                ((C.load s e + 1 : ℕ) : ℝ) := by
              exact_mod_cast C.load_update_le s i (s' i) e
            nlinarith [ha e]
      _ = ∑ e, (C.load s' e : ℝ) * C.latency e (C.load s e + 1) :=
          C.sum_sum_resources_eq_sum_load_mul s' _
  have hpot_eq : ∀ u : ∀ i, S i,
      C.rosenthalPotential u =
        ∑ e, (a e * ((C.load u e : ℝ) * ((C.load u e : ℝ) + 1) / 2) +
          b e * (C.load u e : ℝ)) := by
    intro u
    have h2 : 2 * C.rosenthalPotential u =
        ∑ e, (a e * (C.load u e : ℝ) * ((C.load u e : ℝ) + 1) +
          2 * b e * (C.load u e : ℝ)) := by
      rw [rosenthalPotential_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp_rw [hl]
      exact two_mul_sum_range_affine (a e) (b e) (C.load u e)
    have h2' : 2 * ∑ e, (a e * ((C.load u e : ℝ) * ((C.load u e : ℝ) + 1) / 2) +
        b e * (C.load u e : ℝ)) =
        ∑ e, (a e * (C.load u e : ℝ) * ((C.load u e : ℝ) + 1) +
          2 * b e * (C.load u e : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have h1 : ∑ e, (a e * ((C.load s e : ℝ) ^ 2 - (C.load s' e : ℝ) * ((C.load s e : ℝ) + 1)) +
      b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) ≤ 0 := by
    rw [socialCost_toCostGame] at hnash
    have heq : ∑ e, (C.load s e : ℝ) * C.latency e (C.load s e) -
        ∑ e, (C.load s' e : ℝ) * C.latency e (C.load s e + 1) =
        ∑ e, (a e * ((C.load s e : ℝ) ^ 2 - (C.load s' e : ℝ) * ((C.load s e : ℝ) + 1)) +
          b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hl, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  have h2 : ∑ e, (a e * (((C.load s e : ℝ) * ((C.load s e : ℝ) + 1) -
        (C.load s' e : ℝ) * ((C.load s' e : ℝ) + 1)) / 2) +
      b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) ≤ 0 := by
    rw [hpot_eq s, hpot_eq s'] at hpot
    have heq : (∑ e, (a e * ((C.load s e : ℝ) * ((C.load s e : ℝ) + 1) / 2) +
          b e * (C.load s e : ℝ))) -
        (∑ e, (a e * ((C.load s' e : ℝ) * ((C.load s' e : ℝ) + 1) / 2) +
          b e * (C.load s' e : ℝ))) =
        ∑ e, (a e * (((C.load s e : ℝ) * ((C.load s e : ℝ) + 1) -
            (C.load s' e : ℝ) * ((C.load s' e : ℝ) + 1)) / 2) +
          b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  rw [socialCost_toCostGame, socialCost_toCostGame, Finset.mul_sum]
  have hsum : ∑ e, (C.load s e : ℝ) * C.latency e (C.load s e) -
      ∑ e, (1 + c) * ((C.load s' e : ℝ) * C.latency e (C.load s' e)) ≤
      c * ∑ e, (a e * ((C.load s e : ℝ) ^ 2 - (C.load s' e : ℝ) * ((C.load s e : ℝ) + 1)) +
          b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) +
      ∑ e, (a e * (((C.load s e : ℝ) * ((C.load s e : ℝ) + 1) -
            (C.load s' e : ℝ) * ((C.load s' e : ℝ) + 1)) / 2) +
          b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [hl]
    have hq := affine_pos_quad_ineq (C.load s e) (C.load s' e)
    have hns : (0 : ℝ) ≤ C.load s e := Nat.cast_nonneg _
    have hqa : a e * ((C.load s e : ℝ) ^ 2 - (1 + c) * (C.load s' e : ℝ) ^ 2) ≤
        a e * (c * ((C.load s e : ℝ) ^ 2 - (C.load s' e : ℝ) * ((C.load s e : ℝ) + 1)) +
          ((C.load s e : ℝ) * ((C.load s e : ℝ) + 1) -
            (C.load s' e : ℝ) * ((C.load s' e : ℝ) + 1)) / 2) :=
      mul_le_mul_of_nonneg_left hq (ha e)
    have hqb : 0 ≤ b e * (c * (C.load s e : ℝ)) := by
      have := hb e; positivity
    linarith
  have hc1 : c * ∑ e, (a e * ((C.load s e : ℝ) ^ 2 - (C.load s' e : ℝ) * ((C.load s e : ℝ) + 1)) +
      b e * ((C.load s e : ℝ) - (C.load s' e : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc_pos.le h1
  linarith

/-- **The price of stability of unweighted affine congestion games is at most `1 + 1 / √3 < 2`**
([CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): an atomic congestion game with
nonnegative affine latencies, finitely many resources and finitely many (and at least one)
strategies per player has a pure Nash equilibrium `s` (a global minimizer of Rosenthal's potential)
with `socialCost s ≤ (1 + 1 / √3) * socialCost s'` for every profile `s'`. -/
theorem exists_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul [∀ i, Nonempty (S i)]
    (h : C.HasAffineLatencies) :
    ∃ s, C.toCostGame.IsPureNash s ∧
      ∀ s', C.toCostGame.socialCost s ≤ (1 + 1 / Real.sqrt 3) * C.toCostGame.socialCost s' := by
  have := Fintype.ofFinite E
  obtain ⟨s, hs⟩ := Finite.exists_min C.rosenthalPotential
  have hpne : C.toCostGame.IsPureNash s :=
    C.isExactPotential_rosenthalPotential.isGeneralizedOrdinalPotential.isPureNash_of_forall_le hs
  exact ⟨s, hpne, fun s' =>
    C.socialCost_le_one_add_inv_sqrt_three_mul_of_rosenthalPotential_le h hpne (hs s')⟩

/-- **Better-response dynamics from any profile reach an equilibrium within `1 + 1 / √3`** in
unweighted affine congestion games: from every profile `s₀`, a finite sequence of improving
unilateral deviations reaches a pure Nash equilibrium `t` with
`socialCost t ≤ (1 + 1 / √3) * socialCost s₀`. -/
theorem exists_reflTransGen_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul
    (h : C.HasAffineLatencies) (s₀ : ∀ i, S i) :
    ∃ t, Relation.ReflTransGen (flip C.toCostGame.Improves) s₀ t ∧ C.toCostGame.IsPureNash t ∧
      C.toCostGame.socialCost t ≤ (1 + 1 / Real.sqrt 3) * C.toCostGame.socialCost s₀ := by
  have := Fintype.ofFinite E
  obtain ⟨t, hpath, ht⟩ := C.hasFIP.exists_reflTransGen_isPureNash s₀
  have hpot : C.rosenthalPotential t ≤ C.rosenthalPotential s₀ :=
    C.isExactPotential_rosenthalPotential.isGeneralizedOrdinalPotential.le_of_reflTransGen hpath
  exact ⟨t, hpath, ht,
    C.socialCost_le_one_add_inv_sqrt_three_mul_of_rosenthalPotential_le h ht hpot⟩

/-- Two-player, two-resource unweighted affine congestion game witnessing price of stability
approaching `4 / 3`: player `0` always uses resource `0` (latency `k`), while player `1` chooses
between resource `0` (`true`) and resource `1` (`false`, constant latency `2 + ε`). -/
private def twoPlayerPoSGame (ε : ℝ) : CongestionGame (Fin 2) (fun _ => Bool) (Fin 2) where
  resources i b := if i = 0 then {0} else if b then {0} else {1}
  latency e k := if e = 0 then (k : ℝ) else 2 + ε

/-- **Two-player affine congestion games have price of stability approaching `4 / 3`**:
for every `r < 4 / 3`, there exists a two-player, two-resource unweighted affine congestion game
and a profile `s*` of positive social cost such that every pure Nash equilibrium `s` has
`r * socialCost s* < socialCost s`. -/
theorem exists_forall_isPureNash_affine_four_thirds_lt {r : ℝ} (hr : r < 4 / 3) :
    ∃ (C : CongestionGame (Fin 2) (fun _ => Bool) (Fin 2)) (s_star : Fin 2 → Bool),
      C.HasAffineLatencies ∧ 0 < C.toCostGame.socialCost s_star ∧
        ∀ s, C.toCostGame.IsPureNash s →
          r * C.toCostGame.socialCost s_star < C.toCostGame.socialCost s := by
  let m := max r 1
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hm43 : m < 4 / 3 := max_lt hr (by norm_num)
  let ε := (4 - 3 * m) / (2 * m)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have haff : (twoPlayerPoSGame ε).HasAffineLatencies :=
    ⟨fun e => if e = 0 then 1 else 0, fun e => if e = 0 then 0 else 2 + ε,
      fun e => by fin_cases e <;> norm_num,
      fun e => by dsimp only; split_ifs <;> linarith,
      fun e k => by fin_cases e <;> simp [twoPlayerPoSGame]⟩
  have hload : ∀ (s : Fin 2 → Bool) (e : Fin 2),
      (twoPlayerPoSGame ε).load s e =
        if e = 0 then (if s 1 then 2 else 1) else (if s 1 then 0 else 1) := by
    intro s e
    unfold load
    rw [Finset.card_filter, Fin.sum_univ_two]
    fin_cases e <;> cases s 1 <;> simp [twoPlayerPoSGame]
  have hsc : ∀ s : Fin 2 → Bool,
      (twoPlayerPoSGame ε).toCostGame.socialCost s = if s 1 then 4 else 3 + ε := by
    intro s
    rw [socialCost_toCostGame, Fin.sum_univ_two, hload s 0, hload s 1]
    cases s 1 <;> simp [twoPlayerPoSGame] <;> ring
  let s_star : Fin 2 → Bool := fun _ => false
  have hsc_star : (twoPlayerPoSGame ε).toCostGame.socialCost s_star = 3 + ε := by
    rw [hsc]; simp [s_star]
  refine ⟨twoPlayerPoSGame ε, s_star, haff, by rw [hsc_star]; linarith, fun s hs => ?_⟩
  have hs1 : s 1 = true := by
    by_contra hne
    have hsf : s 1 = false := Bool.eq_false_iff.2 hne
    have hdev := hs 1 true
    have hc1 : (twoPlayerPoSGame ε).toCostGame.cost 1 s = 2 + ε := by
      rw [toCostGame_cost]
      have hr : (twoPlayerPoSGame ε).resources 1 (s 1) = {1} := by
        simp [twoPlayerPoSGame, hsf]
      rw [hr, Finset.sum_singleton]
      simp [twoPlayerPoSGame]
    have hc2 : (twoPlayerPoSGame ε).toCostGame.cost 1 (Function.update s 1 true) = 2 := by
      rw [toCostGame_cost]
      have hr : (twoPlayerPoSGame ε).resources 1 (Function.update s 1 true 1) = {0} := by
        simp [twoPlayerPoSGame]
      rw [hr, Finset.sum_singleton, hload _ 0]
      simp [twoPlayerPoSGame]
    linarith
  rw [hsc s, hsc_star, hs1]
  simp only [↓reduceIte]
  have hmid : m * (3 + ε) = (3 * m + 4) / 2 := by
    simp only [ε]
    field_simp [hm0.ne']
    ring
  have hrm : r ≤ m := le_max_left r 1
  nlinarith

end Cslib.GameTheory.CongestionGame
