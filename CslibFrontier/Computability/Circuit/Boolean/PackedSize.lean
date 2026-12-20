/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PackedNegations
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Negation bounds from logarithmic blocks

Below `log₂ n` negations the threshold circuit used in `not_bound_of_packed` has
polynomial size. Thus a sufficiently large constant multiple of `⌊log₂ n⌋ + 1`
bits suffices for an exponentially hard block. Packing on the order of `n / log₂ n`
such blocks then gives a lower bound of `log₂ n - log₂ log₂ n - O(1)` negations.

## Main results

* `asymptotic_of_packed` gives this conditional bound for polynomial-size randomized
  circuits with pointwise success probability at least two thirds. This is an original
  consequence of the finite packing bound.
-/

namespace Cslib.Circuits.Boolean.Signed

open Convexity Filter

private theorem voteCost_le_block_power (A : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ d : ℕ, 0 < d ∧ ∀ n q : ℕ, q ≤ Nat.log 2 n →
      voteCost n (n ^ A) q ≤ 2 ^ (d * (Nat.log 2 n + 1) / c) := by
  have poly : PolynomiallyBounded fun n => voteCost n (n ^ A) (Nat.log 2 n) := by
    have hp : PolynomiallyBounded fun n => 2 ^ Nat.log 2 n :=
      (PolynomiallyBounded.id.add (.const 1)).mono_of_le (Nat.pow_log_le_add_one 2)
    dsimp only [voteCost, trials]
    fun_prop
  obtain ⟨e, he⟩ := poly.exists_clog_le_mul_log
  refine ⟨c * (e + 1), Nat.mul_pos hc (Nat.succ_pos _), fun n q hq => ?_⟩
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hc]
  calc
    voteCost n (n ^ A) q ≤ voteCost n (n ^ A) (Nat.log 2 n) := by
      dsimp only [voteCost]
      gcongr
    _ ≤ 2 ^ (e * (Nat.log 2 n + 1)) := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (he n)
    _ ≤ _ := by gcongr; omega

private theorem log_le_of_packing {n b q K : ℕ} (cover : n ≤ K * (Nat.log 2 n + 1) * b)
    (bound : b ≤ 6 * (2 ^ q - 1)) :
    Nat.log 2 n ≤ q + Nat.log 2 (Nat.log 2 n) + (Nat.clog 2 (6 * K) + 1) := by
  refine (Nat.log_mono_right (b := 2) ?_).trans_eq (Nat.log_pow Nat.one_lt_two _)
  set L := Nat.log 2 n
  calc
    n ≤ K * (L + 1) * (6 * 2 ^ q) := cover.trans (Nat.mul_le_mul_left _ (by omega))
    _ = 2 ^ q * (L + 1) * (6 * K) := by ac_rfl
    _ ≤ 2 ^ q * 2 ^ (Nat.log 2 L + 1) * 2 ^ Nat.clog 2 (6 * K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self Nat.one_lt_two L))
        (Nat.le_pow_clog Nat.one_lt_two _)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- If every fixed logarithmic block length admits enough packed copies of an
exponentially hard family, then every polynomial size budget forces a negation
budget of at least `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` eventually. The constant and
the starting index are uniform over all finite coin distributions and circuits.
Both resource bounds apply to every fixing of the coins. -/
public theorem asymptotic_of_packed {N : ℕ → ℕ} (F : ∀ m, BooleanFunction (N m))
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c)
    (hard : ∀ᶠ l in atTop, g l 0 = false ∧ ¬ IsTest (2 ^ (l / c)) (g l))
    (pack : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ᶠ m in atTop,
      let l := d * (Nat.log 2 (N m) + 1)
      ∃ b, N m ≤ K * (Nat.log 2 (N m) + 1) * b ∧ Packs (F m) b (g l))
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (N m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (N m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = F m x)).toNat : ℝ)) →
      Nat.log 2 (N m) ≤ q + Nat.log 2 (Nat.log 2 (N m)) + D := by
  obtain ⟨d, hd, cost⟩ := voteCost_le_block_power A hc
  obtain ⟨K, hK⟩ := pack d hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp hard
  refine ⟨max (Nat.clog 2 (6 * K) + 1) L, ?_⟩
  filter_upwards [hK] with m packed
  intro ι _ p cir q size neg good
  by_cases hsmall : Nat.log 2 (N m) ≤ L
  · have := le_max_right (Nat.clog 2 (6 * K) + 1) L
    omega
  by_cases hq : Nat.log 2 (N m) ≤ q
  · omega
  have seed := hL _ ((by omega : L ≤ Nat.log 2 (N m) + 1).trans
    (Nat.le_mul_of_pos_left _ hd))
  obtain ⟨b, cover, copies⟩ := packed
  refine (log_le_of_packing cover ?_).trans (Nat.add_le_add_left (le_max_left _ _) _)
  exact not_bound_of_packed copies seed.1
    (fun h => seed.2 (h.mono (cost _ _ (by omega)))) p cir size neg good

end Cslib.Circuits.Boolean.Signed
