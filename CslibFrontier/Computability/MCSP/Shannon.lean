/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.Basic
public import Cslib.Computability.Circuit.Boolean.Lupanov
public import Cslib.Computability.Circuit.Boolean.Shannon
import Cslib.Computability.Circuit.Boolean.LupanovConstruction
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Tactic.NatLog

/-!
# The Shannon window of MCSP

Every Boolean function on `n` inputs has a circuit with about `2 ^ n / n` gates, and most of them
need about that many [Shannon1949], [Lupanov1958]. So for uniformly random truth tables the answer
to MCSP changes near threshold `2 ^ n / n`: above it every truth table is a yes-instance, and below
it almost every truth table is a no-instance. This is a statement about the distribution of
circuit complexities, not about the difficulty of deciding MCSP: at lower thresholds the rare
yes-instances must still be recognized exactly, and that regime is the one studied by hardness
magnification [OliveiraPichSanthanam2019]. This file states the window with explicit constants
and explicit arities:

* for `n ≥ 64`, every truth table is a yes-instance at threshold `12 · 2 ^ n / n`
  (`MCSP.mem_of_twelve_mul_le`), by Lupanov's construction with explicit parameters;
* for `n ≥ 16`, at most `2 ^ (2 ^ n / 4)` of the `2 ^ (2 ^ n)` truth tables are yes-instances at
  threshold `2 ^ n / (5 n)` (`MCSP.ncard_setOf_mem_le`), by counting circuits.

It also states the asymptotically sharp window, from cslib's Lupanov and Shannon bounds: for
every `ε > 0` and all large `n`, every truth table is a yes-instance at threshold
`(1 + ε) 2 ^ n / n` (`MCSP.eventually_mem`), and some truth table is a no-instance at threshold
`2 ^ n / n` (`MCSP.eventually_exists_notMem`).

Sizes count every AND, OR, NOT and constant gate.

## Main results

* `Cslib.MCSP.mem_of_twelve_mul_le`, `Cslib.MCSP.ncard_setOf_mem_le`,
  `Cslib.MCSP.exists_notMem`: the explicit window.
* `Cslib.MCSP.eventually_mem`, `Cslib.MCSP.eventually_exists_notMem`: the sharp window.

## References

* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [O. B. Lupanov, *On a Method of Circuit Synthesis*][Lupanov1958]
* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012],
  Theorems 1.14 and 1.15.
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean

/-! ### Elementary estimates -/

private theorem add_le_two_pow {l : ℕ} (hl : 6 ≤ l) : 6 * l + 9 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l _ ih => rw [pow_succ]; omega

/-! ### Every function has a circuit with `12 · 2 ^ n / n` gates -/

/-- Lupanov's budget for a split of `n = k + d` inputs bounds the complexity of every function on
`n` inputs. -/
private theorem complexity_le_bound {n k d s : ℕ} (h : k + d = n) (hs : 0 < s)
    (f : BooleanFunction n) : complexity interpretation (single f) ≤ Lupanov.bound k d s := by
  subst h
  exact (Lupanov.synthesis f hs).complexity_le

/-- With `l = ⌊log₂ n⌋`, `2 l + 3` address bits and blocks of `n - (3 l + 4)` rows, Lupanov's
budget is at most `12 · 2 ^ n / n` once `n ≥ 64`. -/
private theorem mul_bound_le {n : ℕ} (hn : 64 ≤ n) :
    n * Lupanov.bound (2 * Nat.log2 n + 3) (n - (2 * Nat.log2 n + 3))
      (n - (3 * Nat.log2 n + 4)) ≤ 12 * 2 ^ n := by
  have hl : 6 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by omega)
  have hhigh : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hlow := (add_le_two_pow hl).trans (Nat.log2_self_le (by omega))
  generalize Nat.log2 n = l at hl hhigh hlow
  set k := 2 * l + 3
  set d := n - k
  set s := n - (3 * l + 4)
  have hq : 2 ^ k / s * s ≤ 2 ^ k := Nat.div_mul_le_self _ _
  have hkk : 2 ^ k * 2 ^ k ≤ 2 ^ n := by nat_log
  have hkd : 2 ^ k * 2 ^ d ≤ 2 ^ n := by nat_log
  have h1 : n * (2 * n + 1) ≤ 2 ^ k := by
    have : 2 ^ (l + 1) * (2 * 2 ^ (l + 1)) ≤ 2 ^ k := by nat_log
    nlinarith
  have h2 : (2 ^ k / s + 1) * (2 * s + 4) ≤ 4 * 2 ^ k := by
    have : 4 * 2 ^ (l + 1) ≤ 2 ^ k := by nat_log
    have : s ≤ n := Nat.sub_le _ _
    have := Nat.mul_le_mul_left (2 ^ k / s + 1) (by omega : 2 * s + 4 ≤ 3 * s)
    nlinarith
  have h3 : n * (2 ^ k / s + 1) ≤ 3 * 2 ^ k := by
    have : n ≤ 2 ^ k := by nat_log
    have := Nat.mul_le_mul_right (2 ^ k / s) (by omega : n ≤ 2 * s)
    nlinarith
  have h4 : 2 ^ (l + 1) * 2 ^ k * 2 ^ s ≤ 2 ^ n := by nat_log
  have h5 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  rw [Lupanov.bound, show k + d = n by omega]
  nlinarith [Nat.mul_le_mul_right (2 ^ k + 2 ^ d) h1,
    Nat.mul_le_mul_right (2 ^ s) (Nat.mul_le_mul_left n h2),
    Nat.mul_le_mul_right (2 ^ d) h3,
    Nat.mul_le_mul_right (2 ^ k * 2 ^ s) hhigh.le]

/-! ### The explicit window -/

variable {n s : ℕ}

/-- **Above the window.** For `n ≥ 64`, every truth table of a function on `n` inputs is a
yes-instance of MCSP at every threshold of at least `12 · 2 ^ n / n`. -/
theorem mem_of_twelve_mul_le (hn : 64 ≤ n) (T : BitString (2 ^ n)) (hs : 12 * 2 ^ n / n ≤ s) :
    ⟨n, T, s⟩ ∈ MCSP := by
  have hn0 : n ≠ 0 := by omega
  have hlow := (add_le_two_pow ((Nat.le_log2 hn0).mpr (le_trans (by norm_num) hn))).trans
    (Nat.log2_self_le hn0)
  obtain ⟨f, rfl⟩ := (truthTable n).surjective T
  rw [mk_truthTable_mem_iff]
  refine le_trans ((complexity_le_bound (k := 2 * Nat.log2 n + 3) (d := n - (2 * Nat.log2 n + 3))
    (s := n - (3 * Nat.log2 n + 4)) (by omega) (by omega) f).trans ?_) hs
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (mul_comm n _ ▸ mul_bound_le hn)

/-- **Below the window.** For `n ≥ 16`, at most `2 ^ (2 ^ n / 4)` of the `2 ^ (2 ^ n)` truth
tables of functions on `n` inputs are yes-instances of MCSP at threshold `2 ^ n / (5 n)`. -/
theorem ncard_setOf_mem_le (hn : 16 ≤ n) :
    {T : BitString (2 ^ n) | ⟨n, T, 2 ^ n / (5 * n)⟩ ∈ MCSP}.ncard ≤ 2 ^ (2 ^ n / 4) := by
  rw [ncard_setOf_mem]
  exact card_computableFunctions_two_pow_div_five_mul_le hn

/-- For `n ≥ 16`, some truth table of a function on `n` inputs is a no-instance of MCSP at
threshold `2 ^ n / (5 n)`. -/
theorem exists_notMem (hn : 16 ≤ n) : ∃ T : BitString (2 ^ n), ⟨n, T, 2 ^ n / (5 * n)⟩ ∉ MCSP := by
  by_contra! h
  have := ncard_setOf_mem_le hn
  rw [show {T : BitString (2 ^ n) | ⟨n, T, 2 ^ n / (5 * n)⟩ ∈ MCSP} = Set.univ from
      Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card, BitString.card] at this
  exact absurd this (not_le.mpr (Nat.pow_lt_pow_right one_lt_two
    (Nat.div_lt_self (Nat.two_pow_pos n) (by norm_num))))

/-! ### The sharp window -/

/-- **Above the sharp window** [Lupanov1958]. For every `ε > 0` and all large `n`, every truth
table of a function on `n` inputs is a yes-instance of MCSP at every threshold of at least
`(1 + ε) 2 ^ n / n`. -/
theorem eventually_mem (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (T : BitString (2 ^ n)) (s : ℕ), (1 + ε) * 2 ^ n / n ≤ s →
      ⟨n, T, s⟩ ∈ MCSP := by
  obtain ⟨N, hN⟩ := Lupanov.complexity_le ε hε
  exact ⟨N, fun n hn T s hs => by exact_mod_cast (hN n hn _).trans hs⟩

/-- **Below the sharp window** [Shannon1949]. For all large `n`, some truth table of a function
on `n` inputs is a no-instance of MCSP at threshold `2 ^ n / n`. -/
theorem eventually_exists_notMem :
    ∃ N : ℕ, ∀ n ≥ N, ∃ T : BitString (2 ^ n), ⟨n, T, 2 ^ n / n⟩ ∉ MCSP := by
  obtain ⟨N, hN⟩ := Shannon.lt_complexity
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := hN n hn
  refine ⟨truthTable n f, fun h => ?_⟩
  have hle : (complexity interpretation (single f) : ℝ) ≤ (2 ^ n / n : ℕ) :=
    Nat.cast_le.2 (mk_truthTable_mem_iff.1 h)
  exact (hf.trans_le hle).not_ge (by exact_mod_cast Nat.cast_div_le)

end Cslib.MCSP
