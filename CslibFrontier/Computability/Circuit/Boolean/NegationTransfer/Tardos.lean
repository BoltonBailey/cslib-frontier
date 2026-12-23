/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Basic
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Computability.Circuit.Monotone.Tardos.Separation
import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Monotone
import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Transfer
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds

/-!
# An adjacent negation separation from Tardos's language

This is an application of the transfer construction to the monotone slices of
`Cslib.Circuits.Monotone.Tardos.tardosLang`. The seed has polynomial-size Boolean circuits
and a stretched-exponential monotone circuit lower bound. The attached function has a
single output. Its two extra blocks allow us to compare adjacent, feasible NOT budgets.

## Main results

* `Cslib.Circuits.Boolean.NegationTransfer.tardos_negation_separation`:
  for every sufficiently large graph order `n`, let `m = n.choose 2` and `r = Nat.clog 2 m`.
  The attached function has at most `5 * m` inputs and polynomial-size circuits with
  `r + 1` NOTs. Circuits with `r` NOTs exist, and every circuit with at most that many
  NOTs has at least `2 ^ (n.sqrt.sqrt / 2)` gates. For total input length `N`, the exponent
  is at least `N ^ (1 / 8) / 6`, stated using natural powers.

The adjacent-budget statement is an independent application. The cited separation
supplies the seed.

## References

* [É. Tardos, *The Gap Between Monotone and Non-Monotone Circuit Complexity is Exponential*,
  Combinatorica 8(1), 1988, pp. 141–142][Tardos1988]
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

open Cslib.Circuits.Monotone.Tardos

/-- **One more NOT gives polynomial size.** For each graph order `n ≥ 2 ^ 40`, the same
single-output function has polynomial size at budget `r + 1`, admits budget `r`, and
requires stretched-exponential size at every budget at most `r`. The polynomial is in
the total input length. Here `r` is the ceiling of the binary logarithm of the number
of potential edges, and the seed is Tardos's monotone language. -/
theorem tardos_negation_separation :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n : ℕ, 2 ^ 40 ≤ n →
        let m := n.choose 2
        let r := Nat.clog 2 m
        let b := 2 ^ r - 1
        let f := attach b (tardosLang.slice m)
        b + (b + m) ≤ 5 * m ∧
        b + (b + m) ≤ (6 * (n.sqrt.sqrt / 2)) ^ 8 ∧
        (∃ c : Circuit signature (b + (b + m)) 1, c.program.cost notCost = r + 1 ∧
          c.size ≤ p (b + (b + m)) ∧ ∀ x, c.eval interpretation x 0 = f x) ∧
        (∃ c : Circuit signature (b + (b + m)) 1, c.program.cost notCost = r ∧
          ∀ x, c.eval interpretation x 0 = f x) ∧
        (∀ c : Circuit signature (b + (b + m)) 1, c.program.cost notCost ≤ r →
          (∀ x, c.eval interpretation x 0 = f x) → 2 ^ (n.sqrt.sqrt / 2) ≤ c.size) := by
  have hpoly : tardosLang ∈ PPoly := mem_PPolyOn_encBits_iff.mp
    (P_subset_PPolyOn tardosLang_mem_P)
  obtain ⟨k, hk⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hpoly
  refine ⟨fun N => 2 * (k * (N + 1) ^ k) + 100 * (N + 1) ^ 3, by fun_prop, ?_⟩
  intro n hn m r b f
  have hm : 0 < m := Nat.choose_pos (show 2 ≤ n by omega)
  obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp (hk m)
  obtain ⟨⟨d, hd, hsize, heval⟩, small, lower⟩ := adjacent_negation_transfer
    (r := r) (monotone_slice_tardosLang m) hm (Nat.le_pow_clog (by decide) m) c
    (fun x => congrFun (hc x) 0)
  have hlen : b + (b + m) ≤ 5 * m := by
    have hle : 2 ^ r ≤ 2 * m := Nat.pow_clog_le_mul (by decide) hm.ne'
    omega
  refine ⟨hlen, ?_, ⟨d, hd, hsize.trans ?_, heval⟩, small, ?_⟩
  · let t := n.sqrt.sqrt
    have ht : 1024 ≤ t := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hn)
    have hn' : n ≤ (t + 1) ^ 4 := by
      calc
        n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
        _ ≤ ((t + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n.sqrt) 2
        _ = (t + 1) ^ 4 := (pow_mul (t + 1) 2 2).symm
    calc
      b + (b + m) ≤ 5 * m := hlen
      _ ≤ 2 ^ 8 * ((t + 1) ^ 4) ^ 2 :=
        Nat.mul_le_mul (by decide) ((Nat.choose_le_pow n 2).trans (Nat.pow_le_pow_left hn' 2))
      _ = (2 * (t + 1)) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ ≤ (6 * (t / 2)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  · have hbase : m + 1 ≤ b + (b + m) + 1 := by omega
    have haux : b + m + 1 ≤ b + (b + m) + 1 := by omega
    exact Nat.add_le_add
      (Nat.mul_le_mul_left 2 (hs.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hbase k))))
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left haux 3))
  · intro e cost correct
    obtain ⟨a, ha, hbound⟩ := exists_monotone_of_isTest (lower e cost correct)
    exact Nat.lt_succ_iff.mp ((two_pow_lt_size_tardosLang hn ha).trans_le hbound)

-- Already at the first allowed graph order, the exponent is at least 512.
private example : 512 ≤ (2 ^ 40 : ℕ).sqrt.sqrt / 2 := by
  have : 1024 ≤ (2 ^ 40 : ℕ).sqrt.sqrt :=
    Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr le_rfl)
  omega

end Cslib.Circuits.Boolean.NegationTransfer
