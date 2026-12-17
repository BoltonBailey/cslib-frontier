/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Primes.MillerRabin
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.NumberTheory.Primality.RabinMonier
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Nat.Size

/-!
# The Miller–Rabin primality test as a probabilistic program

This file packages the Miller–Rabin test ([KatzLindell2020], Section 9.2.2, locator not verified)
as a probabilistic program with an explicit coin budget, proves the `4⁻ᵗ` fixed-coin error bound
adapted from [Rabin1980] (Theorems 1–2 and Note added in proof) and [Monier1980] (§3, Algorithm 1,
Theorem 4, Theorem 5, Proposition 1, and the prime-power case) via
`ZMod.four_mul_card_isStrongLiar_le`, and derives the `2⁻ᵗ` guarantee of [KatzLindell2020],
Theorem 9.33 (locator not verified): a prime always passes, and a non-prime passes `t` independent
rounds with probability at most `(4 ^ t)⁻¹ ≤ (2 ^ t)⁻¹`. The test is a strict PPT program in the
binary length of the candidate and the number of rounds, given in unary.

The number theory is already in the library and is reused here, not reproved:

* modulo an odd composite `n` the strong liars lie in a proper subgroup of the units
  (`ZMod.exists_subgroup_ne_top_isStrongLiar`), so at most half of the units are strong liars
  (`ZMod.two_mul_card_isStrongLiar_le`), and for `n ≠ 9` at most a quarter are strong liars
  (`ZMod.four_mul_card_isStrongLiar_le`). This also covers odd prime powers, so the test needs no
  perfect-power check, unlike Algorithm 9.44 of [KatzLindell2020] (locator not verified);
* the coRP verifier `Complexity.MillerRabin.verifier` reads `2 |n|` random bits `r`, takes the
  base `1 + (r mod (n - 1))`, declares `n < 2` and even `n ≠ 2` composite deterministically, and
  for odd `n > 2` checks `ZMod.IsStrongLiar n` instead of [Rabin1980]'s original gcd witness
  condition (matching [Monier1980], Algorithm 1 on odd candidates). Whereas [Rabin1980] and
  [Monier1980] analyze a uniform base in `1 ≤ a < n` and state strict `< 1 / 4` (for Rabin's test
  or `n ≠ 9`), here `Complexity.MillerRabin.mul_card_reject_le` absorbs the modular reduction bias
  of the fixed `2 |n|` fair coins against `φ(n) ≤ n - 2`, giving a proved adaptation with a
  non-strict `≤ 4⁻¹` per-round bound that is attained identically at `n = 9`
  (`eval_millerRabinRound_nine`), while the strong liars `±1` yield the matching `(2 / n) ^ t`
  lower bound for odd `n ≥ 3` (`eval_millerRabinTest_ge_two_div_pow`).

A round (`millerRabinRound`) flips the `2 |n|` coins and negates the verifier, so it answers
`true` for "prime". The test (`millerRabinTest`) runs `t` independent rounds and answers "prime"
when all of them do.

## Main definitions

* `Cslib.Crypto.millerRabinRound`: one round on `n`, answering `true` for "prime".
* `Cslib.Crypto.millerRabinTest`: `t` independent rounds on `n`.

## Main results

* `Cslib.Crypto.eval_millerRabinRound_nine`: exact acceptance probability `4⁻¹` for one round on
  `n = 9`.
* `Cslib.Crypto.eval_millerRabinRound_le_quarter_of_not_prime`: proved adaptation of the
  Rabin–Monier per-round bound (`≤ 4⁻¹` for every non-prime `n`).
* `Cslib.Crypto.eval_millerRabinRound_ge_two_div`: `2 / n` lower bound for one round on odd
  `n ≥ 3`.
* `Cslib.Crypto.eval_millerRabinTest_true`: `t` rounds all pass with the `t`-th power of the
  probability that one round passes.
* `Cslib.Crypto.eval_millerRabinTest_of_prime`: a prime always passes.
* `Cslib.Crypto.eval_millerRabinTest_nine`: exact acceptance probability `(4 ^ t)⁻¹` on `n = 9`.
* `Cslib.Crypto.eval_millerRabinTest_le_quarter_pow_of_not_prime`: proved adaptation of the
  Rabin–Monier `t`-round error bound (`≤ (4 ^ t)⁻¹` for every non-prime `n`).
* `Cslib.Crypto.eval_millerRabinTest_le_of_not_prime`: a number that is not prime passes `t`
  rounds with probability at most `2⁻ᵗ` ([KatzLindell2020], Theorem 9.33, locator not verified).
* `Cslib.Crypto.eval_millerRabinTest_ge_two_div_pow`: `((2 : ℝ≥0∞) / n) ^ t` lower bound for odd
  `n ≥ 3`.
* `Cslib.Crypto.isPPTOn_millerRabinTest`: the test is a strict PPT program in `|n|` and `t`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2, Theorem 9.33, Algorithm 9.44 (locators not verified).
* [M. O. Rabin, *Probabilistic algorithm for testing primality*][Rabin1980],
  Theorems 1–2 and Note added in proof.
* [L. Monier, *Evaluation and comparison of two efficient probabilistic primality testing
  algorithms*][Monier1980], §3, Algorithm 1, Theorems 4–5, Proposition 1.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM
open scoped ENNReal

/-- One **Miller–Rabin round** on `n`, answering `true` for "prime". It flips `2 |n|` fair coins
and negates the coRP verifier `Complexity.MillerRabin.verifier`: `2` passes, `0`, `1` and the even
numbers above `2` fail, and an odd `n > 2` passes exactly when the base `1 + (r mod (n - 1))`, for
the coin word `r`, is a strong liar for `n`. -/
@[expose] noncomputable def millerRabinRound (n : ℕ) : ProbComp Bool := do
  let coins ← BitString.sampleList (2 * n.size)
  return !Complexity.MillerRabin.verifier (n, coins)

/-- The **Miller–Rabin test** with `t` rounds: run `t` independent rounds on `n` and answer
"prime" (`true`) when every round does. This is Algorithm 9.44 of [KatzLindell2020] (locator not
verified) without the perfect-power check, which the strong-liar bound makes unnecessary, and with
the base drawn as in `Complexity.MillerRabin.verifier`. -/
@[expose] noncomputable def millerRabinTest (n t : ℕ) : ProbComp Bool := do
  let verdicts ← OracleComp.replicate t (millerRabinRound n)
  return verdicts.all id

/-! ### One round -/

/-- The law of a round: the image of `2 |n|` uniform coins under the negated verifier. -/
theorem eval_millerRabinRound (n : ℕ) :
    ProbComp.eval (millerRabinRound n) =
      (BitString.uniformList (2 * n.size)).map fun coins =>
        !Complexity.MillerRabin.verifier (n, coins) := by
  simp only [millerRabinRound, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  rfl

/-- A round answers `b` with the fraction of coin words on which the verifier answers `!b`. -/
private theorem eval_millerRabinRound_apply (n : ℕ) (b : Bool) :
    ProbComp.eval (millerRabinRound n) b =
      ((Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          Complexity.MillerRabin.verifier (n, List.ofFn r) = !b).card : ℝ≥0∞) /
        2 ^ (2 * n.size) := by
  rw [eval_millerRabinRound, BitString.uniformList_map_apply]
  simp only [Bool.not_eq_eq_eq_not]

/-- The verifier reads `2 |n|` random bits on the input `n`. -/
private theorem eval_two_mul_X_length (n : ℕ) :
    (2 * Polynomial.X : Polynomial ℕ).eval (encNat n).length = 2 * n.size := by
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, encNat_apply,
    Nat.size_eq_bits_len]

/-- On a prime the verifier answers "composite" on no coin word. -/
private theorem verifier_eq_false_of_prime {n : ℕ} (hn : n.Prime) (r : Fin (2 * n.size) → Bool) :
    Complexity.MillerRabin.verifier (n, List.ofFn r) = false := by
  have h := (Complexity.MillerRabin.decidesWithOneSidedError n).2
  rw [eval_two_mul_X_length] at h
  exact h (by simpa using hn) r

/-- A count `c` satisfying `d * c ≤ 2 ^ k` with `d ≠ 0` has probability at most `d⁻¹` out of
`2 ^ k`. -/
private theorem natCast_div_two_pow_le_inv {d c k : ℕ} (hd : d ≠ 0) (h : d * c ≤ 2 ^ k) :
    (c : ℝ≥0∞) / 2 ^ k ≤ (d : ℝ≥0∞)⁻¹ := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ENNReal.div_le_iff (by simp) (by simp)]
  calc (c : ℝ≥0∞) = (d : ℝ≥0∞)⁻¹ * (d * c) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 (ENNReal.natCast_ne_top d), one_mul]
    _ ≤ (d : ℝ≥0∞)⁻¹ * 2 ^ k := by
        gcongr
        exact_mod_cast h

/-- **A prime passes every round.** -/
theorem eval_millerRabinRound_of_prime {n : ℕ} (hn : n.Prime) :
    ProbComp.eval (millerRabinRound n) true = 1 := by
  rw [eval_millerRabinRound_apply, Bool.not_true,
    Finset.filter_true_of_mem fun r _ => verifier_eq_false_of_prime hn r, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_self (by simp) (by simp)

/-- Exact number of `2 * (9 : ℕ).size = 8`-bit coin words on which `verifier` outputs `false`
at `n = 9`. -/
private theorem card_verifier_nine_eq :
    (Finset.univ.filter fun r : Fin (2 * (9 : ℕ).size) → Bool =>
      Complexity.MillerRabin.verifier (9, List.ofFn r) = false).card = 64 := by
  decide

/-- **Exact single-round `n = 9` acceptance probability:** `ProbComp.eval (millerRabinRound 9) true`
equals `4⁻¹`, attaining equality in `eval_millerRabinRound_le_quarter_of_not_prime` via the
`64 / 256` words hitting the strong liars `±1` modulo `9`. -/
theorem eval_millerRabinRound_nine : ProbComp.eval (millerRabinRound 9) true = 4⁻¹ := by
  rw [eval_millerRabinRound_apply, Bool.not_true, card_verifier_nine_eq,
    show (9 : ℕ).size = 4 by decide]
  calc ((64 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (2 * 4)
      = (1 * 64 : ℝ≥0∞) / (4 * 64) := by norm_num
    _ = 1 / 4 := ENNReal.mul_div_mul_right 1 4 (by norm_num) (by norm_num)
    _ = 4⁻¹ := one_div 4

/-- **Per-round Rabin–Monier soundness (fixed-coin adaptation):** every non-prime `n` passes a
single round of `millerRabinRound` with probability at most `4⁻¹`.

This is a proved adaptation of [Rabin1980] (Theorems 1–2 and Note added in proof) and
[Monier1980] (§3, Algorithm 1, Theorem 4, Theorem 5, Proposition 1, and the prime-power case) via
the existing totient bound `ZMod.four_mul_card_isStrongLiar_le` and
`Complexity.MillerRabin.mul_card_reject_le`. Material differences from the papers: [Rabin1980]
checks an extra gcd witness condition and [Monier1980] checks the strong-liar condition directly on
odd candidates, both over a uniform base `1 ≤ a < n` with strict `< 1 / 4` (for Rabin's test or
`n ≠ 9`); here `millerRabinRound` draws `2 |n|` fair coins `r`, tests `1 + r % (n - 1)` when `n`
is odd and `> 2`, handles `n < 2` and even `n ≠ 2` deterministically, absorbs the modular
reduction bias against `φ(n) ≤ n - 2`, and gives non-strict `≤ 4⁻¹` attained at `n = 9`
(`eval_millerRabinRound_nine`). -/
theorem eval_millerRabinRound_le_quarter_of_not_prime {n : ℕ} (hn : ¬ n.Prime) :
    ProbComp.eval (millerRabinRound n) true ≤ 4⁻¹ := by
  by_cases h9 : n = 9
  · subst h9
    exact eval_millerRabinRound_nine.le
  · rw [eval_millerRabinRound_apply, Bool.not_true]
    refine natCast_div_two_pow_le_inv (by norm_num)
      (Complexity.MillerRabin.mul_card_verifier_false_le
        (fun h2 => hn (h2 ▸ Nat.prime_two)) fun hodd h1 => ?_)
    have : NeZero n := ⟨by omega⟩
    exact Complexity.MillerRabin.mul_card_reject_le h1
      (ZMod.four_mul_card_isStrongLiar_le hodd h1 hn h9)

/-- **A number that is not prime passes a round with probability at most `1 / 2`**, obtained from
`eval_millerRabinRound_le_quarter_of_not_prime`. -/
theorem eval_millerRabinRound_le_of_not_prime {n : ℕ} (hn : ¬ n.Prime) :
    ProbComp.eval (millerRabinRound n) true ≤ 2⁻¹ :=
  (eval_millerRabinRound_le_quarter_of_not_prime hn).trans (by norm_num)

/-- For every odd `n ≥ 3`, strong liars `1` and `n - 1` pass one Miller–Rabin round, so
`millerRabinRound n` passes with probability at least `2 / n`. -/
theorem eval_millerRabinRound_ge_two_div {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    (2 : ℝ≥0∞) / n ≤ ProbComp.eval (millerRabinRound n) true := by
  have hN : 0 < n - 1 := by omega
  have hcard := Complexity.MillerRabin.card_millerRabin_verifier_ge hodd h3
  have hsq : n * (n - 1) < 2 ^ (2 * n.size) := by
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hle : n * n ≤ 2 ^ (2 * n.size) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul hlt.le hlt.le
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hle
  have hq : n ≤ 2 ^ (2 * n.size) / (n - 1) := (Nat.le_div_iff_mul_le hN).mpr hsq.le
  have hmul : 2 ^ (2 * n.size) ≤ (2 ^ (2 * n.size) / (n - 1)) * n := by
    have hdiv := Nat.div_add_mod (2 ^ (2 * n.size)) (n - 1)
    have hmod := Nat.mod_lt (2 ^ (2 * n.size)) hN
    rw [mul_comm (n - 1)] at hdiv
    have hmul_n : (2 ^ (2 * n.size) / (n - 1)) * n =
        (2 ^ (2 * n.size) / (n - 1)) * (n - 1) + 2 ^ (2 * n.size) / (n - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  rw [eval_millerRabinRound_apply, Bool.not_true,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
    mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have hnat : 2 * 2 ^ (2 * n.size) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card * n :=
    calc 2 * 2 ^ (2 * n.size) ≤ 2 * ((2 ^ (2 * n.size) / (n - 1)) * n) :=
          Nat.mul_le_mul_left 2 hmul
      _ = 2 * (2 ^ (2 * n.size) / (n - 1)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hcard
  rw [mul_comm _ n] at hnat
  exact_mod_cast hnat

/-! ### Independent rounds -/

/-- The law of the test: the image of `t` independent rounds under `List.all`. -/
private theorem eval_millerRabinTest (n t : ℕ) :
    ProbComp.eval (millerRabinTest n t) =
      (ProbComp.eval (OracleComp.replicate t (millerRabinRound n))).map fun verdicts =>
        verdicts.all id := by
  simp only [millerRabinTest, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- **`t` rounds all pass** with the `t`-th power of the probability that one round passes. -/
theorem eval_millerRabinTest_true (n t : ℕ) :
    ProbComp.eval (millerRabinTest n t) true = ProbComp.eval (millerRabinRound n) true ^ t := by
  have hall : (fun verdicts : List Bool => verdicts.all id) ⁻¹' {true} =
      {verdicts | ∀ b ∈ verdicts, id b = true} := Set.ext fun _ => by simp
  have hone : {b : Bool | id b = true} = {true} := Set.ext fun _ => by simp
  rw [eval_millerRabinTest, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    hall, ProbComp.toOuterMeasure_replicate_forall, hone, PMF.toOuterMeasure_apply_singleton]

/-- **A prime always passes the test** ([KatzLindell2020], Theorem 9.33, locator not verified). -/
theorem eval_millerRabinTest_of_prime {n : ℕ} (hn : n.Prime) (t : ℕ) :
    ProbComp.eval (millerRabinTest n t) true = 1 := by
  rw [eval_millerRabinTest_true, eval_millerRabinRound_of_prime hn, one_pow]

/-- **Exact `t`-round `n = 9` acceptance probability:** `ProbComp.eval (millerRabinTest 9 t) true =
(4 ^ t)⁻¹`, attaining equality in `eval_millerRabinTest_le_quarter_pow_of_not_prime` at `n = 9`. -/
theorem eval_millerRabinTest_nine (t : ℕ) :
    ProbComp.eval (millerRabinTest 9 t) true = (4 ^ t)⁻¹ := by
  rw [eval_millerRabinTest_true, eval_millerRabinRound_nine, ENNReal.inv_pow]

/-- **`t`-round Rabin–Monier soundness (fixed-coin adaptation):** every non-prime `n` passes `t`
independent rounds of `millerRabinTest` with probability at most `(4 ^ t)⁻¹`.

This is a proved adaptation of [Rabin1980] (Theorems 1–2 and Note added in proof) and
[Monier1980] (§3, Algorithm 1, Theorem 4, Theorem 5, Proposition 1, and the prime-power case) via
the existing totient bound `ZMod.four_mul_card_isStrongLiar_le`, derived by powering the
per-round bound `eval_millerRabinRound_le_quarter_of_not_prime` across `t` independent rounds.
Unlike [Rabin1980]'s gcd witness and [Monier1980]'s uniform base `1 ≤ a < n` on odd composites,
each round uses `2 |n|` fair coins with `1 + r % (n - 1)`, handles `n < 2` and evens
deterministically, and yields a non-strict bound attained at `n = 9`
(`eval_millerRabinTest_nine`). -/
theorem eval_millerRabinTest_le_quarter_pow_of_not_prime {n : ℕ} (hn : ¬ n.Prime) (t : ℕ) :
    ProbComp.eval (millerRabinTest n t) true ≤ (4 ^ t)⁻¹ := by
  rw [eval_millerRabinTest_true, ENNReal.inv_pow]
  exact pow_le_pow_left (eval_millerRabinRound_le_quarter_of_not_prime hn) t

/-- **A composite passes `t` rounds with probability at most `2⁻ᵗ`** ([KatzLindell2020],
Theorem 9.33, locator not verified), derived directly from
`eval_millerRabinTest_le_quarter_pow_of_not_prime`. The bound holds for every `n` that is not
prime, including `0` and `1`. -/
theorem eval_millerRabinTest_le_of_not_prime {n : ℕ} (hn : ¬ n.Prime) (t : ℕ) :
    ProbComp.eval (millerRabinTest n t) true ≤ (2 ^ t)⁻¹ :=
  (eval_millerRabinTest_le_quarter_pow_of_not_prime hn t).trans (by
    gcongr
    norm_num)

/-- For every odd `n ≥ 3` and every `t`, `millerRabinTest n t` passes with probability at least
`((2 : ℝ≥0∞) / n) ^ t`. -/
theorem eval_millerRabinTest_ge_two_div_pow {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) (t : ℕ) :
    ((2 : ℝ≥0∞) / n) ^ t ≤ ProbComp.eval (millerRabinTest n t) true := by
  rw [eval_millerRabinTest_true]
  exact pow_le_pow_left (eval_millerRabinRound_ge_two_div hodd h3) t

/-! ### Efficiency -/

/-- A round is a strict PPT program in the binary length of `n`. -/
theorem isPPTOn_millerRabinRound : Probability.IsPPTOn encNat encBool millerRabinRound := by
  have := Complexity.MillerRabin.verifier_polyTime
  have := ComputableInPolyTime.binary_size
  realize_ppt [millerRabinRound]

/-- **The test is a strict PPT program** in the binary length of `n` and the number of rounds
`t`, given in unary. -/
theorem isPPTOn_millerRabinTest :
    Probability.IsPPTOn (encProd encNat encUnary) encBool
      fun x : ℕ × ℕ => millerRabinTest x.1 x.2 := by
  have := isPPTOn_millerRabinRound
  realize_ppt [millerRabinTest]

end Cslib.Crypto
