/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Size

/-!
# Coin-word base sampling for randomized primality tests

Randomized primality verifiers such as Miller–Rabin
(`CslibFrontier.Computability.Complexity.Problems.Primes.MillerRabin`) and Solovay–Strassen
(`CslibFrontier.Computability.Complexity.Problems.Primes.SolovayStrassen`) read a random word `r`
of `2 |n|` bits on an odd candidate `n > 2`, form the base `1 + (ofBits r mod (n - 1))` in
`[1, n - 1]`, and accept `n` as composite when a round test `round n a` fails.

Reducing a uniform `2 |n|`-bit word modulo `n - 1` hits each residue `v < n - 1` at least
`2 ^ (2 |n|) / (n - 1)` times and at most `2 ^ (2 |n|) / (n - 1) + 1` times. Because
`2 ^ (2 |n|) ≥ n ^ 2`, the modular-reduction bias is absorbed whenever
`c * #{v < n - 1 | p v = true} ≤ n - 2` (`mul_card_filter_ofBits_mod_le`, yielding
`c * #{r | p (ofBits r % (n - 1)) = true} ≤ 2 ^ (2 |n|)` for all `c : ℕ`). Wrapping any round test
with one-sided error on odd primes and at most `(n - 2) / 2` passing bases on odd composites yields
a `DecidesWithOneSidedError` verifier for `{n | ¬ n.Prime}` (`decidesWithOneSidedError_of_round`).

## Main results

* `Cslib.Complexity.Primes.card_filter_ofBits_mod_eq_ge`: lower bound `2 ^ k / N` on the number
  of `k`-bit words reducing to a residue `v < N` modulo `N`.
* `Cslib.Complexity.Primes.mul_card_filter_ofBits_mod_le`: modular-reduction bias absorption for
  `2 |n|`-bit words reduced modulo `n - 1`.
* `Cslib.Complexity.Primes.mul_card_roundVerifier_false_le`: extends a `c`-multiplier rejection
  bound on odd `n > 1` to the full non-prime verifier wrapping a round test.
* `Cslib.Complexity.Primes.decidesWithOneSidedError_of_round`: generic `DecidesWithOneSidedError`
  theorem for non-prime verifiers built from an odd-modulus round test.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.Primes

private theorem card_filter_ofBits_mod_eq (k : ℕ) {N v : ℕ} (hv : v < N) :
    (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v).card =
      (2 ^ k).count (· ≡ v [MOD N]) := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun r _ => ofBits (List.ofFn r))
    (fun r hr => Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by rw [ofBits_ofFn]; exact (BitString.equivFin k r).isLt),
       by rw [Nat.ModEq, Nat.mod_eq_of_lt hv]; exact (Finset.mem_filter.1 hr).2⟩)
    (fun r₁ _ r₂ _ h => (BitString.equivFin k).injective
      (Fin.ext (by simpa only [ofBits_ofFn] using h)))
    (fun x hx => ⟨(BitString.equivFin k).symm
        ⟨x, Finset.mem_range.1 (Finset.mem_filter.1 hx).1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa only [ofBits_ofFn, Equiv.apply_symm_apply, Nat.ModEq,
          Nat.mod_eq_of_lt hv] using (Finset.mem_filter.1 hx).2⟩,
      by simp only [ofBits_ofFn, Equiv.apply_symm_apply]⟩)

/-- Among the words of `k` bits, at most `#S * (2 ^ k / N + 1)` have binary value modulo `N` in
`S`. -/
private theorem card_filter_ofBits_mod_mem_le {k N : ℕ} (hN : 0 < N) (S : Finset ℕ) :
    (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N ∈ S).card ≤
      (2 ^ k / N + 1) * S.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun r => ofBits (List.ofFn r) % N)
    (fun r hr => (Finset.mem_filter.1 hr).2) _ fun v hvS => ?_
  rw [Finset.filter_filter]
  by_cases hv : v < N
  · have hfilt : (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N ∈ S ∧ ofBits (List.ofFn r) % N = v) =
        Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hvS, h⟩⟩
    rw [hfilt, card_filter_ofBits_mod_eq k hv, Nat.count_modEq_card (2 ^ k) hN v]
    split_ifs <;> omega
  · have hempty : (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N ∈ S ∧ ofBits (List.ofFn r) % N = v) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨_, heq⟩
      exact hv (heq ▸ Nat.mod_lt _ hN)
    rw [hempty]
    simp

/-- Among the words of `k` bits, at least `2 ^ k / N` have binary value modulo `N` equal to `v`
for `v < N`. -/
theorem card_filter_ofBits_mod_eq_ge {k N v : ℕ} (hv : v < N) :
    2 ^ k / N ≤ (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v).card := by
  rw [card_filter_ofBits_mod_eq k hv, Nat.count_modEq_card (2 ^ k) (Nat.zero_lt_of_lt hv) v]
  split_ifs <;> omega

private theorem succ_mul_pred_le {Q N : ℕ} (h : N - 1 ≤ Q) : (Q + 1) * (N - 1) ≤ Q * N := by
  rcases N with _ | N
  · simp
  · rw [Nat.add_sub_cancel] at h ⊢
    nlinarith

/-- For `1 < n`, any `c : ℕ`, and any predicate `p : ℕ → Bool` with
`c * #{v < n - 1 | p v = true} ≤ n - 2`, `c` times the number of `2 * n.size`-bit words reducing
modulo `n - 1` into `{v | p v = true}` is at most `2 ^ (2 * n.size)` (holding trivially at
`c = 0`, and corresponding to `(n - 2) / c` and `2 ^ (2 * n.size) / c` for `c > 0`). The
modular-reduction bias is absorbed because `2 ^ (2 * n.size) ≥ n ^ 2`. -/
theorem mul_card_filter_ofBits_mod_le {c n : ℕ} (h1 : 1 < n) {p : ℕ → Bool}
    (hle : c * ((Finset.range (n - 1)).filter fun v => p v = true).card ≤ n - 2) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      p (ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size) := by
  set N := n - 1
  have hN : 0 < N := by omega
  set S := (Finset.range N).filter fun v => p v = true
  have hsub : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      p (ofBits (List.ofFn r) % N) = true) ⊆
      Finset.univ.filter fun r : Fin (2 * n.size) → Bool => ofBits (List.ofFn r) % N ∈ S := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_range] at hr ⊢
    exact ⟨Nat.mod_lt _ hN, hr⟩
  have hcount := (Finset.card_le_card hsub).trans (card_filter_ofBits_mod_mem_le hN S)
  have hsq : N * N ≤ 2 ^ (2 * n.size) := by
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hQ : N - 1 ≤ 2 ^ (2 * n.size) / N := by
    rw [Nat.le_div_iff_mul_le hN]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans hsq
  calc c * _ ≤ c * ((2 ^ (2 * n.size) / N + 1) * S.card) := Nat.mul_le_mul_left c hcount
    _ = (2 ^ (2 * n.size) / N + 1) * (c * S.card) := by ring
    _ ≤ (2 ^ (2 * n.size) / N + 1) * (N - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ (2 * n.size) / N * N := succ_mul_pred_le hQ
    _ ≤ 2 ^ (2 * n.size) := Nat.div_mul_le_self _ _

/-- For any `n ≠ 2`, a `c`-multiplier rejection bound on odd `n > 1` extends directly to the
non-prime verifier wrapping a round predicate `round` (which accepts, so never outputs `false`, on
`n < 2` or even `n > 2`). -/
theorem mul_card_roundVerifier_false_le {c n : ℕ} {round : ℕ → ℕ → Bool} (h2 : n ≠ 2)
    (hodd_bound : Odd n → 1 < n → c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      round n (1 + ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size)) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      (if n < 2 then true else if n % 2 = 0 then n != 2
        else !round n (1 + ofBits (List.ofFn r) % (n - 1))) = false).card ≤ 2 ^ (2 * n.size) := by
  by_cases hodd : n < 2 ∨ n % 2 = 0
  · have hempty : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        (if n < 2 then true else if n % 2 = 0 then n != 2
          else !round n (1 + ofBits (List.ofFn r) % (n - 1))) = false) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun r _ => ?_
      rcases hodd with h | h <;> simp [h, h2]
    rw [hempty]
    simp
  · rw [not_or, not_lt] at hodd
    have heq : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        (if n < 2 then true else if n % 2 = 0 then n != 2
          else !round n (1 + ofBits (List.ofFn r) % (n - 1))) = false) =
        Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          round n (1 + ofBits (List.ofFn r) % (n - 1)) = true := by
      refine Finset.filter_congr fun r _ => ?_
      simp only [show ¬ n < 2 by omega, hodd.2, ite_false, Bool.not_eq_false']
    rw [heq]
    exact hodd_bound (Nat.odd_iff.2 (by omega)) (by omega)

/-- Any round test `round : ℕ → ℕ → Bool` that passes every base `a ∈ [1, n - 1]` for odd primes
`n` and passes at most `(n - 2) / 2` bases in `[1, n - 1]` for odd composites `n` yields a
one-sided-error non-prime verifier reading `2 |n|` random bits. -/
theorem decidesWithOneSidedError_of_round {round : ℕ → ℕ → Bool}
    (hcomp : ∀ n, Odd n → 1 < n → ¬ n.Prime →
      2 * ((Finset.range (n - 1)).filter fun v => round n (1 + v) = true).card ≤ n - 2)
    (hprime : ∀ n, n.Prime → Odd n → ∀ a, 1 ≤ a → a < n → round n a = true) :
    DecidesWithOneSidedError encNat (2 * Polynomial.X)
      (fun x => if x.1 < 2 then true else if x.1 % 2 = 0 then x.1 != 2
        else !round x.1 (1 + ofBits x.2 % (x.1 - 1)))
      {n | ¬ n.Prime} := by
  intro n
  have hlen : (2 * Polynomial.X : Polynomial ℕ).eval (encNat n).length = 2 * n.size := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, encNat_apply,
      Nat.size_eq_bits_len]
  rw [hlen]
  refine ⟨fun hn => ?_, fun hn r => ?_⟩
  · simp only [PromiseProblem.yes_ofSet, Set.mem_ofPred_eq] at hn
    have hsplit := acceptCount_add_card_filter_eq_false
      (V := fun x : ℕ × List Bool => if x.1 < 2 then true else if x.1 % 2 = 0 then x.1 != 2
        else !round x.1 (1 + ofBits x.2 % (x.1 - 1)))
      (a := n) (n := 2 * n.size)
    dsimp only at hsplit
    suffices hrej : 2 * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        (if n < 2 then true else if n % 2 = 0 then n != 2
          else !round n (1 + ofBits (List.ofFn r) % (n - 1))) = false).card ≤
          2 ^ (2 * n.size) by omega
    exact mul_card_roundVerifier_false_le (fun h2 => hn (h2 ▸ Nat.prime_two)) fun hodd h1 =>
      mul_card_filter_ofBits_mod_le (p := fun v => round n (1 + v)) h1 (hcomp n hodd h1 hn)
  · simp only [PromiseProblem.no_ofSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hn
    have h1 := hn.one_lt
    rcases hn.eq_two_or_odd with h2 | hodd
    · simp [h2]
    · have hN : 0 < n - 1 := by omega
      simp only [show ¬ n < 2 by omega, hodd, ite_false, one_ne_zero, Bool.not_eq_false']
      exact hprime n hn (Nat.odd_iff.2 hodd) _ (by omega)
        (by have := Nat.mod_lt (ofBits (List.ofFn r)) hN; omega)

end Cslib.Complexity.Primes
