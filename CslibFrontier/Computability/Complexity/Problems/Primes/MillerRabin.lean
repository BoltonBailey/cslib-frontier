/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Foundations.NumberTheory.Primality.StrongLiars
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Complexity.Problems.Primes.BaseSampling
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.FinsetCard

/-!
# The Miller–Rabin test: PRIMES is in coRP

The Miller–Rabin test [Rabin][Rabin1980] is a polynomial-time verifier that puts the non-primes
(the composite numbers, `0` and `1`), given in binary, in `RP`, and so the primes in `coRP`. On an
odd `n > 2` it reads a random word `r` of `2 |n|` bits, where `|n|` is the length of the binary
encoding of `n`. It takes the base `a = 1 + (value of r mod (n - 1))`, in `[1, n - 1]`, and
accepts, declaring `n` composite, when `a` is not a strong liar for `n` (`ZMod.IsStrongLiar`).
Numbers below `2` and even numbers other than `2` are accepted outright, and `2` is rejected.

* A prime is never accepted: modulo a prime every nonzero residue is a strong liar
  (`ZMod.isStrongLiar_of_prime`).
* An odd composite `n` is accepted on at least half of the random words. At most `φ(n) / 2 ≤
  (n - 2) / 2` residues are strong liars (`ZMod.two_mul_card_isStrongLiar_le`), and each residue
  modulo `n - 1` is hit by at most `2 ^ (2 |n|) / (n - 1) + 1` words. The bias from reducing a
  random word modulo `n - 1` is absorbed because `2 ^ (2 |n|) ≥ n ^ 2`.

The test `MillerRabin.passes m a` checks the strong-liar condition for the base `a` modulo `m + 1`
without computing the decomposition `m = 2 ^ s * t`, `t` odd: it scans every `j < |m|` with
`2 ^ j ∣ m` and accepts when `m / 2 ^ j` is odd and `a ^ (m / 2 ^ j) ≡ 1`, or when `j > 0` and
`a ^ (m / 2 ^ j) ≡ -1`. Each round shifts `e = m >>> j` (`m / 2 ^ j`), checks `e <<< j = m`
(`2 ^ j ∣ m`), and evaluates `Nat.powMod a e (m + 1)` once by repeated squaring modulo `m + 1`
(certified in polynomial time by `Turing.MultiTapeTM.ComputableInPolyTime.binary_powMod`).

Membership of the primes in `coRP` already follows from the AKS theorem: `primes_mem_P` (PRIMES is
in `P`) with `P_subset_coRP`. The point of this file is the explicit randomized verifier and its
error analysis, which are independent of AKS.

## Main definitions

* `Cslib.Complexity.MillerRabin.passes`: one Miller–Rabin round for the candidate `m + 1`.
* `Cslib.Complexity.MillerRabin.verifier`: the one-sided-error verifier for the non-primes.

## Main results

* `Cslib.Complexity.MillerRabin.passes_eq_true_iff`: a round passes exactly on strong liars.
* `Cslib.Complexity.MillerRabin.verifier_polyTime`: the verifier runs in polynomial time.
* `Cslib.Complexity.MillerRabin.mul_card_reject_le`,
  `Cslib.Complexity.MillerRabin.mul_card_verifier_false_le`: generic `c`-parameterized rejection
  count bounds from strong-liar counts.
* `Cslib.Complexity.MillerRabin.card_millerRabin_verifier_ge`: lower bound on coin words for
  which `verifier` outputs `false` via strong liars `1` and `n - 1`.
* `Cslib.Complexity.MillerRabin.decidesWithOneSidedError`: the verifier decides the non-primes
  with one-sided error, using `2 |n|` random bits.
* `Cslib.Complexity.MillerRabin.primes_mem_coRP`: the primes are in `coRP`.

## References

* [M. O. Rabin, *Probabilistic algorithm for testing primality*][Rabin1980]
* [R. Motwani, P. Raghavan, *Randomized Algorithms*][MotwaniRaghavan95]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.MillerRabin

/-- One **Miller–Rabin round** for the candidate `m + 1` with base `a`: some `j < |m|` with
`2 ^ j ∣ m` has `m / 2 ^ j` odd and `a ^ (m / 2 ^ j) ≡ 1`, or `j > 0` and `a ^ (m / 2 ^ j) ≡ -1`,
modulo `m + 1`. For `m > 0` this holds exactly when `a` is a strong liar for `m + 1`
(`passes_eq_true_iff`). -/
@[expose] def passes (m a : ℕ) : Bool :=
  (List.range m.size).any fun j =>
    let e := m >>> j
    e <<< j == m &&
      let r := Nat.powMod a e (m + 1)
      (e % 2 == 1 && r == 1) || (0 < j && r == m)

/-- The **Miller–Rabin verifier** for the non-primes. It accepts `n < 2` and even `n ≠ 2`,
rejects `2`, and on an odd `n > 2` accepts exactly when the base `1 + (ofBits r mod (n - 1))` fails
the round. -/
@[expose] def verifier (x : ℕ × List Bool) : Bool :=
  if x.1 < 2 then true
  else if x.1 % 2 = 0 then x.1 != 2
  else !passes (x.1 - 1) (1 + ofBits x.2 % (x.1 - 1))

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

/-- A Miller–Rabin round is computable in polynomial time. -/
theorem passes_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => passes p.1 p.2) (encProd encNat encNat) encBool := by
  have hbeq (m j : ℕ) : (m / 2 ^ j * 2 ^ j == m) = (m % 2 ^ j == 0) :=
    Bool.eq_iff_iff.mpr <| by
      simp only [beq_iff_eq, ← Nat.dvd_iff_div_mul_eq, Nat.dvd_iff_mod_eq_zero]
  have heq : (fun p : ℕ × ℕ => passes p.1 p.2) = fun p =>
      (List.range p.1.size).any fun j =>
        p.1 % 2 ^ j == 0 &&
          ((p.1 / 2 ^ j % 2 == 1 && p.2 ^ (p.1 / 2 ^ j) % (p.1 + 1) == 1) ||
            (0 < j && p.2 ^ (p.1 / 2 ^ j) % (p.1 + 1) == p.1)) := by
    funext p
    simp only [passes, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hbeq, Nat.powMod_def]
  rw [heq]
  refine ComputableInPolyTime.anyWithInput (encA := encUnary) (by polytime) ?_
  have _ : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => q.1.2 ^ (q.1.1 / 2 ^ q.2) % (q.1.1 + 1))
      (encProd (encProd encNat encNat) encUnary) encNat :=
    ComputableInPolyTime.binary_powMod (by polytime) (by polytime) (by polytime)
      fun _ => Nat.succ_pos _
  polytime

/-- The Miller–Rabin verifier is computable in polynomial time. -/
theorem verifier_polyTime :
    ComputableInPolyTime verifier (encProd encNat encBits) encBool := by
  have _ := passes_polyTime
  polytime [verifier]

private theorem pow_mod_eq_one_iff {m a e : ℕ} (hm : 0 < m) :
    a ^ e % (m + 1) = 1 ↔ (a : ZMod (m + 1)) ^ e = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (m + 1)), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]

private theorem pow_mod_eq_neg_one_iff {m a e : ℕ} :
    a ^ e % (m + 1) = m ↔ (a : ZMod (m + 1)) ^ e = -1 := by
  have hm : ((m : ℕ) : ZMod (m + 1)) = -1 := ZMod.natCast_self_sub_one (m + 1)
  rw [← hm, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.lt_succ_self m)]

/-- For `m > 0`, a Miller–Rabin round for `m + 1` passes exactly on the strong liars. -/
theorem passes_eq_true_iff {m a : ℕ} (hm : 0 < m) :
    passes m a = true ↔ ZMod.IsStrongLiar (m + 1) (a : ZMod (m + 1)) := by
  rw [ZMod.isStrongLiar_iff, Nat.add_sub_cancel]
  set s := m.factorization 2 with hs
  set t := ordCompl[2] m with ht
  have hst : 2 ^ s * t = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have htodd : t % 2 = 1 := Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two hm.ne')
  have hdvd : ∀ j, m / 2 ^ j * 2 ^ j = m ↔ j ≤ s := fun j => by
    rw [← Nat.dvd_iff_div_mul_eq]
    exact Nat.prime_two.pow_dvd_iff_le_factorization hm.ne'
  have hdiv : ∀ j ≤ s, m / 2 ^ j = 2 ^ (s - j) * t := fun j hj => by
    rw [← hst, show s = (s - j) + j by omega, pow_add, Nat.add_sub_cancel,
      Nat.mul_assoc, Nat.mul_comm (2 ^ j), ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  have hodd : ∀ j ≤ s, m / 2 ^ j % 2 = 1 ↔ j = s := fun j hj => by
    rw [hdiv j hj]
    rcases Nat.eq_zero_or_pos (s - j) with h | h
    · rw [h, pow_zero, one_mul]
      exact ⟨fun _ => by omega, fun _ => htodd⟩
    · obtain ⟨u, hu⟩ : ∃ u, s - j = u + 1 := ⟨s - j - 1, by omega⟩
      rw [hu, pow_succ, Nat.mul_comm (2 ^ u) 2, Nat.mul_assoc, Nat.mul_mod_right]
      omega
  have hsize : s < m.size :=
    Nat.lt_size.2 ((Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos 2 hm.ne')).trans_eq hst)
  have hdivs : m / 2 ^ s = t := by rw [hdiv s le_rfl, Nat.sub_self, pow_zero, one_mul]
  simp only [passes, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.powMod_def,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, hj, (⟨hjodd, h⟩ | ⟨hj0, h⟩)⟩ <;> have hjs := (hdvd j).1 hj
    · obtain rfl := (hodd j hjs).1 hjodd
      exact .inl (by rwa [hdivs, pow_mod_eq_one_iff hm] at h)
    · exact .inr ⟨s - j, by omega, by rwa [hdiv j hjs, pow_mod_eq_neg_one_iff] at h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · refine ⟨s, hsize, (hdvd s).2 le_rfl, Or.inl ⟨(hodd s le_rfl).2 rfl, ?_⟩⟩
      rwa [hdivs, pow_mod_eq_one_iff hm]
    · refine ⟨s - i, by omega, (hdvd _).2 (by omega), Or.inr ⟨by omega, ?_⟩⟩
      rwa [hdiv _ (by omega), show s - (s - i) = i by omega, pow_mod_eq_neg_one_iff]

private theorem card_filter_passes_le_card_isStrongLiar {n : ℕ} [NeZero n] (h1 : 1 < n) :
    ((Finset.range (n - 1)).filter fun v => passes (n - 1) (1 + v) = true).card ≤
      (Finset.univ.filter (ZMod.IsStrongLiar n)).card := by
  have hN : 0 < n - 1 := by omega
  have hnN : n - 1 + 1 = n := by omega
  refine Finset.card_le_card_of_injOn (fun v => ((1 + v : ℕ) : ZMod n)) ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have := (passes_eq_true_iff hN).1 hv.2
    rwa [hnN] at this
  · intro v hv w hw h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv hw
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    omega

/-- Given a strong-liar bound `c * |StrongLiars(n)| ≤ φ(n)` for `n > 1`, `c` times the number of
random words passing `passes (n - 1)` is at most `2 ^ (2 * n.size)` (holding vacuously at `c = 0`,
and forcing `c ≤ 1` when `n` is prime). -/
theorem mul_card_reject_le {c n : ℕ} [NeZero n] (h1 : 1 < n)
    (hliar : c * (Finset.univ.filter (ZMod.IsStrongLiar n)).card ≤ n.totient) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      passes (n - 1) (1 + ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size) := by
  classical
  by_cases hp : n.Prime
  · have : Fact n.Prime := ⟨hp⟩
    have hsub_u : Finset.univ.erase (0 : ZMod n) ⊆ Finset.univ.filter (ZMod.IsStrongLiar n) :=
      fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ZMod.isStrongLiar_of_prime (Finset.ne_of_mem_erase ha)⟩
    have hcard_ge : n - 1 ≤ (Finset.univ.filter (ZMod.IsStrongLiar n)).card := by
      finset_card [ZMod.card n]
    have hc1 : c ≤ 1 := by
      have htot := Nat.totient_prime hp
      have hpos : 0 < n - 1 := by omega
      nlinarith
    calc c * _ ≤ 1 * (Finset.univ : Finset (Fin (2 * n.size) → Bool)).card :=
          Nat.mul_le_mul hc1 (Finset.card_filter_le _ _)
      _ = 2 ^ (2 * n.size) := by simp
  · refine Primes.mul_card_filter_ofBits_mod_le (p := fun v => passes (n - 1) (1 + v)) h1 ?_
    have hlt := Nat.totient_lt n h1
    have hne : n.totient ≠ n - 1 := fun h => hp ((Nat.totient_eq_iff_prime (by omega)).1 h)
    calc c * _ ≤ c * (Finset.univ.filter (ZMod.IsStrongLiar n)).card :=
          Nat.mul_le_mul_left c (card_filter_passes_le_card_isStrongLiar h1)
      _ ≤ n.totient := hliar
      _ ≤ n - 2 := by omega

/-- For any `n ≠ 2`, a `c`-multiplier rejection bound on odd `n > 1` extends directly to
`verifier` (which accepts, so never outputs `false`, on `n < 2` or even `n > 2`). -/
theorem mul_card_verifier_false_le {c n : ℕ} (h2 : n ≠ 2)
    (hodd_bound : Odd n → 1 < n → c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      passes (n - 1) (1 + ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size)) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false).card ≤ 2 ^ (2 * n.size) :=
  Primes.mul_card_roundVerifier_false_le (round := fun n a => passes (n - 1) a) h2 hodd_bound

/-- For every odd `n ≥ 3`, strong liars `1` and `n - 1` give at least `2 * (2 ^ (2 * n.size) /
(n - 1))` coin words on which `verifier` outputs `false`. -/
theorem card_millerRabin_verifier_ge {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    2 * (2 ^ (2 * n.size) / (n - 1)) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        verifier (n, List.ofFn r) = false).card := by
  have hN : 0 < n - 1 := by omega
  have h2lt : n - 2 < n - 1 := by omega
  have h0ne : (0 : ℕ) ≠ n - 2 := by omega
  let S0 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = 0
  let S2 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = n - 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro r hr0 hr2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr0 hr2
    exact h0ne (hr0.symm.trans hr2)
  have hsub : S0 ∪ S2 ⊆ Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [verifier, ite_eq_right (by omega), ite_eq_right (Nat.odd_iff.1 hodd ▸ by decide)]
    simp only [Bool.not_eq_false']
    rw [passes_eq_true_iff hN, Nat.sub_add_cancel (by omega)]
    rcases Finset.mem_union.1 hr with hr0 | hr2
    · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr0
      rw [hr0, add_zero, Nat.cast_one]
      exact ZMod.one_isStrongLiar
    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      have : NeZero n := ⟨by omega⟩
      rw [hr2, show 1 + (n - 2) = n - 1 by omega, ZMod.natCast_self_sub_one n]
      exact ZMod.neg_one_isStrongLiar hodd
  have hc : S0.card + S2.card ≤ (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [two_mul]
  exact (Nat.add_le_add
    (Primes.card_filter_ofBits_mod_eq_ge (k := 2 * n.size) hN)
    (Primes.card_filter_ofBits_mod_eq_ge (k := 2 * n.size) h2lt)).trans hc

/-- **The Miller–Rabin test** decides the non-primes with one-sided error, reading `2 |n|` random
bits on the input `n`: `0`, `1` and even composites are always accepted, an odd composite is
accepted on at least half of the random words, and a prime on none. -/
theorem decidesWithOneSidedError :
    DecidesWithOneSidedError encNat (2 * Polynomial.X) verifier {n | ¬ n.Prime} := by
  refine Primes.decidesWithOneSidedError_of_round (round := fun n a => passes (n - 1) a)
    (fun n hodd h1 hn => ?_) (fun n hp _ a ha1 han => ?_)
  · have : NeZero n := ⟨by omega⟩
    have hlt := Nat.totient_lt n h1
    have hne : n.totient ≠ n - 1 := fun h => hn ((Nat.totient_eq_iff_prime (by omega)).1 h)
    calc 2 * _ ≤ 2 * (Finset.univ.filter (ZMod.IsStrongLiar n)).card :=
          Nat.mul_le_mul_left 2 (card_filter_passes_le_card_isStrongLiar h1)
      _ ≤ n.totient := ZMod.two_mul_card_isStrongLiar_le hodd h1 hn
      _ ≤ n - 2 := by omega
  · have : Fact n.Prime := ⟨hp⟩
    have hN : 0 < n - 1 := by omega
    rw [passes_eq_true_iff hN, Nat.sub_add_cancel hp.pos]
    apply ZMod.isStrongLiar_of_prime
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)

/-- **PRIMES is in coRP**, by the Miller–Rabin test. This membership also follows from AKS
(`primes_mem_P` with `P_subset_coRP`); this proof uses only the randomized verifier. -/
theorem primes_mem_coRP : {n : ℕ | n.Prime} ∈ coRP encNat := by
  rw [mem_coRP, Set.compl_ofPred]
  exact ⟨_, _, verifier_polyTime, decidesWithOneSidedError⟩

end Cslib.Complexity.MillerRabin
