/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingUpper
import CslibFrontier.Foundations.NumberTheory.Mertens
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Dyadic Prime-Counting Bounds (Rosser–Schoenfeld 1962)

Elementary, unconditional formalization of Rosser and Schoenfeld's explicit dyadic prime-counting
bounds [RosserSchoenfeld1962] (Section 3, Theorem 2, Corollary 3, eqs. (3.8)–(3.9), p. 69) via
Chebyshev's 30-identity (`U(x) = T(x) + T(x / 30) - T(x / 2) - T(x / 3) - T(x / 5)` where
`T(x) = log ⌊x⌋₊!`, cf. Section 5, Theorem 25, eq. (5.3), p. 77) together with a kernel-verified
finite prime-counting tree up to `6400`. No external prime tables or unformalized zeta-zero
computations are used.

## Main results

* `Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30`: explicit upper bound
  `Chebyshev.psi x ≤ 6 / 5 * A * x + 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3` for `1 ≤ x`
  with `A = 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5`. Its remainder
  coefficients `(3 / 4, 5 / 2, 3)` round up conservatively from
  `(5 / (4 * Real.log 6), 5 / 4 + 2 / Real.log 6, 5 / 16 * Real.log 6 + 2)` in our 6-adic
  30-identity proof, strictly below `(3 * log x + 5)(log x + 1) = 3 * (log x)^2 + 8 * log x + 5`
  in [RosserSchoenfeld1962], Section 5, Theorem 25, eq. (5.3), p. 77 (hence implying eq. (5.3)).
* `Cslib.ForMathlib.NumberTheory.three_fifths_div_log_lt_primeCounting_two_mul_sub`:
  `3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)`
  for `41 / 2 ≤ x` ([RosserSchoenfeld1962], eq. (3.8)).
* `Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_pos`:
  `0 < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)` for `1 < x`
  ([RosserSchoenfeld1962], eq. (3.9), left inequality).
* `Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_lt_seven_fifths_div_log`:
  `(Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x)`
  for `1 < x` ([RosserSchoenfeld1962], eq. (3.9), right inequality).

## References

* [J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6(1), 64–94, 1962][RosserSchoenfeld1962], Section 3, Theorem 2, Corollary 3,
  eqs. (3.8)–(3.9) (p. 69), and Section 5, Theorem 25, eq. (5.3) (p. 77).
-/

public section

namespace Cslib.ForMathlib.NumberTheory

open Finset

/-! ### Kernel-verified prime counting up to `6400` -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrimeSmall (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all fun d => d * d > p || p % d != 0

private theorem smallPrimes_prime_check :
    smallPrimes.all (fun p => 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)) =
      true := by decide

private theorem smallPrimes_complete_check :
    (List.range 91).all
        (fun q => q < 2 || smallPrimes.contains q ||
          (List.range q).any (fun d => 2 ≤ d && q % d == 0)) = true := by decide

private theorem smallPrimes_prime_of_mem {d : ℕ} (hd : d ∈ smallPrimes) : d.Prime := by
  have hall := List.all_eq_true.mp smallPrimes_prime_check d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  refine Nat.prime_def_lt'.mpr ⟨hall.1, fun m hm2 hm hdvd => ?_⟩
  rcases hall.2 m hm with hm' | hm'
  · omega
  · exact hm' (Nat.mod_eq_zero_of_dvd hdvd)

private theorem mem_smallPrimes_of_prime_of_lt {q : ℕ} (hq : q.Prime) (h91 : q < 91) :
    q ∈ smallPrimes := by
  have hall := List.all_eq_true.mp smallPrimes_complete_check q (List.mem_range.mpr h91)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (hq2 | hmem) | ⟨d, hdq, hd2, hd_dvd⟩
  · exfalso; exact (Nat.not_lt_of_ge hq.two_le) hq2
  · exact hmem
  · exfalso
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_dvd) with rfl | rfl <;> omega

private theorem isPrimeSmall_iff_prime {p : ℕ} (hp : p < 8281) :
    isPrimeSmall p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hpos : 0 < p := by omega
    let q := p.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ p := Nat.minFac_dvd p
    have hq_sq : q * q ≤ p := by simpa only [sq] using Nat.minFac_sq_le_self hpos hnp
    have hq91 : q < 91 := by nlinarith
    rcases h.2 q (mem_smallPrimes_of_prime_of_lt hq_pr hq91) with hgt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hp_pr
    simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp_pr.two_le, fun d hd => ?_⟩
    by_cases hdsq : d * d ≤ p
    · right
      have hd_pr : d.Prime := smallPrimes_prime_of_mem hd
      have hdp : d < p := by nlinarith [hd_pr.two_le]
      intro hmod
      rcases hp_pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · exact Nat.not_prime_one hd_pr
      · omega
    · left; omega

private inductive PrimeTree where
  | empty : PrimeTree
  | leaf : ℕ → List ℕ → PrimeTree
  | node : ℕ → PrimeTree → PrimeTree → PrimeTree

private def PrimeTree.count : PrimeTree → ℕ
  | .empty => 0
  | .leaf _ ps => ps.length
  | .node c _ _ => c

private def countLe : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => if p ≤ x then 1 + countLe ps x else 0

private def checkLeafPrimes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: ps, prev, hi => prev < p && p < hi && isPrimeSmall p && checkLeafPrimes ps p hi

private def PrimeTree.valid : ℕ → ℕ → PrimeTree → Bool
  | _, lo, .empty => decide (51 ≤ lo)
  | 0, lo, .leaf lo' ps =>
    lo' == 64 * lo &&
      if lo < 51 then ps == (List.range' lo' 64).filter isPrimeSmall
      else checkLeafPrimes ps (64 * lo - 1) (64 * lo + 64)
  | d + 1, lo, .node c l r =>
    c == l.count + r.count && l.valid d lo && r.valid d (lo + 2 ^ d)
  | _, _, _ => false

private def PrimeTree.pi : ℕ → ℕ → PrimeTree → ℕ → ℕ
  | _, _, .empty, _ => 0
  | 0, _, .leaf _ ps, x => countLe ps x
  | d + 1, lo, .node _ l r, x =>
    let mid := 64 * (lo + 2 ^ d)
    if x < mid then l.pi d lo x
    else l.count + r.pi d (lo + 2 ^ d) x
  | _, _, _, _ => 0

private theorem countLe_eq_length_filter {ps : List ℕ} (hps : ps.Pairwise (· < ·)) (x : ℕ) :
    countLe ps x = (ps.filter (· ≤ x)).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hps' : ps.Pairwise (· < ·) := hps.tail
    by_cases hpx : p ≤ x
    · simp [countLe, hpx, ih hps', Nat.add_comm]
    · have hnone : ps.filter (· ≤ x) = [] := List.filter_eq_nil_iff.mpr fun q hq => by
        have hpq := List.rel_of_pairwise_cons hps hq
        simp only [decide_eq_true_eq]
        omega
      simp [countLe, hpx, hnone]

private theorem countLe_le_card_primes_Ico {ps : List ℕ} (hps : ps.Pairwise (· < ·))
    {A B : ℕ} (hmem : ∀ p ∈ ps, A ≤ p ∧ p < B ∧ p.Prime) (x : ℕ) :
    countLe ps x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card := by
  rw [countLe_eq_length_filter hps x, ← List.toFinset_card_of_nodup (hps.nodup.filter _)]
  refine Finset.card_le_card fun p hp => ?_
  have hpf := List.mem_filter.mp (List.mem_toFinset.mp hp)
  have hx := decide_eq_true_eq.mp hpf.2
  obtain ⟨hA, hB, hp_pr⟩ := hmem p hpf.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hA, Nat.lt_min.mpr ⟨by omega, hB⟩⟩, hp_pr⟩

private theorem checkLeafPrimes_spec {ps : List ℕ} {prev hi : ℕ} (hhi : hi ≤ 8281)
    (hok : checkLeafPrimes ps prev hi = true) :
    ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, prev < p ∧ p < hi ∧ p.Prime := by
  induction ps generalizing prev with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    simp only [checkLeafPrimes, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hprev, hphi⟩, hsm⟩, hrest⟩
    obtain ⟨hpw, hmem⟩ := ih hrest
    refine ⟨List.pairwise_cons.mpr ⟨fun q hq => (hmem q hq).1, hpw⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hprev, hphi, (isPrimeSmall_iff_prime (by omega)).mp hsm⟩
    · have hq := hmem q hq'
      exact ⟨hprev.trans hq.1, hq.2⟩

private theorem card_filter_Ico_primes_split {A mid B : ℕ} (h1 : A ≤ mid) (h2 : mid ≤ B) :
    ((Ico A B).filter Nat.Prime).card =
      ((Ico A mid).filter Nat.Prime).card + ((Ico mid B).filter Nat.Prime).card := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive A mid B)),
    ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h1 h2]

private def PrimeTree.HasSpec (d lo : ℕ) (t : PrimeTree) : Prop :=
  let A := 64 * lo
  let B := 64 * (lo + 2 ^ d)
  t.count ≤ ((Ico A B).filter Nat.Prime).card ∧
    (∀ x, t.pi d lo x ≤ ((Ico A (min (x + 1) B)).filter Nat.Prime).card) ∧
    (B ≤ 3264 → t.count = ((Ico A B).filter Nat.Prime).card) ∧
    (∀ x < 3264, t.pi d lo x = ((Ico A (min (x + 1) B)).filter Nat.Prime).card)

private theorem leaf_exact_of_complete {lo' : ℕ} {ps : List ℕ} (hbd : lo' + 64 ≤ 8281)
    (hok : ps = (List.range' lo' 64).filter isPrimeSmall) :
    ps.length = ((Ico lo' (lo' + 64)).filter Nat.Prime).card ∧
      ∀ x, countLe ps x = ((Ico lo' (min (x + 1) (lo' + 64))).filter Nat.Prime).card := by
  have hpw : ps.Pairwise (· < ·) := hok ▸ (List.pairwise_lt_range' _ Nat.one_pos).filter _
  have hiff : ∀ p, p ∈ ps ↔ lo' ≤ p ∧ p < lo' + 64 ∧ p.Prime := fun p => by
    rw [hok, List.mem_filter, List.mem_range']
    exact ⟨fun ⟨⟨_, _, _⟩, h⟩ => ⟨by omega, by omega, (isPrimeSmall_iff_prime (by omega)).mp h⟩,
      fun ⟨_, _, h⟩ => ⟨⟨p - lo', by omega, by omega⟩, (isPrimeSmall_iff_prime (by omega)).mpr h⟩⟩
  have hcard : ∀ b, (ps.filter (· < b)).length =
      ((Ico lo' (min b (lo' + 64))).filter Nat.Prime).card := fun b => by
    rw [← List.toFinset_card_of_nodup (hpw.nodup.filter _)]
    exact congrArg Finset.card (Finset.ext fun p => by
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_Ico, Nat.lt_min, hiff]; tauto)
  have h64 := hcard (lo' + 64)
  refine ⟨?_, fun x => by simpa [countLe_eq_length_filter hpw, Nat.lt_succ_iff] using hcard (x + 1)⟩
  simpa [List.filter_eq_self.mpr fun p hp => decide_eq_true ((hiff p).mp hp).2.1] using h64

private theorem primeTree_valid_empty (d lo : ℕ) (h51 : 51 ≤ lo) :
    PrimeTree.empty.HasSpec d lo := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine ⟨by simp [PrimeTree.count], fun _ => by simp [PrimeTree.pi],
    fun hB => by omega, fun x hx => ?_⟩
  simp [PrimeTree.pi, Finset.Ico_eq_empty_of_le
    (by omega : min (x + 1) (64 * (lo + 2 ^ d)) ≤ 64 * lo)]

private theorem primeTree_valid_leaf (lo : ℕ) (t : PrimeTree)
    (hvalid : t.valid 0 lo = true) (hbd : 64 * (lo + 2 ^ 0) ≤ 8281) : t.HasSpec 0 lo := by
  cases t with
  | empty => exact primeTree_valid_empty 0 lo (by simpa [PrimeTree.valid] using hvalid)
  | node _ _ _ => simp [PrimeTree.valid] at hvalid
  | leaf lo' ps =>
    simp only [PrimeTree.valid, Bool.and_eq_true, beq_iff_eq] at hvalid
    rcases hvalid with ⟨rfl, hleaf⟩
    split_ifs at hleaf with h51
    · obtain ⟨hlen, hpi⟩ := leaf_exact_of_complete (by omega) (beq_iff_eq.mp hleaf)
      exact ⟨hlen.le, fun x => (hpi x).le, fun _ => hlen, fun x _ => hpi x⟩
    · obtain ⟨hpw, hmem⟩ := checkLeafPrimes_spec (by omega) hleaf
      have hmem' : ∀ p ∈ ps, 64 * lo ≤ p ∧ p < 64 * (lo + 1) ∧ p.Prime := fun p hp =>
        let h := hmem p hp; ⟨by omega, by omega, h.2.2⟩
      have hlen := countLe_le_card_primes_Ico hpw hmem' (64 * (lo + 1))
      rw [countLe_eq_length_filter hpw, Nat.min_eq_right (by omega),
        List.filter_eq_self.mpr fun p hp => decide_eq_true (hmem' p hp).2.1.le] at hlen
      refine ⟨hlen, fun x => countLe_le_card_primes_Ico hpw hmem' x, fun _ => by omega,
        fun x _ => ?_⟩
      simpa [PrimeTree.pi, countLe_eq_length_filter hpw,
        Finset.Ico_eq_empty_of_le (by omega : min (x + 1) (64 * (lo + 1)) ≤ 64 * lo)] using
        fun p hp => by have := (hmem' p hp).1; omega

private theorem primeTree_valid_node {d lo c : ℕ} {l r : PrimeTree} (hc : c = l.count + r.count)
    (ihl : l.HasSpec d lo) (ihr : r.HasSpec d (lo + 2 ^ d)) :
    (PrimeTree.node c l r).HasSpec (d + 1) lo := by
  have hpow : 64 * (lo + 2 ^ (d + 1)) = 64 * (lo + 2 ^ d + 2 ^ d) := by rw [Nat.pow_succ]; ring
  have hle1 : 64 * lo ≤ 64 * (lo + 2 ^ d) := Nat.mul_le_mul_left 64 (Nat.le_add_right _ _)
  have hle2 : 64 * (lo + 2 ^ d) ≤ 64 * (lo + 2 ^ d + 2 ^ d) :=
    Nat.mul_le_mul_left 64 (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow, PrimeTree.count, hc, card_filter_Ico_primes_split hle1 hle2]
    exact Nat.add_le_add ihl.1 ihr.1
  · intro x; simp only [PrimeTree.pi, hpow]; split_ifs
    · simpa [Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d)),
        Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d + 2 ^ d))] using ihl.2.1 x
    · rw [card_filter_Ico_primes_split hle1 (le_min (by omega) hle2)]
      exact Nat.add_le_add ihl.1 (ihr.2.1 x)
  · intro hB; rw [hpow] at hB
    rw [hpow, PrimeTree.count, hc, card_filter_Ico_primes_split hle1 hle2,
      ihl.2.2.1 (hle2.trans hB), ihr.2.2.1 hB]
  · intro x hx; simp only [PrimeTree.pi, hpow]; split_ifs
    · simpa [Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d)),
        Nat.min_eq_left (by omega : x + 1 ≤ 64 * (lo + 2 ^ d + 2 ^ d))] using ihl.2.2.2 x hx
    · rw [card_filter_Ico_primes_split hle1 (le_min (by omega) hle2), ihl.2.2.1 (by omega),
        ihr.2.2.2 x hx]

private theorem primeTree_valid_spec (d lo : ℕ) (t : PrimeTree)
    (hvalid : t.valid d lo = true) (hbd : 64 * (lo + 2 ^ d) ≤ 8281) : t.HasSpec d lo := by
  induction d generalizing lo t with
  | zero => exact primeTree_valid_leaf lo t hvalid hbd
  | succ d ih =>
    cases t with
    | empty => exact primeTree_valid_empty (d + 1) lo (by simpa [PrimeTree.valid] using hvalid)
    | leaf _ _ => simp [PrimeTree.valid] at hvalid
    | node c l r =>
      simp only [PrimeTree.valid, Bool.and_eq_true, beq_iff_eq] at hvalid
      have hpow : 64 * (lo + 2 ^ (d + 1)) = 64 * (lo + 2 ^ d + 2 ^ d) := by rw [Nat.pow_succ]; ring
      exact primeTree_valid_node hvalid.1.1
        (ih lo l hvalid.1.2 ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (hpow ▸ hbd)))
        (ih (lo + 2 ^ d) r hvalid.2 (hpow ▸ hbd))

private def primeTree6400 : PrimeTree :=
  .node 834
    (.node 564
      (.node 309
        (.node 172
          (.node 97
            (.node 54
              (.node 31
                (.leaf 0 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61])
                (.leaf 64 [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]))
              (.node 23
                (.leaf 128 [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191])
                (.leaf 192 [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])))
            (.node 43
              (.node 22
                (.leaf 256 [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317])
                (.leaf 320 [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]))
              (.node 21
                (.leaf 384 [389, 397, 401, 409, 419, 421, 431, 433, 439, 443])
                (.leaf 448 [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]))))
          (.node 75
            (.node 38
              (.node 18
                (.leaf 512 [521, 523, 541, 547, 557, 563, 569, 571])
                (.leaf 576 [577, 587, 593, 599, 601, 607, 613, 617, 619, 631]))
              (.node 20
                (.leaf 640 [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701])
                (.leaf 704 [709, 719, 727, 733, 739, 743, 751, 757, 761])))
            (.node 37
              (.node 19
                (.leaf 768 [769, 773, 787, 797, 809, 811, 821, 823, 827, 829])
                (.leaf 832 [839, 853, 857, 859, 863, 877, 881, 883, 887]))
              (.node 18
                (.leaf 896 [907, 911, 919, 929, 937, 941, 947, 953])
                (.leaf 960 [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021])))))
        (.node 137
          (.node 70
            (.node 35
              (.node 18
                (.leaf 1024 [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087])
                (.leaf 1088 [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]))
              (.node 17
                (.leaf 1152 [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213])
                (.leaf 1216 [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279])))
            (.node 35
              (.node 15
                (.leaf 1280 [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327])
                (.leaf 1344 [1361, 1367, 1373, 1381, 1399]))
              (.node 20
                (.leaf 1408 [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471])
                (.leaf 1472 [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))))
          (.node 67
            (.node 36
              (.node 19
                (.leaf 1536 [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597])
                (.leaf 1600 [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]))
              (.node 17
                (.leaf 1664 [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723])
                (.leaf 1728 [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789])))
            (.node 31
              (.node 15
                (.leaf 1792 [1801, 1811, 1823, 1831, 1847])
                (.leaf 1856 [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]))
              (.node 16
                (.leaf 1920 [1931, 1933, 1949, 1951, 1973, 1979])
                (.leaf 1984 [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]))))))
      (.node 255
        (.node 130
          (.node 66
            (.node 33
              (.node 17
                (.leaf 2048 [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111])
                (.leaf 2112 [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))
              (.node 16
                (.leaf 2176 [2179, 2203, 2207, 2213, 2221, 2237, 2239])
                (.leaf 2240 [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297])))
            (.node 33
              (.node 18
                (.leaf 2304 [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357])
                (.leaf 2368 [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]))
              (.node 15
                (.leaf 2432 [2437, 2441, 2447, 2459, 2467, 2473, 2477])
                (.leaf 2496 [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]))))
          (.node 64
            (.node 34
              (.node 15
                (.leaf 2560 [2579, 2591, 2593, 2609, 2617, 2621])
                (.leaf 2624 [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]))
              (.node 19
                (.leaf 2688 [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])
                (.leaf 2752 [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803])))
            (.node 30
              (.node 15
                (.leaf 2816 [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879])
                (.leaf 2880 [2887, 2897, 2903, 2909, 2917, 2927, 2939]))
              (.node 15
                (.leaf 2944 [2953, 2957, 2963, 2969, 2971, 2999, 3001])
                (.leaf 3008 [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))))
        (.node 125
          (.node 63
            (.node 29
              (.node 13
                (.leaf 3072 [3079, 3083, 3089, 3109, 3119, 3121])
                (.leaf 3136 [3137, 3163, 3167, 3169, 3181, 3187, 3191]))
              (.node 16
                (.leaf 3200 [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259])
                (.leaf 3264 [3271, 3299, 3301, 3307, 3313, 3319, 3323])))
            (.node 34
              (.node 14
                (.leaf 3328 [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391])
                (.leaf 3392 [3407, 3413, 3433, 3449]))
              (.node 20
                (.leaf 3456 [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517])
                (.leaf 3520 [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]))))
          (.node 62
            (.node 30
              (.node 16
                (.leaf 3584 [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643])
                (.leaf 3648 [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))
              (.node 14
                (.leaf 3712 [3719, 3727, 3733, 3739, 3761, 3767, 3769])
                (.leaf 3776 [3779, 3793, 3797, 3803, 3821, 3823, 3833])))
            (.node 32
              (.node 17
                (.leaf 3840 [3847, 3851, 3853, 3863, 3877, 3881, 3889])
                (.leaf 3904 [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967]))
              (.node 15
                (.leaf 3968 [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027])
                (.leaf 4032 [4049, 4051, 4057, 4073, 4079, 4091, 4093])))))))
    (.node 270
      (.node 237
        (.node 121
          (.node 59
            (.node 30
              (.node 14
                (.leaf 4096 [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159])
                (.leaf 4160 [4177, 4201, 4211, 4217, 4219]))
              (.node 16
                (.leaf 4224 [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283])
                (.leaf 4288 [4289, 4297, 4327, 4337, 4339, 4349])))
            (.node 29
              (.node 13
                (.leaf 4352 [4357, 4363, 4373, 4391, 4397, 4409])
                (.leaf 4416 [4421, 4423, 4441, 4447, 4451, 4457, 4463]))
              (.node 16
                (.leaf 4480 [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523])
                (.leaf 4544 [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]))))
          (.node 62
            (.node 28
              (.node 16
                (.leaf 4608 [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663])
                (.leaf 4672 [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733]))
              (.node 12
                (.leaf 4736 [4751, 4759, 4783, 4787, 4789, 4793, 4799])
                (.leaf 4800 [4801, 4813, 4817, 4831, 4861])))
            (.node 34
              (.node 16
                (.leaf 4864 [4871, 4877, 4889, 4903, 4909, 4919])
                (.leaf 4928 [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))
              (.node 18
                (.leaf 4992 [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051])
                (.leaf 5056 [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119])))))
        (.node 116
          (.node 54
            (.node 23
              (.node 12
                (.leaf 5120 [5147, 5153, 5167, 5171, 5179])
                (.leaf 5184 [5189, 5197, 5209, 5227, 5231, 5233, 5237]))
              (.node 11
                (.leaf 5248 [5261, 5273, 5279, 5281, 5297, 5303, 5309])
                (.leaf 5312 [5323, 5333, 5347, 5351])))
            (.node 31
              (.node 19
                (.leaf 5376 [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437])
                (.leaf 5440 [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503]))
              (.node 12
                (.leaf 5504 [5507, 5519, 5521, 5527, 5531, 5557, 5563])
                (.leaf 5568 [5569, 5573, 5581, 5591, 5623]))))
          (.node 62
            (.node 36
              (.node 18
                (.leaf 5632 [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693])
                (.leaf 5696 [5701, 5711, 5717, 5737, 5741, 5743, 5749]))
              (.node 18
                (.leaf 5760 [5779, 5783, 5791, 5801, 5807, 5813, 5821])
                (.leaf 5824 [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881])))
            (.node 26
              (.node 10
                (.leaf 5888 [5897, 5903, 5923, 5927, 5939])
                (.leaf 5952 [5953, 5981, 5987, 6007, 6011]))
              (.node 16
                (.leaf 6016 [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079])
                (.leaf 6080 [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]))))))
      (.node 33
        (.node 33
          (.node 33
            (.node 33
              (.node 15
                (.leaf 6144 [6151, 6163, 6173, 6197, 6199, 6203])
                (.leaf 6208 [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271]))
              (.node 18
                (.leaf 6272 [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329])
                (.leaf 6336 [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397])))
            .empty)
          .empty)
        .empty))

private theorem primeTree6400_valid : primeTree6400.valid 7 0 = true := by decide

private theorem primeTree6400_pi_le (x : ℕ) :
    primeTree6400.pi 7 0 x ≤ Nat.primeCounting x := by
  have h1 := (primeTree_valid_spec 7 0 primeTree6400 primeTree6400_valid (by norm_num)).2.1 x
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  refine h1.trans (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, Nat.le_of_lt_succ (lt_of_lt_of_le hp.1.2 (min_le_left _ _))⟩, hp.2⟩

private theorem primeTree6400_pi_eq {x : ℕ} (hx : x < 3264) :
    primeTree6400.pi 7 0 x = Nat.primeCounting x := by
  have h1 := (primeTree_valid_spec 7 0 primeTree6400 primeTree6400_valid (by norm_num)).2.2.2 x hx
  have hpow7 : 64 * (0 + 2 ^ 7) = 8192 := by norm_num
  rw [Nat.mul_zero, hpow7, Nat.min_eq_left (by omega)] at h1
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero, h1]
  congr 1

private def checkIntervalChain (ok : ℕ → ℕ → ℕ → Bool) : ℕ → List (ℕ × ℕ) → Option ℕ
  | a, [] => some a
  | a, (b, k) :: rest =>
    if a ≤ b && ok a b k then checkIntervalChain ok (b + 1) rest else none

private def ok38 (a b k : ℕ) : Bool :=
  2 ^ k ≤ (b + 1) ^ 8 &&
    3 * (b + 1) * 10000 < 5 * (primeTree6400.pi 7 0 (2 * a) - primeTree6400.pi 7 0 b) * k * 866

private def ok39 (a b k : ℕ) : Bool :=
  a ^ 8 ≤ 2 ^ k &&
    5 * (primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a) * k * 867 < 7 * a * 10000

private def ivs38 : List (ℕ × ℕ) := [
  (22, 36), (26, 38), (30, 39), (36, 41), (42, 43), (50, 45), (60, 47), (70, 49), (82, 51),
  (96, 52), (112, 54), (130, 56), (156, 58), (190, 60), (228, 62), (276, 64), (330, 66),
  (408, 69), (490, 71), (598, 73), (732, 76), (886, 78), (1084, 80), (1318, 82), (1600, 85),
  (1950, 87), (2382, 89), (2916, 92), (3199, 93)]

private theorem ivs38_ok : checkIntervalChain ok38 21 ivs38 = some 3200 := by decide

private def ivs39 : List (ℕ × ℕ) := [
  (5, 13), (8, 21), (13, 26), (20, 31), (29, 36), (40, 40), (53, 43), (73, 47), (97, 50),
  (127, 53), (167, 56), (218, 60), (283, 63), (368, 66), (469, 69), (599, 72), (754, 74),
  (952, 77), (999, 80)]

private theorem ivs39_ok : checkIntervalChain ok39 3 ivs39 = some 1000 := by decide

private theorem checkIntervalChain_spec {ok : ℕ → ℕ → ℕ → Bool} {a e : ℕ}
    {l : List (ℕ × ℕ)} (hok : checkIntervalChain ok a l = some e) :
    a ≤ e ∧ ∀ n, a ≤ n → n < e →
      ∃ a' b k, a ≤ a' ∧ a' ≤ n ∧ n ≤ b ∧ b < e ∧ ok a' b k = true := by
  induction l generalizing a with
  | nil =>
    simp only [checkIntervalChain, Option.some.injEq] at hok
    subst hok
    exact ⟨le_rfl, fun _ _ _ => by omega⟩
  | cons bk rest ih =>
    rcases bk with ⟨b, k⟩
    simp only [checkIntervalChain] at hok
    split_ifs at hok with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hbe, hrest⟩ := ih hok
    refine ⟨by omega, fun n han hne => ?_⟩
    rcases le_or_gt n b with hnb | hbn
    · exact ⟨a, b, k, le_rfl, han, hnb, by omega, hcond.2⟩
    · obtain ⟨a', b', k', ha', ha'n, hnb', hb'e, hok'⟩ := hrest n hbn hne
      exact ⟨a', b', k', by omega, ha'n, hnb', hb'e, hok'⟩

/-! ### Monotonicity of `x / Real.log x` and finite-range dyadic bounds -/

private theorem log_sq_div_anti {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    Real.log b ^ 2 / b ≤ Real.log a ^ 2 / a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h2 : Real.log b / √b ≤ Real.log a / √a :=
    Real.log_div_sqrt_antitoneOn ha (ha.trans hab) hab
  have h1le : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hpos_a : 0 ≤ Real.log a / √a :=
    div_nonneg (Real.log_nonneg (h1le.trans ha)) (Real.sqrt_nonneg a)
  have hpos_b : 0 ≤ Real.log b / √b :=
    div_nonneg (Real.log_nonneg (h1le.trans (ha.trans hab))) (Real.sqrt_nonneg b)
  have hsq := (sq_le_sq₀ hpos_b hpos_a).mpr h2
  rwa [div_pow, div_pow, Real.sq_sqrt hb0.le, Real.sq_sqrt ha0.le] at hsq

private theorem exp_two_le_nine : Real.exp 2 ≤ (9 : ℝ) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private theorem chebyshevA_bounds :
    (9212920227 / 10000000000 : ℝ) <
        7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 ∧
      7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 <
        (9212920232 / 10000000000 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private theorem log_ge_of_two_pow_le_pow_eight {k n : ℕ} (hpow : 2 ^ k ≤ n ^ 8) :
    (k : ℝ) * (866 / 10000 : ℝ) ≤ Real.log n := by
  have hlog2 : (6928 / 10000 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ k ≤ (n : ℝ) ^ 8)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem log_le_of_pow_eight_le_two_pow {k n : ℕ} (hn : 1 ≤ n) (hpow : n ^ 8 ≤ 2 ^ k) :
    Real.log n ≤ (k : ℝ) * (867 / 10000 : ℝ) := by
  have hlog2 : Real.log 2 < (6936 / 10000 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow : (n : ℝ) ^ 8 ≤ (2 : ℝ) ^ k)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem mul_div_five_log_mono {c u v : ℝ} (hc : 0 ≤ c) (hu : 3 ≤ u) (huv : u ≤ v) :
    c * u / (5 * Real.log u) ≤ c * v / (5 * Real.log v) := by
  have hdiv := Real.div_logb_monoOn (Real.one_lt_exp_iff.mpr zero_lt_one)
    (Real.exp_one_lt_three.le.trans hu) (Real.exp_one_lt_three.le.trans (hu.trans huv)) huv
  simp only [Real.logb, Real.log_exp, div_one] at hdiv
  calc c * u / (5 * Real.log u) = c / 5 * (u / Real.log u) := by ring
    _ ≤ c / 5 * (v / Real.log v) := mul_le_mul_of_nonneg_left hdiv (div_nonneg hc (by norm_num))
    _ = c * v / (5 * Real.log v) := by ring

private theorem finite_lower_38 {x : ℝ} (hx_lo : 21 ≤ x) (hx_hi : x < 3200) :
    3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  set n := ⌊x⌋₊
  obtain ⟨a', b, k, _, ha'n, hnb, hb3200, hok⟩ := (checkIntervalChain_spec ivs38_ok).2 n
    (Nat.le_floor (by exact_mod_cast hx_lo)) ((Nat.floor_lt (by linarith)).mpr hx_hi)
  simp only [ok38, Bool.and_eq_true, decide_eq_true_eq] at hok
  set D := primeTree6400.pi 7 0 (2 * a') - primeTree6400.pi 7 0 b
  have h2a := (primeTree6400_pi_le (2 * a')).trans (Nat.monotone_primeCounting
    ((Nat.mul_le_mul_left 2 ha'n).trans (Nat.le_floor
      (by have := Nat.floor_le (by linarith : 0 ≤ x); push_cast; linarith) : 2 * n ≤ ⌊2 * x⌋₊)))
  have hb := (primeTree6400_pi_eq (by omega : b < 3264)).symm ▸ Nat.monotone_primeCounting hnb
  have hpi_diff : (D : ℝ) ≤ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting n : ℝ) := by
    rw [← Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (by linarith : x ≤ 2 * x)))]
    exact_mod_cast (by omega : D ≤ Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting n)
  have hlog_b := log_ge_of_two_pow_le_pow_eight hok.1
  refine ((mul_div_five_log_mono (by norm_num) (by linarith) ((Nat.lt_floor_add_one x).le.trans
    (by exact_mod_cast (by omega : n + 1 ≤ b + 1)))).trans_lt ((div_lt_iff₀ (mul_pos (by norm_num)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < b + 1))))).mpr (lt_of_mul_lt_mul_right
        (calc 3 * ((b + 1 : ℕ) : ℝ) * 10000 < 5 * (D : ℝ) * k * 866 := by exact_mod_cast hok.2
          _ = 5 * (D : ℝ) * 10000 * (k * (866 / 10000)) := by ring
          _ ≤ 5 * (D : ℝ) * 10000 * Real.log ((b + 1 : ℕ) : ℝ) := by gcongr
          _ = (D : ℝ) * (5 * Real.log ((b + 1 : ℕ) : ℝ)) * 10000 := by ring)
        (by norm_num)))).trans_le hpi_diff

private theorem finite_upper_39 {x : ℝ} (hx_lo : 3 ≤ x) (hx_hi : x < 1000) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  set n := ⌊x⌋₊
  obtain ⟨a', b, k, ha'3, ha'n, hnb, hb1000, hok⟩ := (checkIntervalChain_spec ivs39_ok).2 n
    (Nat.le_floor (by exact_mod_cast hx_lo)) ((Nat.floor_lt (by linarith)).mpr hx_hi)
  simp only [ok39, Bool.and_eq_true, decide_eq_true_eq] at hok
  set D := primeTree6400.pi 7 0 (2 * b + 1) - primeTree6400.pi 7 0 a'
  have h1 := (primeTree6400_pi_eq (by omega : 2 * b + 1 < 3264)).symm ▸ Nat.monotone_primeCounting
    ((Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith)).mpr (by
      have := Nat.lt_floor_add_one x; push_cast; linarith) : ⌊2 * x⌋₊ < 2 * n + 2)).trans
      (by omega))
  have h2 := (primeTree6400_pi_eq (by omega : a' < 3264)).symm ▸ Nat.monotone_primeCounting ha'n
  have hpi_diff : (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting n : ℝ) ≤ (D : ℝ) := by
    rw [← Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (by linarith : x ≤ 2 * x)))]
    exact_mod_cast (by omega : Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting n ≤ D)
  have hlog_a := log_le_of_pow_eight_le_two_pow (by omega) hok.1
  have hpos : 0 < 5 * Real.log (a' : ℝ) :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < a') : (1 : ℝ) < a'))
  have hlt : (D : ℝ) < 7 * (a' : ℝ) / (5 * Real.log (a' : ℝ)) := (lt_div_iff₀ hpos).mpr
    (lt_of_mul_lt_mul_right (calc (D : ℝ) * (5 * Real.log (a' : ℝ)) * 10000
        = 5 * (D : ℝ) * 10000 * Real.log (a' : ℝ) := by ring
      _ ≤ 5 * (D : ℝ) * 10000 * (k * (867 / 10000)) := by gcongr
      _ = 5 * (D : ℝ) * k * 867 := by ring
      _ < 7 * (a' : ℝ) * 10000 := by exact_mod_cast hok.2) (by norm_num))
  exact (hpi_diff.trans_lt hlt).trans_le (mul_div_five_log_mono (by norm_num : (0 : ℝ) ≤ 7)
    (by exact_mod_cast ha'3)
    ((by exact_mod_cast ha'n : (a' : ℝ) ≤ n).trans (Nat.floor_le (by linarith))))

/-! ### Chebyshev's 30-identity and explicit bounds on `ψ(x)` -/

private noncomputable def chebyshevT (x : ℝ) : ℝ :=
  Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private noncomputable def chebyshevU (x : ℝ) : ℝ :=
  chebyshevT x + chebyshevT (x / 30) - chebyshevT (x / 2) - chebyshevT (x / 3) -
    chebyshevT (x / 5)

private def chebyshev30Weight (m : ℕ) : ℤ :=
  1 + (if 30 ∣ m then 1 else 0) - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0)

private def chebyshev30Partial (k : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 k, chebyshev30Weight m

private theorem psi_div_eq_zero_of_floor_lt {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (hlt : ⌊x⌋₊ < m) : Chebyshev.psi (x / m) = 0 := by
  have hx_lt : x < m := (Nat.floor_lt hx).mp hlt
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact Chebyshev.psi_eq_zero_of_lt_two ((div_lt_iff₀ hm0).mpr (by linarith))

private theorem chebyshevT_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebyshevT x = ∑ m ∈ Icc 1 M, Chebyshev.psi (x / m) := by
  set N := ⌊x⌋₊
  have hsplit : ∑ m ∈ Icc 1 M, Chebyshev.psi (x / m) =
      ∑ m ∈ Icc 1 N, Chebyshev.psi (x / m) := by
    refine (Finset.sum_subset (Icc_subset_Icc_right hM) fun m hm hmN => ?_).symm
    simp only [mem_Icc, not_and, not_le] at hm hmN
    exact psi_div_eq_zero_of_floor_lt hx hm.1 (hmN hm.1)
  rw [hsplit]
  have hinner : ∀ m ∈ Icc 1 N, Chebyshev.psi (x / m) =
      ∑ n ∈ Icc 1 N, if m * n ≤ N then ArithmeticFunction.vonMangoldt n else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    rw [Chebyshev.psi, Nat.floor_div_natCast, ← Icc_add_one_left_eq_Ioc 0 (N / m), zero_add]
    have hfilt : Icc 1 (N / m) = (Icc 1 N).filter (m * · ≤ N) := Finset.ext fun n => by
      simp only [mem_Icc, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (Nat.div_le_self N m)⟩,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp h2⟩,
        fun ⟨⟨h1, _⟩, hmul⟩ => ⟨h1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith)⟩⟩
    rw [hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ n ∈ Icc 1 N,
      (∑ m ∈ Icc 1 N, if m * n ≤ N then ArithmeticFunction.vonMangoldt n else 0) =
        ArithmeticFunction.vonMangoldt n * ((N / n : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hfilt : (Icc 1 N).filter (· * n ≤ N) = Icc 1 (N / n) := Finset.ext fun m => by
      simp only [mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨hm1, _⟩, hmul⟩ => ⟨hm1, (Nat.le_div_iff_mul_le hn1).mpr hmul⟩,
        fun ⟨hm1, hmdiv⟩ => ⟨⟨hm1, hmdiv.trans (Nat.div_le_self N n)⟩,
          (Nat.le_div_iff_mul_le hn1).mp hmdiv⟩⟩
    have hcard : ((Icc 1 (N / n)).card) = N / n := by simp
    rw [hfilt, hcard]
  rw [Finset.sum_congr rfl houter, chebyshevT]
  exact (Cslib.ForMathlib.NumberTheory.Mertens.sum_vonMangoldt_mul_div_eq_log_factorial N).symm

private theorem chebyshevT_div_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {k M : ℕ} (hk : 1 ≤ k)
    (hM : ⌊x⌋₊ ≤ M) :
    chebyshevT (x / k) = ∑ m ∈ Icc 1 M, if k ∣ m then Chebyshev.psi (x / m) else 0 := by
  have hxk : 0 ≤ x / (k : ℝ) := div_nonneg hx (Nat.cast_nonneg k)
  have hfl_le : ⌊x / (k : ℝ)⌋₊ ≤ M := by
    rw [Nat.floor_div_natCast]
    exact (Nat.div_le_self ⌊x⌋₊ k).trans hM
  rw [chebyshevT_eq_sum_psi hxk hfl_le]
  have hdiv_arg : ∀ r ∈ Icc 1 M,
      Chebyshev.psi (x / (k : ℝ) / (r : ℝ)) = Chebyshev.psi (x / ((k * r : ℕ) : ℝ)) := by
    intro r _
    rw [div_div, Nat.cast_mul]
  rw [Finset.sum_congr rfl hdiv_arg]
  have hbij : ∑ r ∈ Icc 1 M, Chebyshev.psi (x / ((k * r : ℕ) : ℝ)) =
      ∑ m ∈ (Icc 1 (k * M)).filter (k ∣ ·), Chebyshev.psi (x / m) := by
    refine Finset.sum_bij (fun r _ => k * r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := mem_Icc.mp hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hr'.1,
        Nat.mul_le_mul_left k hr'.2⟩, dvd_mul_right k r⟩
    · intro r₁ _ r₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hk heq
    · intro m hm
      obtain ⟨hm_Icc, r, rfl⟩ := mem_filter.mp hm
      have hm' := mem_Icc.mp hm_Icc
      have hr1 : 1 ≤ r := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr_pos
        · simp [← h0] at hm'
        · exact hr_pos
      have hrM : r ≤ M := Nat.le_of_mul_le_mul_left hm'.2 hk
      exact ⟨r, mem_Icc.mpr ⟨hr1, hrM⟩, rfl⟩
    · intro r _
      rfl
  rw [hbij, ← Finset.sum_filter]
  refine (Finset.sum_subset (Finset.filter_subset_filter _
      (Icc_subset_Icc_right (Nat.le_mul_of_pos_left M hk))) fun m hm hm_not => ?_).symm
  simp only [mem_filter, mem_Icc, not_and] at hm hm_not
  have hm_gt : M < m := by
    by_contra hle
    exact hm_not ⟨hm.1.1, not_lt.mp hle⟩ hm.2
  exact psi_div_eq_zero_of_floor_lt hx hm.1.1 (lt_of_le_of_lt hM hm_gt)

private theorem sum_by_parts_Icc (w : ℕ → ℝ) (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Icc 1 M, w m * f m =
      ∑ m ∈ Ico 1 M, (∑ j ∈ Icc 1 m, w j) * (f m - f (m + 1)) +
        (∑ j ∈ Icc 1 M, w j) * f M := by
  let w' : ℕ → ℝ := fun m => if m = 0 then 0 else w m
  have hw' : ∀ n, ∑ j ∈ range (n + 1), w' j = ∑ j ∈ Icc 1 n, w j := fun n => by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot n.succ_pos, zero_add,
      show Ico 1 n.succ = Icc 1 n from Finset.ext fun j => by simp]
    simpa [w'] using sum_congr rfl fun j hj => by
      have := (mem_Icc.mp hj).1; split_ifs <;> [omega; rfl]
  have hsum : ∑ m ∈ Icc 1 M, w m * f m = ∑ m ∈ range (M + 1), w' m * f m := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot M.succ_pos, zero_add,
      show Ico 1 M.succ = Icc 1 M from Finset.ext fun j => by simp]
    simpa [w'] using sum_congr rfl fun m hm => by
      have := (mem_Icc.mp hm).1; split_ifs <;> [omega; rfl]
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM
  · simp
  · have hbp := Finset.sum_range_by_parts' w' f (M + 1)
    simp only [Nat.add_sub_cancel, hw', smul_eq_mul] at hbp
    nth_rw 2 [range_eq_Ico] at hbp
    rw [sum_eq_sum_Ico_succ_bot hM, zero_add, show (∑ j ∈ Icc 1 0, w j) = 0 by simp, zero_mul,
      zero_add] at hbp
    rw [hsum, hbp, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
    refine congrArg (· + _) (sum_congr rfl fun m _ => by ring)

private theorem chebyshev30Weight_add_30 (m : ℕ) :
    chebyshev30Weight (m + 30) = chebyshev30Weight m := by
  have h30 : 30 ∣ m + 30 ↔ 30 ∣ m := Nat.dvd_add_self_right
  have h2 : 2 ∣ m + 30 ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ m + 30 ↔ 3 ∣ m := by omega
  have h5 : 5 ∣ m + 30 ↔ 5 ∣ m := by omega
  simp only [chebyshev30Weight, h30, h2, h3, h5]

private theorem chebyshev30Partial_sum_30 : chebyshev30Partial 30 = 0 := by decide

private theorem chebyshev30Partial_bounds_small :
    (List.range 30).all (fun k =>
      0 ≤ chebyshev30Partial k && chebyshev30Partial k ≤ 1) = true := by
  decide

private theorem chebyshev30Partial_add_30 (k : ℕ) :
    chebyshev30Partial (k + 30) = chebyshev30Partial k := by
  induction k with
  | zero => simpa [chebyshev30Partial] using chebyshev30Partial_sum_30
  | succ k ih =>
    simp only [chebyshev30Partial] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 30),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      show k + 1 + 30 = k + 30 + 1 by omega, chebyshev30Weight_add_30, ih]

private theorem chebyshev30Partial_bounds (k : ℕ) :
    0 ≤ chebyshev30Partial k ∧ chebyshev30Partial k ≤ 1 := by
  rw [← Function.Periodic.map_mod_nat chebyshev30Partial_add_30 k]
  have hmem : k % 30 ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt k (by norm_num))
  have hall := List.all_eq_true.mp chebyshev30Partial_bounds_small (k % 30) hmem
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hall

private theorem chebyshev30Partial_of_one_to_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    chebyshev30Partial k = 1 := by
  interval_cases k <;> decide

private theorem chebyshevU_eq_sum_by_parts {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebyshevU x =
      ∑ m ∈ Ico 1 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) +
        (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) := by
  have ht1 := chebyshevT_eq_sum_psi hx hM
  have ht30 := chebyshevT_div_eq_sum_psi hx (k := 30) (by norm_num) hM
  have ht2 := chebyshevT_div_eq_sum_psi hx (k := 2) (by norm_num) hM
  have ht3 := chebyshevT_div_eq_sum_psi hx (k := 3) (by norm_num) hM
  have ht5 := chebyshevT_div_eq_sum_psi hx (k := 5) (by norm_num) hM
  norm_num at ht30 ht2 ht3 ht5
  have hU : chebyshevU x =
      ∑ m ∈ Icc 1 M, (chebyshev30Weight m : ℝ) * Chebyshev.psi (x / m) := by
    rw [chebyshevU, ht1, ht30, ht2, ht3, ht5]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [chebyshev30Weight]
    push_cast
    split_ifs <;> ring
  rw [hU, sum_by_parts_Icc (fun m => (chebyshev30Weight m : ℝ)) (fun m => Chebyshev.psi (x / m)) M]
  simp only [chebyshev30Partial, Int.cast_sum, Nat.cast_add, Nat.cast_one]

private theorem psi_div_step_nonneg {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1)) := by
  refine sub_nonneg.mpr (Chebyshev.psi_mono ?_)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left hx hm0 (by linarith)

private theorem sum_Ico_psi_div_step {x : ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ico a b, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      Chebyshev.psi (x / a) - Chebyshev.psi (x / b) := by
  have hcongr : ∑ m ∈ Ico a b, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      ∑ m ∈ Ico a b, (-Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) - (-Chebyshev.psi (x / m))) :=
    Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [hcongr, Finset.sum_Ico_sub (fun m : ℕ => -Chebyshev.psi (x / m)) hab]
  ring

private theorem chebyshevPsi_sub_div_six_le_chebyshevU {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebyshevU x := by
  set M := max ⌊x⌋₊ 6
  set g : ℕ → ℝ := fun m =>
    (chebyshev30Partial m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1)))
  have hsplit := Finset.sum_Ico_consecutive g (by norm_num : 1 ≤ 6) (le_max_right ⌊x⌋₊ 6)
  have hhead : ∑ m ∈ Ico (1 : ℕ) 6, g m = Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    have hcongr : ∑ m ∈ Ico (1 : ℕ) 6, g m =
        ∑ m ∈ Ico (1 : ℕ) 6, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) :=
      Finset.sum_congr rfl fun m hm => by
        dsimp only [g]
        rw [chebyshev30Partial_of_one_to_five (mem_Ico.mp hm).1
          (by have := (mem_Ico.mp hm).2; omega), Int.cast_one, one_mul]
    rw [hcongr, sum_Ico_psi_div_step (by norm_num : 1 ≤ 6)]
    simp only [Nat.cast_one, div_one, Nat.cast_ofNat]
  have htail : 0 ≤ ∑ m ∈ Ico 6 M, g m := Finset.sum_nonneg fun m hm =>
    mul_nonneg (by exact_mod_cast (chebyshev30Partial_bounds m).1)
      (psi_div_step_nonneg hx (by have := (mem_Ico.mp hm).1; omega))
  have hlast : 0 ≤ (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) :=
    mul_nonneg (by exact_mod_cast (chebyshev30Partial_bounds M).1) (Chebyshev.psi_nonneg _)
  linarith [chebyshevU_eq_sum_by_parts hx (M := M) (le_max_left _ _)]

private theorem chebyshevU_le_chebyshevPsi {x : ℝ} (hx : 0 ≤ x) :
    chebyshevU x ≤ Chebyshev.psi x := by
  set M := max ⌊x⌋₊ 1
  rw [chebyshevU_eq_sum_by_parts hx (M := M) (le_max_left _ _)]
  have hM1 : 1 ≤ M := le_max_right _ _
  have hsum : ∑ m ∈ Ico 1 M, (chebyshev30Partial m : ℝ) *
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) ≤
      ∑ m ∈ Ico 1 M, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) :=
    Finset.sum_le_sum fun m hm =>
      mul_le_of_le_one_left (psi_div_step_nonneg hx (mem_Ico.mp hm).1)
        (by exact_mod_cast (chebyshev30Partial_bounds m).2)
  have htel : ∑ m ∈ Ico 1 M, (Chebyshev.psi (x / m) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
      Chebyshev.psi x - Chebyshev.psi (x / M) := by
    rw [sum_Ico_psi_div_step hM1]
    simp only [Nat.cast_one, div_one]
  have hlast : (chebyshev30Partial M : ℝ) * Chebyshev.psi (x / M) ≤ Chebyshev.psi (x / M) :=
    mul_le_of_le_one_left (Chebyshev.psi_nonneg _)
      (by exact_mod_cast (chebyshev30Partial_bounds M).2)
  linarith

private theorem chebyshevT_ge {y : ℝ} (hy : 0 ≤ y) :
    y * Real.log y - y - Real.log (max y 1) / 2 ≤ chebyshevT y := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT0 : chebyshevT y = 0 := by simp [chebyshevT, hfl]
    have hmax : max y 1 = 1 := max_eq_right hy1.le
    rw [hT0, hmax, Real.log_one, zero_div, sub_zero]
    have hly : Real.log y ≤ 0 := Real.log_nonpos hy hy1.le
    nlinarith
  · have hy_ge1 : 1 ≤ y := not_lt.mp hy1
    have hmax : max y 1 = y := max_eq_left hy_ge1
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.one_le_floor_iff y |>.mpr hy_ge1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hst := Stirling.le_log_factorial_stirling (by omega : N ≠ 0)
    have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
    have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
    have hlog_div : (N : ℝ) * (Real.log y - Real.log N) ≤ y - N := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) hN0)
      rw [Real.log_div (by linarith) hN0.ne'] at h
      have hmul := mul_le_mul_of_nonneg_left h hN0.le
      rwa [mul_sub_one, mul_div_cancel₀ _ hN0.ne'] at hmul
    have hdiff_yN : y * Real.log y - y - (N * Real.log N - N) ≤ Real.log y := by
      have h1 : y * Real.log y - y - (N * Real.log N - N) =
          (y - N) * Real.log y + N * (Real.log y - Real.log N) - (y - N) := by ring
      have h2 : (y - N) * Real.log y ≤ 1 * Real.log y :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hy_ge1)
      linarith
    have hy_le_2N : y ≤ 2 * (N : ℝ) := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
    have hlog_2N : Real.log y ≤ Real.log 2 + Real.log N := by
      rw [← Real.log_mul two_ne_zero hN0.ne']
      exact Real.log_le_log (by linarith) hy_le_2N
    have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul two_ne_zero Real.pi_pos.ne'
    have hlog_pi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
    rw [hmax, chebyshevT]
    dsimp only [N] at hst ⊢
    linarith

private theorem chebyshevT_le {y : ℝ} (hy : 0 ≤ y) :
    chebyshevT y ≤ y * Real.log y - y + Real.log (max y 1) / 2 + 1 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT0 : chebyshevT y = 0 := by simp [chebyshevT, hfl]
    have hmax : max y 1 = 1 := max_eq_right hy1.le
    rw [hT0, hmax, Real.log_one, zero_div, add_zero]
    rcases eq_or_lt_of_le hy with rfl | hy0
    · norm_num
    · have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy0)
      rw [one_div, Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h hy0.le
      rw [mul_sub_one, mul_inv_cancel₀ hy0.ne'] at hmul
      linarith
  · have hy_ge1 : 1 ≤ y := not_lt.mp hy1
    have hmax : max y 1 = y := max_eq_left hy_ge1
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.one_le_floor_iff y |>.mpr hy_ge1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hy0 : 0 < y := by linarith
    have hst := Cslib.ForMathlib.Stirling.log_factorial_le_stirling hN1
    have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
    have hlog_div : y - N ≤ y * (Real.log y - Real.log N) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hN0 hy0)
      rw [Real.log_div hN0.ne' hy0.ne'] at h
      have hmul := mul_le_mul_of_nonneg_left h hy0.le
      rw [mul_sub_one, mul_div_cancel₀ _ hy0.ne'] at hmul
      linarith
    have hdiff_Ny : (N : ℝ) * Real.log N - N ≤ y * Real.log y - y := by
      have h1 : y * Real.log y - y - (N * Real.log N - N) =
          (y * (Real.log y - Real.log N) - (y - N)) + (y - N) * Real.log N := by ring
      have h2 : 0 ≤ (y - N) * Real.log N :=
        mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hN1))
      linarith
    have hlog_Ny : Real.log N ≤ Real.log y := Real.log_le_log hN0 hN_le
    rw [hmax, chebyshevT]
    dsimp only [N] at hst ⊢
    linarith

private theorem chebyshevU_main_algebra {x : ℝ} (hx : 0 < x) :
    (x * Real.log x - x) + (x / 30 * Real.log (x / 30) - x / 30) -
        (x / 2 * Real.log (x / 2) - x / 2) - (x / 3 * Real.log (x / 3) - x / 3) -
        (x / 5 * Real.log (x / 5) - x / 5) =
      (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num),
    Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num),
    show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_max_div_le {x d : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    Real.log (max (x / d) 1) ≤ Real.log x := by
  refine Real.log_le_log (by positivity) (max_le ?_ hx)
  exact div_le_self (by linarith) hd

private theorem chebyshevU_ge {x : ℝ} (hx : 1 ≤ x) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x -
        5 / 2 * Real.log x - 3 ≤ chebyshevU x := by
  have hl1 : Real.log (max x 1) ≤ Real.log x := by rw [max_eq_left hx]
  rw [chebyshevU]
  linarith [chebyshevT_ge (by linarith : 0 ≤ x), chebyshevT_ge (by linarith : 0 ≤ x / 30),
    chebyshevT_le (by linarith : 0 ≤ x / 2), chebyshevT_le (by linarith : 0 ≤ x / 3),
    chebyshevT_le (by linarith : 0 ≤ x / 5), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 30),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 2), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 3),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 5), chebyshevU_main_algebra (by linarith : 0 < x)]

private theorem chebyshevU_le {x : ℝ} (hx : 1 ≤ x) :
    chebyshevU x ≤
      (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x +
        5 / 2 * Real.log x + 2 := by
  have hl1 : Real.log (max x 1) ≤ Real.log x := by rw [max_eq_left hx]
  rw [chebyshevU]
  linarith [chebyshevT_le (by linarith : 0 ≤ x), chebyshevT_le (by linarith : 0 ≤ x / 30),
    chebyshevT_ge (by linarith : 0 ≤ x / 2), chebyshevT_ge (by linarith : 0 ≤ x / 3),
    chebyshevT_ge (by linarith : 0 ≤ x / 5), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 30),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 2), log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 3),
    log_max_div_le hx (by norm_num : (1 : ℝ) ≤ 5), chebyshevU_main_algebra (by linarith : 0 < x)]

/-- Internal companion Chebyshev 30-identity lower bound on `Chebyshev.psi x` for `1 ≤ x`, using
`A = 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5` (not stated in
[RosserSchoenfeld1962], eq. (5.3), which states only the upper bound). -/
private theorem chebyshevPsi_ge_chebyshev30 {x : ℝ} (hx : 1 ≤ x) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x -
        5 / 2 * Real.log x - 3 ≤ Chebyshev.psi x :=
  (chebyshevU_ge hx).trans (chebyshevU_le_chebyshevPsi (by linarith))

private theorem psi_telescope_six_pow (x : ℝ) (K : ℕ) (hx : 0 ≤ x)
    (hsmall : x / (6 : ℝ) ^ (K + 1) < 2) :
    Chebyshev.psi x ≤ ∑ k ∈ range (K + 1), chebyshevU (x / (6 : ℝ) ^ k) := by
  have htel := Finset.sum_range_sub' (fun k => Chebyshev.psi (x / (6 : ℝ) ^ k)) (K + 1)
  simp only [pow_zero, div_one, Chebyshev.psi_eq_zero_of_lt_two hsmall, sub_zero] at htel
  rw [← htel]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [div_div, ← pow_succ] using
    chebyshevPsi_sub_div_six_le_chebyshevU (x := x / (6 : ℝ) ^ k) (by positivity)

private theorem sum_range_log_div_six_pow {x : ℝ} (hx : 1 ≤ x) :
    let K := ⌊Real.log x / Real.log 6⌋₊
    ∑ k ∈ range (K + 1), Real.log (x / (6 : ℝ) ^ k) ≤
      Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8 := by
  intro K
  have hsum_k : (∑ k ∈ range (K + 1), (k : ℝ)) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
    have h := congrArg ((↑) : ℕ → ℝ) (Finset.sum_range_id_mul_two (K + 1))
    simp only [Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h
    linarith
  rw [show ∑ k ∈ range (K + 1), Real.log (x / (6 : ℝ) ^ k) =
      Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8 -
        Real.log 6 / 2 * (Real.log x / Real.log 6 - K - 1 / 2) ^ 2 by
    simp only [Real.log_div (by linarith : x ≠ 0) (by positivity : (6 : ℝ) ^ _ ≠ 0),
      Real.log_pow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, hsum_k, Nat.cast_add, Nat.cast_one]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 6)).ne']
    ring]
  nlinarith [sq_nonneg (Real.log x / Real.log 6 - K - 1 / 2),
    Real.log_pos (by norm_num : (1 : ℝ) < 6)]

/-- Chebyshev's 30-identity upper bound on `Chebyshev.psi x` for `1 ≤ x`. Here `6 / 5 * A =
1.2 * a` and our proof's `chebyshevU_le` + `sum_range_log_div_six_pow` remainder coefficients
`(5 / (4 * Real.log 6), 5 / 4 + 2 / Real.log 6, 5 / 16 * Real.log 6 + 2)` round up conservatively
to `(3 / 4, 5 / 2, 3)`, strictly below `(3 * log x + 5)(log x + 1) = 3 * (log x)^2 + 8 * log x
+ 5` in [RosserSchoenfeld1962], Section 5, Theorem 25, eq. (5.3), p. 77, so this bound strictly
implies eq. (5.3)'s `<` inequality for `1 ≤ x`. -/
theorem chebyshevPsi_le_chebyshev30 {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤
      6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * x +
        3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 := by
  set A := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  set K := ⌊Real.log x / Real.log 6⌋₊
  have hK := Nat.floor_le (div_nonneg (Real.log_nonneg hx) hlog6_pos.le)
  have hsmall : x / (6 : ℝ) ^ (K + 1) < 2 := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [(Real.log_lt_log_iff (by linarith) (by positivity)).mp (by
      rw [Real.log_pow]; push_cast
      exact (div_lt_iff₀ hlog6_pos).mp (Nat.lt_floor_add_one _) :
        Real.log x < Real.log ((6 : ℝ) ^ (K + 1)))])
  have hge1 : ∀ k ∈ range (K + 1), 1 ≤ x / (6 : ℝ) ^ k := fun k hk =>
    (one_le_div (by positivity)).mpr ((Real.log_le_log_iff (by positivity) (by linarith)).mp
      ((Real.log_pow 6 k).symm ▸ (le_div_iff₀ hlog6_pos).mp
        ((by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk) : (k : ℝ) ≤ K).trans hK)))
  have hlog6 : (1791 / 1000 : ℝ) < Real.log 6 ∧ Real.log 6 < 1793 / 1000 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9],
      by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]⟩
  have hsum_A : ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) ≤ 6 / 5 * A * x := by
    have hgeom : ∑ k ∈ range (K + 1), (1 / 6 : ℝ) ^ k ≤ 6 / 5 := by
      rw [Finset.range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).trans_eq
        (by norm_num)
    rw [show ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) =
        A * x * ∑ k ∈ range (K + 1), (1 / 6 : ℝ) ^ k by
      simp only [Finset.mul_sum, div_eq_mul_inv, one_mul, inv_pow, mul_assoc]]
    exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg
      (by dsimp only [A]; linarith [chebyshevA_bounds.1]) (by linarith))).trans_eq (by ring)
  have hquad : 5 / 2 * (Real.log x ^ 2 / (2 * Real.log 6) + Real.log x / 2 + Real.log 6 / 8) +
        2 * (Real.log x / Real.log 6 + 1) ≤ 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 16 * Real.log 6 by linarith)
    field_simp [show Real.log 6 ≠ 0 by linarith]
    nlinarith [sq_nonneg (Real.log x), Real.log_nonneg hx,
      show (0 : ℝ) ≤ 12 * Real.log 6 - 20 by linarith,
      show (0 : ℝ) ≤ 1793 / 1000 - Real.log 6 by linarith, show (0 : ℝ) ≤ Real.log 6 by linarith]
  have hsum_le : ∑ k ∈ range (K + 1), chebyshevU (x / (6 : ℝ) ^ k) ≤
      ∑ k ∈ range (K + 1), A * (x / (6 : ℝ) ^ k) +
        5 / 2 * ∑ k ∈ range (K + 1), Real.log (x / (6 : ℝ) ^ k) + ((K : ℝ) + 1) * 2 := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
      Finset.sum_le_sum fun k hk => chebyshevU_le (hge1 k hk)
  have htel := psi_telescope_six_pow x K (by linarith) hsmall
  linarith [sum_range_log_div_six_pow hx]

/-! ### Dyadic prime-counting bounds: Corollary 3, eqs. (3.8)–(3.9) -/

private theorem theta_sub_le_primeCounting_sub_mul_log {x : ℝ} (hx : 1 / 2 ≤ x) :
    Chebyshev.theta (2 * x) - Chebyshev.theta x ≤
      ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log (2 * x) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊2 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hle : ∑ p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p ≤
      ∑ _p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log (2 * x) := by
    refine Finset.sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos
    · have hp_le : p ≤ ⌊2 * x⌋₊ := Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1
      exact (Nat.cast_le.mpr hp_le).trans (Nat.floor_le (by linarith))
  refine hle.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem primeCounting_sub_mul_log_le_theta_sub {x : ℝ} (hx : 0 < x) :
    ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log x ≤
      Chebyshev.theta (2 * x) - Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊2 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hle : ∑ _p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log x ≤
      ∑ p ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p := by
    refine Finset.sum_le_sum fun p hp => Real.log_le_log hx ?_
    have hp_not : ¬ p ≤ ⌊x⌋₊ := fun h => (mem_sdiff.mp hp).2
      (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1⟩)
    exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast (not_le.mp hp_not))
  refine le_trans ?_ hle
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private theorem theta_sub_le_psi_sub (x : ℝ) :
    Chebyshev.theta (2 * x) - Chebyshev.theta x ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
  have hdiff : Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x) -
      (Chebyshev.psi x - Chebyshev.theta x) ≥ 0 := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    rcases le_total x 0 with hx | hx
    · have hx2 : ⌊2 * x⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
      have hx1 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx
      simp [hx2, hx1]
    · exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))))
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  linarith

private theorem log_pow_two_five_lt (x : ℝ) (a b : ℕ) (B : ℝ) (h : x = 2 ^ a * 5 ^ b)
    (hB : (a : ℝ) * (69315 / 100000) + b * (160944 / 100000) < B) :
    Real.log x < B := by
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 : Real.log 2 ≤ 69315 / 100000 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h5 : Real.log 5 ≤ 160944 / 100000 := Real.log_five_lt_d9.le.trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg b)]

private theorem log_pow_two_five_gt (x : ℝ) (a b : ℕ) (B : ℝ) (h : x = 2 ^ a * 5 ^ b)
    (hB : B < (a : ℝ) * (69314 / 100000) + b * (160943 / 100000)) :
    B < Real.log x := by
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 : (69314 / 100000 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
  have h5 : (160943 / 100000 : ℝ) ≤ Real.log 5 := Real.log_five_gt_d9.le.trans' (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg b)]

private theorem chebyshevPsi_ge_div {c : ℝ} (x₀ : ℝ) {x : ℝ} (hc : 0 < c) (hcx₀ : 3 ≤ c * x₀)
    (hx : x₀ ≤ x) :
    c * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) -
        5 / 2 * (Real.log (c * x₀) / x₀) - 3 * (1 / x₀) ≤ Chebyshev.psi (c * x) / x := by
  have hx₀0 : 0 < x₀ := by nlinarith
  have hx0 : 0 < x := by linarith
  have h := div_le_div_of_nonneg_right (chebyshevPsi_ge_chebyshev30 (x := c * x) (by nlinarith))
    hx0.le
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans hcx₀)
      (Real.exp_one_lt_three.le.trans (by nlinarith)) (by nlinarith : c * x₀ ≤ c * x)) hc.le
  have hinv : 1 / x ≤ 1 / x₀ := one_div_le_one_div_of_le hx₀0 hx
  have hl1 : Real.log (c * x) / x = c * (Real.log (c * x) / (c * x)) := by
    field_simp [hx0.ne', hc.ne']
  have hl2 : Real.log (c * x₀) / x₀ = c * (Real.log (c * x₀) / (c * x₀)) := by
    field_simp [hx₀0.ne', hc.ne']
  rw [show ((7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * (c * x) -
        5 / 2 * Real.log (c * x) - 3) / x =
      c * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) -
        5 / 2 * (Real.log (c * x) / x) - 3 * (1 / x) by field_simp [hx0.ne']] at h
  linarith

private theorem chebyshevPsi_le_div {c : ℝ} (x₀ : ℝ) {x : ℝ} (hc : 0 < c) (hcx₀ : 9 ≤ c * x₀)
    (hx : x₀ ≤ x) :
    Chebyshev.psi (c * x) / x ≤
      c * (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5)) +
        3 / 4 * (Real.log (c * x₀) ^ 2 / x₀) + 5 / 2 * (Real.log (c * x₀) / x₀) + 3 * (1 / x₀) := by
  have hx₀0 : 0 < x₀ := by nlinarith
  have hx0 : 0 < x := by linarith
  have h := div_le_div_of_nonneg_right (chebyshevPsi_le_chebyshev30 (x := c * x) (by nlinarith))
    hx0.le
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans (by linarith))
      (Real.exp_one_lt_three.le.trans (by nlinarith)) (by nlinarith : c * x₀ ≤ c * x)) hc.le
  have hlog2 := mul_le_mul_of_nonneg_left
    (log_sq_div_anti (exp_two_le_nine.trans hcx₀) (by nlinarith : c * x₀ ≤ c * x)) hc.le
  have hinv : 1 / x ≤ 1 / x₀ := one_div_le_one_div_of_le hx₀0 hx
  have hl1 : Real.log (c * x) / x = c * (Real.log (c * x) / (c * x)) := by
    field_simp [hx0.ne', hc.ne']
  have hl2 : Real.log (c * x₀) / x₀ = c * (Real.log (c * x₀) / (c * x₀)) := by
    field_simp [hx₀0.ne', hc.ne']
  have hs1 : Real.log (c * x) ^ 2 / x = c * (Real.log (c * x) ^ 2 / (c * x)) := by
    field_simp [hx0.ne', hc.ne']
  have hs2 : Real.log (c * x₀) ^ 2 / x₀ = c * (Real.log (c * x₀) ^ 2 / (c * x₀)) := by
    field_simp [hx₀0.ne', hc.ne']
  rw [show (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * (c * x) +
        3 / 4 * Real.log (c * x) ^ 2 + 5 / 2 * Real.log (c * x) + 3) / x =
      c * (6 / 5 * (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5)) +
        3 / 4 * (Real.log (c * x) ^ 2 / x) + 5 / 2 * (Real.log (c * x) / x) + 3 * (1 / x) by
      field_simp [hx0.ne']] at h
  linarith

private theorem psi_rpow_div_le {x : ℝ} (hx : 3200 ≤ x) (k : ℕ) (B C : ℝ) (hk : 2 ≤ k)
    (hB : 0 ≤ B ∧ (6400 : ℝ) ≤ B ^ k) (hC : B * (139 / 100 : ℝ) / 3200 ≤ C) :
    Chebyshev.psi ((2 * x) ^ ((k : ℝ)⁻¹)) / x ≤ C := by
  set y : ℝ := (2 * x) ^ ((k : ℝ)⁻¹)
  have hx0 : 0 < x := by linarith
  have hfl : 1 ≤ ⌊y⌋₊ :=
    (Nat.one_le_floor_iff y).mpr (Real.one_le_rpow (by linarith) (by positivity))
  have hpsi : Chebyshev.psi y ≤ y * Real.log 4 := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
    calc Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ)
        ≤ Real.log ((4 ^ ⌊y⌋₊ : ℕ) : ℝ) := Real.log_le_log
            (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))
            (Nat.cast_le.mpr (Nat.lcmUpto_lt_four_pow _ hfl).le)
      _ = (⌊y⌋₊ : ℝ) * Real.log 4 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ y * Real.log 4 := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
            (Real.log_nonneg (by norm_num))
  have hy_div : y / x ≤ (6400 : ℝ) ^ ((k : ℝ)⁻¹) / 3200 := by
    have heq : ∀ z : ℝ, 0 < z → (2 * z) ^ ((k : ℝ)⁻¹) / z =
        (2 : ℝ) ^ ((k : ℝ)⁻¹) * z ^ ((k : ℝ)⁻¹ - 1) := fun z hz => by
      rw [Real.mul_rpow (by norm_num) hz.le, mul_div_assoc, ← Real.rpow_sub_one hz.ne']
    rw [heq x hx0, show (6400 : ℝ) ^ ((k : ℝ)⁻¹) / 3200 = (2 : ℝ) ^ ((k : ℝ)⁻¹) *
        (3200 : ℝ) ^ ((k : ℝ)⁻¹ - 1) by rw [← heq 3200 (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (sub_nonpos.mpr
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))))) (by positivity)
  have hBr : (6400 : ℝ) ^ ((k : ℝ)⁻¹) ≤ B := (Real.rpow_inv_le_iff_of_pos (by norm_num) hB.1
    (by exact_mod_cast (by omega : 0 < k))).mpr (by simpa only [Real.rpow_natCast] using hB.2)
  have hlog4 : Real.log 4 ≤ (139 / 100 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
  calc Chebyshev.psi y / x ≤ y * Real.log 4 / x := div_le_div_of_nonneg_right hpsi hx0.le
    _ = y / x * Real.log 4 := by ring
    _ ≤ ((6400 : ℝ) ^ ((k : ℝ)⁻¹) / 3200) * Real.log 4 :=
        mul_le_mul_of_nonneg_right hy_div (Real.log_nonneg (by norm_num))
    _ ≤ B * (139 / 100 : ℝ) / 3200 := by
        rw [div_mul_eq_mul_div]; gcongr; exact hB.1
    _ ≤ C := hC

private theorem large_lower_38 {x : ℝ} (hx : 3200 ≤ x) :
    3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  set P := (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)
  have hx0 : 0 < x := by linarith
  have hlog_mul : Real.log (2 * x) ≤ 1086 / 1000 * Real.log x := by
    rw [Real.log_mul two_ne_zero hx0.ne']
    linarith [Real.log_two_lt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3200) hx,
      log_pow_two_five_gt 3200 7 2 (807 / 100) (by norm_num) (by norm_num)]
  have hpsi2x := chebyshevPsi_ge_div (c := 2) 3200 (by norm_num) (by norm_num) hx
  have hpsix := by simpa only [one_mul] using chebyshevPsi_le_div 3200 one_pos (by norm_num) hx
  have hr2 := psi_rpow_div_le hx 2 80 (366 / 10000) le_rfl (by norm_num) (by norm_num)
  have hr3 := psi_rpow_div_le hx 3 19 (12 / 1000) (by norm_num) (by norm_num) (by norm_num)
  have hr5 := psi_rpow_div_le hx 5 6 (52 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have hcp := div_le_div_of_nonneg_right
    (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (2 * x)) hx0.le
  simp only [Nat.cast_ofNat, sub_div, add_div] at hr2 hr3 hr5 hcp
  have hlog3200 := log_pow_two_five_lt 3200 7 2 (808 / 100) (by norm_num) (by norm_num)
  have htheta : 652 / 1000 < Chebyshev.theta (2 * x) / x - Chebyshev.theta x / x := by
    linarith [chebyshevA_bounds.1, hlog3200,
      pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog3200.le 2,
      log_pow_two_five_lt (2 * 3200) 8 2 (877 / 100) (by norm_num) (by norm_num),
      div_le_div_of_nonneg_right (Chebyshev.theta_le_psi x) hx0.le]
  have hmul : P * Real.log (2 * x) ≤ 1086 / 5000 * (P * (5 * Real.log x)) :=
    (mul_le_mul_of_nonneg_left hlog_mul (sub_nonneg.mpr (Nat.cast_le.mpr
      (Nat.monotone_primeCounting (Nat.floor_mono (by linarith)))))).trans_eq (by ring)
  exact (div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos (by linarith)))).mpr (by
    linarith [(lt_div_iff₀ hx0).mp (sub_div _ _ x ▸ htheta),
      theta_sub_le_primeCounting_sub_mul_log (by linarith : 1 / 2 ≤ x)])

private theorem large_upper_39 {x : ℝ} (hx : 1000 ≤ x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpsi2x := chebyshevPsi_le_div (c := 2) 1000 (by norm_num) (by norm_num) hx
  have hpsix := by simpa only [one_mul] using chebyshevPsi_ge_div 1000 one_pos (by norm_num) hx
  have hlog2k := log_pow_two_five_lt (2 * 1000) 4 3 (761 / 100) (by norm_num) (by norm_num)
  have hdiff_div : (Chebyshev.psi (2 * x) - Chebyshev.psi x) / x < 7 / 5 := by
    linarith [chebyshevA_bounds.2, hlog2k,
      pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog2k.le 2,
      log_pow_two_five_lt 1000 3 3 (691 / 100) (by norm_num) (by norm_num),
      show (Chebyshev.psi (2 * x) - Chebyshev.psi x) / x =
        Chebyshev.psi (2 * x) / x - Chebyshev.psi x / x by ring]
  exact ((lt_div_iff₀ hlogx).mpr (((primeCounting_sub_mul_log_le_theta_sub hx0).trans
    (theta_sub_le_psi_sub x)).trans_lt ((div_lt_iff₀ hx0).mp hdiff_div))).trans_eq (by ring)

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.8)**: for every real `x ≥ 41 / 2`,
`3 * x / (5 * Real.log x) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)`
([RosserSchoenfeld1962], p. 69). Proved unconditionally and elementarily from Chebyshev's
30-identity (`x ≥ 3200`) and the kernel-verified `primeTree6400` (`41 / 2 ≤ x < 3200`). -/
theorem three_fifths_div_log_lt_primeCounting_two_mul_sub {x : ℝ} (hx : 41 / 2 ≤ x) :
    3 * x / (5 * Real.log x) <
      (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  by_cases h3200 : 3200 ≤ x
  · exact large_lower_38 h3200
  · by_cases h21 : 21 ≤ x
    · exact finite_lower_38 h21 (not_le.mp h3200)
    · have hfl : ⌊x⌋₊ = 20 ∧ ⌊2 * x⌋₊ = 41 := ⟨(Nat.floor_eq_iff (by linarith)).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩, (Nat.floor_eq_iff (by linarith)).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      have hpi20 : Nat.primeCounting 20 = 8 := by rw [← primeTree6400_pi_eq (by norm_num)]; decide
      have hpi41 : Nat.primeCounting 41 = 13 := by rw [← primeTree6400_pi_eq (by norm_num)]; decide
      have hlogx : (299 / 100 : ℝ) < Real.log x := (log_pow_two_five_gt 20 2 1 (299 / 100)
        (by norm_num) (by norm_num)).trans_le (Real.log_le_log (by norm_num) (by linarith))
      rw [hfl.1, hfl.2, hpi20, hpi41, div_lt_iff₀ (by positivity)]
      nlinarith [show ((13 : ℕ) : ℝ) - ((8 : ℕ) : ℝ) = 5 by norm_num]

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.9), left inequality** (real-endpoint
Bertrand's postulate): for every real `x > 1`,
`0 < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)`
([RosserSchoenfeld1962], p. 69). -/
theorem primeCounting_two_mul_sub_pos {x : ℝ} (hx : 1 < x) :
    (0 : ℝ) < (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.pos_iff_ne_zero.mp ((Nat.one_le_floor_iff x).mpr hx.le))
  have hp2x : p ≤ ⌊2 * x⌋₊ := hp2n.trans (Nat.le_floor (by
    simpa [Nat.cast_mul] using mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ x))
      zero_le_two))
  have hsub : Nat.primesLE ⌊x⌋₊ ⊂ Nat.primesLE ⌊2 * x⌋₊ :=
    ⟨Nat.primesLE_mono (Nat.floor_mono (by linarith)), fun h =>
      (Nat.not_lt_of_ge (Nat.le_of_mem_primesLE (h (Nat.mem_primesLE.mpr ⟨hp2x, hp⟩)))) hnp⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, sub_pos]
  exact_mod_cast Finset.card_lt_card hsub

private theorem small_upper_39_step (n p1 p2 p3 : ℕ) {x : ℝ} (bound : ℝ)
    (hx_lo : (n : ℝ) ≤ x) (hx_hi : x < (n : ℝ) + 1)
    (hp1 : Nat.primeCounting n = p1) (hp2 : Nat.primeCounting (2 * n) = p2)
    (hp3 : Nat.primeCounting (2 * n + 1) = p3)
    (h1 : (p2 : ℝ) - p1 ≤ 1) (hp3_gt : p1 < p3)
    (h2 : ((p3 : ℝ) - p1) * bound ≤ 7 / 5 * ((n : ℝ) + 1 / 2))
    (hlog_x : Real.log x < x) (hlog_b : Real.log x < bound) (hlog_pos : 0 < Real.log x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      7 * x / (5 * Real.log x) := by
  have hfl_x : ⌊x⌋₊ = n :=
    Nat.floor_eq_iff (by linarith) |>.mpr ⟨hx_lo, by exact_mod_cast hx_hi⟩
  rw [hfl_x, hp1, lt_div_iff₀ (by positivity)]
  by_cases hhalf : x < (n : ℝ) + 1 / 2
  · have hfl_2x : ⌊2 * x⌋₊ = 2 * n := Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_2x, hp2]
    nlinarith
  · have hge : (n : ℝ) + 1 / 2 ≤ x := not_lt.mp hhalf
    have hfl_2x : ⌊2 * x⌋₊ = 2 * n + 1 := Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl_2x, hp3]
    have hp3_pos : (0 : ℝ) < (p3 : ℝ) - p1 := sub_pos.mpr (by exact_mod_cast hp3_gt)
    have hmul := mul_lt_mul_of_pos_left hlog_b hp3_pos
    linarith

/-- **Rosser–Schoenfeld (1962) Theorem 2, Corollary 3, eq. (3.9), right inequality**: for every
real `x > 1`,
`(Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x)`
([RosserSchoenfeld1962], p. 69). Proved unconditionally and elementarily from Chebyshev's
30-identity (`x ≥ 1000`, using monotonicity of `ψ - θ` to avoid `√x` error terms), the
kernel-verified `primeTree6400` (`3 ≤ x < 1000`), and small-interval checks (`1 < x < 3`). -/
theorem primeCounting_two_mul_sub_lt_seven_fifths_div_log {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 7 * x / (5 * Real.log x) := by
  by_cases h1000 : 1000 ≤ x
  · exact large_upper_39 h1000
  · by_cases h3 : 3 ≤ x
    · exact finite_upper_39 h3 (not_le.mp h1000)
    · have hx3 : x < 3 := not_le.mp h3
      have hlogx : 0 < Real.log x := Real.log_pos hx
      have hlog_lt_x : Real.log x < x :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
      by_cases hx2 : x < 2
      · exact small_upper_39_step 1 0 1 2 (7 / 10) (by norm_num; linarith)
          (by norm_num; linarith) Nat.primeCounting_one (by decide) (by decide) (by norm_num)
          (by norm_num) (by norm_num) hlog_lt_x ((Real.log_lt_log (by linarith) hx2).trans
            (Real.log_two_lt_d9.trans (by norm_num))) hlogx
      · exact small_upper_39_step 2 1 2 3 (11 / 10) (by norm_num; exact not_lt.mp hx2)
          (by norm_num; linarith) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
          (by norm_num) hlog_lt_x ((Real.log_lt_log (by linarith) hx3).trans
            (Real.log_three_lt_d9.trans (by norm_num))) hlogx

/-! ### Non-vacuity and boundary witnesses -/

private example :
    3 * (41 / 2 : ℝ) / (5 * Real.log (41 / 2)) <
      (Nat.primeCounting ⌊2 * (41 / 2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(41 / 2 : ℝ)⌋₊ : ℝ) :=
  three_fifths_div_log_lt_primeCounting_two_mul_sub le_rfl

private example :
    (0 : ℝ) < (Nat.primeCounting ⌊2 * (2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(2 : ℝ)⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊2 * (2 : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊(2 : ℝ)⌋₊ : ℝ) <
        7 * (2 : ℝ) / (5 * Real.log 2) :=
  ⟨primeCounting_two_mul_sub_pos one_lt_two,
    primeCounting_two_mul_sub_lt_seven_fifths_div_log one_lt_two⟩

private example :
    (0 : ℝ) < (Nat.primeCounting ⌊2 * (5 / 4 : ℝ)⌋₊ : ℝ) -
        (Nat.primeCounting ⌊(5 / 4 : ℝ)⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊2 * (5 / 4 : ℝ)⌋₊ : ℝ) -
          (Nat.primeCounting ⌊(5 / 4 : ℝ)⌋₊ : ℝ) <
        7 * (5 / 4 : ℝ) / (5 * Real.log (5 / 4)) :=
  ⟨primeCounting_two_mul_sub_pos (by norm_num),
    primeCounting_two_mul_sub_lt_seven_fifths_div_log (by norm_num)⟩

end Cslib.ForMathlib.NumberTheory
