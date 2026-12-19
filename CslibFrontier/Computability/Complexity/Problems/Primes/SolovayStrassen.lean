/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Foundations.NumberTheory.Primality.EulerLiars
import CslibFrontier.Computability.Complexity.Problems.Primes.BaseSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Tactic.PolyTime

/-!
# The Solovay–Strassen primality verifier

The Solovay–Strassen test [Solovay and Strassen][SolovayStrassen1977] (Abstract, *SIAM J. Comput.*
6(1), 1977, p. 84, public abstract at DOI `10.1137/0206006`) is a polynomial-time one-sided-error
verifier for the non-primes (composite numbers, `0`, and `1`) given in binary (`encNat`), placing
the non-primes in `RP` and the primes in `coRP`. On an odd `n > 2`, it reads a random word `r` of
`2 |n|` bits (where `|n|` is the binary length of `n`), takes the base
`a = 1 + (ofBits r mod (n - 1))` in `[1, n - 1]`, and accepts, declaring `n` composite, when `a`
fails the Solovay–Strassen round (`SolovayStrassen.passes n a`). Numbers below `2` and even
numbers other than `2` are accepted outright, and `2` is rejected.

One round `SolovayStrassen.passes n a` checks BOTH `Nat.gcd a n = 1` AND Euler's congruence
`a ^ ((n - 1) / 2) ≡ J(a | n) (mod n)`, where `J(a | n)` is computed by the counted binary
reciprocity loop (`Turing.MultiTapeTM.BinaryJacobi`) and modular exponentiation by `powMod`. The
coprimality check matches `gcd(a, n) = 1` in [SolovayStrassen1977] and is essential for
correctness, not merely an optimization: `ZMod.eulerLiars n` consists only of units, whereas a
non-unit can satisfy Euler's congruence modulo a non-squarefree composite (for example,
`3 ^ 4 ≡ 0 = J(3 | 9) (mod 9)`).

* A prime is never accepted: every base `1 ≤ a < p` modulo an odd prime `p` is coprime to `p` and
  an Euler liar by Euler's criterion (`ZMod.eulerLiars_eq_top`).
* An odd composite `n` is accepted on at least half of the random words: at most
  `φ(n) / 2 ≤ (n - 2) / 2` bases in `[1, n - 1]` are Euler liars
  (`ZMod.two_mul_card_eulerLiars_le`), and reducing `2 |n|` random bits modulo `n - 1` absorbs the
  modular-reduction bias (`Primes.decidesWithOneSidedError_of_round`), in place of the idealized
  uniform base draw over `{1, …, n - 1}`.

## Source mapping and model conventions

Compared with the single-round specification in the public abstract of [SolovayStrassen1977]
(*SIAM J. Comput.* 6(1), 1977, p. 84, DOI `10.1137/0206006`; the 2-page journal body pp. 84–85,
the 1978 erratum *SIAM J. Comput.* 7(1):118, DOI `10.1137/0207009`, and the textbook exposition
[MotwaniRaghavan95] §14.6 are paywalled and not inspected directly):

* **Total binary input domain:** Solovay–Strassen states the test on odd integers `n`. Here
  `verifier` accepts arbitrary binary naturals (`encNat`), handling `n < 2` and even `n`
  deterministically (`2` rejected, other even `n` and `n < 2` accepted).
* **Fixed-length coin reduction:** in place of an idealized uniform draw over `{1, …, n - 1}`,
  `verifier` consumes `2 |n|` fair coin bits (`2 * Polynomial.X`) and reduces via
  `1 + (ofBits r % (n - 1))`, absorbing the modular bias via `2 ^ (2 |n|) ≥ n ^ 2`.
* **Single-round error bound:** `decidesWithOneSidedError` establishes the single-round error
  `0` on primes and `≤ 1/2` on non-primes (`DecidesWithOneSidedError`). Repeating independently
  `m` times to reach error `≤ 2 ^ (-m)` is provided generically by `Cslib.Complexity` `RP`
  amplification rather than re-proved here.
* **Runtime model:** `passes_polyTime` and `verifier_polyTime` certify multi-tape Turing machine
  polynomial time (`ComputableInPolyTime`) on `encNat` and `encBits`, rather than the abstract's
  `< 6 log₂ n` multiprecision-operation count.

The `Prop`-valued class membership `{n : ℕ | n.Prime} ∈ coRP encNat` is already stated as
`Cslib.Complexity.MillerRabin.primes_mem_coRP` (and also follows from AKS via
`Cslib.Complexity.primes_mem_P` with `P_subset_coRP`). This module exhibits the explicit
Solovay–Strassen verifier, its polynomial-time certificate, and its one-sided error analysis
independently of both.

## Main definitions

* `Cslib.Complexity.SolovayStrassen.passes`: one Solovay–Strassen round for candidate `n` and base
  `a`, checking `Nat.gcd a n = 1` and `a ^ ((n - 1) / 2) ≡ J(a | n) (mod n)`.
* `Cslib.Complexity.SolovayStrassen.verifier`: the one-sided-error verifier for the non-primes.

## Main results

* `Cslib.Complexity.SolovayStrassen.passes_polyTime`: one round is computable in polynomial time.
* `Cslib.Complexity.SolovayStrassen.verifier_polyTime`: the verifier runs in polynomial time.
* `Cslib.Complexity.SolovayStrassen.passes_eq_true_iff`: a round passes exactly on coprime Euler
  liars (`ZMod.eulerLiars n`).
* `Cslib.Complexity.SolovayStrassen.decidesWithOneSidedError`: the verifier decides the non-primes
  with one-sided error, using `2 |n|` random bits.

## References

* [R. Solovay, V. Strassen, *A Fast Monte-Carlo Test for Primality*][SolovayStrassen1977]
  (Abstract, *SIAM J. Comput.* 6(1), 1977, p. 84, DOI `10.1137/0206006`)
* [R. Motwani, P. Raghavan, *Randomized Algorithms*][MotwaniRaghavan95] (secondary textbook
  context, §14.6, paywalled)
-/

public section

open scoped NumberTheorySymbols
open Turing.MultiTapeTM

namespace Cslib.Complexity.SolovayStrassen

/-- One **Solovay–Strassen round** for the candidate `n` with base `a`: `a` is coprime to `n` and
`a ^ ((n - 1) / 2) ≡ J(a | n) (mod n)`, where the Jacobi symbol is evaluated by the counted binary
reciprocity loop (`Turing.MultiTapeTM.BinaryJacobi`). Checking `Nat.gcd a n = 1` is required
because non-units can satisfy Euler's congruence (such as `3 ^ 4 ≡ 0 = J(3 | 9) (mod 9)`). This
holds exactly on Euler liars (`passes_eq_true_iff`). -/
@[expose] def passes (n a : ℕ) : Bool :=
  Nat.gcd a n == 1 &&
    powMod n a ((n - 1) / 2) ==
      (BinaryJacobi.jacobiReadout
        (BinaryJacobi.jacobiStep^[BinaryJacobi.jacobiCount (a, n)]
          (BinaryJacobi.jacobiInit (a, n))) % (n : ℤ)).toNat

/-- The **Solovay–Strassen verifier** for the non-primes. It accepts `n < 2` and even `n ≠ 2`,
rejects `2`, and on an odd `n > 2` accepts exactly when the base `1 + (ofBits r mod (n - 1))` fails
the Solovay–Strassen round. -/
@[expose] def verifier (x : ℕ × List Bool) : Bool :=
  if x.1 < 2 then true
  else if x.1 % 2 = 0 then x.1 != 2
  else !passes x.1 (1 + ofBits x.2 % (x.1 - 1))

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

/-- A Solovay–Strassen round is computable in polynomial time. -/
theorem passes_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => passes p.1 p.2) (encProd encNat encNat) encBool := by
  have heq : (fun p : ℕ × ℕ => passes p.1 p.2) = fun p =>
      Nat.gcd p.2 p.1 == 1 &&
        powMod p.1 p.2 ((p.1 - 1) / 2) == (J((p.2 : ℤ) | p.1) % (p.1 : ℤ)).toNat := by
    funext p
    simp only [passes, BinaryJacobi.jacobiReadout_iterate_jacobiStep]
  rw [heq]
  have hgcd : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.2 p.1)
      (encProd encNat encNat) encNat := by fun_prop
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => powMod p.1 p.2 ((p.1 - 1) / 2))
      (encProd encNat encNat) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  have hjac : ComputableInPolyTime (fun p : ℕ × ℕ => (J((p.2 : ℤ) | p.1) % (p.1 : ℤ)).toNat)
      (encProd encNat encNat) encNat := by fun_prop
  exact ComputableInPolyTime.bool_and' (hgcd.beq (.const 1)) (hpow.beq hjac)

/-- The Solovay–Strassen verifier is computable in polynomial time. -/
theorem verifier_polyTime :
    ComputableInPolyTime verifier (encProd encNat encBits) encBool := by
  have _ := passes_polyTime
  polytime [verifier]

/-- A Solovay–Strassen round for `n` with base `a` passes exactly when `a` is coprime to `n` and
lifts to an Euler liar modulo `n`. -/
theorem passes_eq_true_iff (n a : ℕ) :
    passes n a = true ↔ ∃ h : Nat.Coprime a n, ZMod.unitOfCoprime a h ∈ ZMod.eulerLiars n := by
  simp only [passes, BinaryJacobi.jacobiReadout_iterate_jacobiStep, Bool.and_eq_true, beq_iff_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · rintro ⟨hgcd, -⟩
      have ha : a = 1 := by simpa using hgcd
      subst ha
      refine ⟨Nat.coprime_one_left 0, ZMod.mem_eulerLiars.2 ?_⟩
      simp
    · rintro ⟨hcop, -⟩
      have ha : a = 1 := Nat.coprime_zero_right _ |>.1 hcop
      subst ha
      simp [powMod]
  · have : NeZero n := ⟨hn.ne'⟩
    have hpow : powMod n a ((n - 1) / 2) = ((a : ZMod n) ^ ((n - 1) / 2)).val := by
      rw [powMod_of_ne_zero hn.ne', ← Nat.cast_pow, ZMod.val_natCast]
    have hjac : (J((a : ℤ) | n) % (n : ℤ)).toNat = (J((a : ℤ) | n) : ZMod n).val := by
      rw [← ZMod.val_intCast, Int.toNat_natCast]
    rw [hpow, hjac, (ZMod.val_injective n).eq_iff]
    change Nat.Coprime a n ∧ _ ↔ _
    rw [← exists_prop]
    exact exists_congr fun _ => by
      rw [ZMod.mem_eulerLiars, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Int.natCast_emod,
        ← jacobiSym.mod_left]

/-- **The Solovay–Strassen test** decides the non-primes with one-sided error, reading `2 |n|`
random bits on the binary input `n`: every non-prime (including `0`, `1`, and even composites,
which `verifier` accepts outright, and every odd composite) is accepted on at least half of the
random words, and no prime is accepted. Together with `verifier_polyTime`, this formalizes the
single-round Solovay–Strassen test [SolovayStrassen1977] (Abstract, p. 84, DOI
`10.1137/0206006`) using `2 |n|`-bit modular base reduction in place of an ideal uniform draw on
`{1, …, n - 1}`. -/
theorem decidesWithOneSidedError :
    DecidesWithOneSidedError encNat (2 * Polynomial.X) verifier {n | ¬ n.Prime} := by
  refine Primes.decidesWithOneSidedError_of_round (round := passes) (fun n hodd h1 hn => ?_)
    (fun n hp hodd a ha1 han => ?_)
  · classical
    have : NeZero n := ⟨by omega⟩
    set S := (Finset.range (n - 1)).filter fun v => passes n (1 + v) = true
    have hinj : S.card ≤ Nat.card (ZMod.eulerLiars n) := by
      rw [← Fintype.card_coe S, Nat.card_eq_fintype_card]
      refine Fintype.card_le_of_injective
        (fun v => ⟨ZMod.unitOfCoprime (1 + v.val)
            ((passes_eq_true_iff n (1 + v.val)).1 (Finset.mem_filter.1 v.property).2).1,
          ((passes_eq_true_iff n (1 + v.val)).1 (Finset.mem_filter.1 v.property).2).2⟩) ?_
      intro ⟨v, hv⟩ ⟨w, hw⟩ h
      have hval : ((1 + v : ℕ) : ZMod n) = ((1 + w : ℕ) : ZMod n) := by
        simpa only [ZMod.coe_unitOfCoprime] using
          congrArg (fun x : ZMod.eulerLiars n => ((x : (ZMod n)ˣ) : ZMod n)) h
      have hvlt : v < n - 1 := Finset.mem_range.1 (Finset.mem_filter.1 hv).1
      have hwlt : w < n - 1 := Finset.mem_range.1 (Finset.mem_filter.1 hw).1
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact Subtype.ext (show v = w by omega)
    have hbound := ZMod.two_mul_card_eulerLiars_le hodd h1 hn
    have hlt := Nat.totient_lt n h1
    have hne : n.totient ≠ n - 1 := fun h => hn ((Nat.totient_eq_iff_prime (by omega)).1 h)
    calc 2 * S.card ≤ 2 * Nat.card (ZMod.eulerLiars n) := Nat.mul_le_mul_left 2 hinj
      _ ≤ n.totient := hbound
      _ ≤ n - 2 := by omega
  · have : Fact n.Prime := ⟨hp⟩
    have hcop : Nat.Coprime a n :=
      (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) han)).symm
    exact (passes_eq_true_iff n a).2 ⟨hcop, by
      rw [ZMod.eulerLiars_eq_top (by obtain ⟨k, rfl⟩ := hodd; omega)]
      trivial⟩

-- Compile-time check that `verifier_polyTime` and `decidesWithOneSidedError` place `PRIMES` in
-- `coRP encNat` independently of `MillerRabin.primes_mem_coRP` and AKS (`primes_mem_P`).
example : {n : ℕ | n.Prime} ∈ coRP encNat := by
  rw [mem_coRP, Set.compl_ofPred]
  exact ⟨_, _, verifier_polyTime, decidesWithOneSidedError⟩

end Cslib.Complexity.SolovayStrassen
