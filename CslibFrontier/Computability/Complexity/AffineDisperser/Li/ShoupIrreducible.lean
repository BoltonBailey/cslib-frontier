/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Computability.Complexity.AffineDisperser.Coordinates
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Bits
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import CslibFrontier.Foundations.Combinatorics.AffineDisperser.AffineSubspace
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Shoup's deterministic irreducible polynomials and an unconditional `O(N^(4/5))` affine disperser

For every input length `N`, this module chooses an odd prime `q = primeDeg N ∈ (M, 2M]` with
`M = (max 2 (fifthRoot N)) ^ 3 ≈ N ^ (3 / 5)`, constructs an explicit irreducible polynomial
`shoupIrreducibleBits q : List Bool` of degree `q` over `𝔽₂` deterministically using Shoup's
algorithm [Shoup1990], and evaluates Ben-Sasson and Kopparty's `traceSym 1 r t` over the single
prime-degree field `𝔽_{2 ^ q}` (`r = ⌊N / q⌋`, `t = max 1 (fifthRoot N)`).

Because `𝔽_{2 ^ q}` (`q` prime) has only `𝔽₂` (`2 ^ 1` elements) as a proper subfield, applying
`Cslib.AffineDisperser.exists_traceSymBits_ne` yields an unconditional explicit affine disperser
`primeDisperser N : BitString N → Bool` for dimension `primeThreshold N + 1 = O(N ^ (4 / 5))`.

This implements Milestone 1 of Issue #4323 (replacing `O(N / log N)` with `O(N ^ (4 / 5))` in `P`
via Shoup's deterministic single-prime irreducible construction). Reducing the dimension threshold
further from `O(N ^ (4 / 5))` to `O(log N)` [Li2023] remains open.

## Main definitions

* `Cslib.AffineDisperser.Li.fifthRoot`, `primeThresholdBound`, `primeDeg`: single-prime parameter
  selection (`q ≈ N ^ (3 / 5)`).
* `Cslib.AffineDisperser.Li.ordTwoMod`, `qAdicValTwoPowSubOne`, `shoupCyclicFactor`,
  `shoupBeta`, `shoupPowers`, `shoupMinPolyMatrix`, `shoupIrreducibleBits`: Shoup's deterministic
  irreducible polynomial algorithm over `𝔽₂`.
* `Cslib.AffineDisperser.Li.primeDisperserBits`, `primeDisperser`,
  `primeThreshold`: the single-prime affine disperser and its dimension threshold.

## Main results

* `Cslib.AffineDisperser.Li.irreducible_polyOfBits_shoupIrreducibleBits` and
  `Cslib.AffineDisperser.Li.natDegree_polyOfBits_shoupIrreducibleBits`: correctness of Shoup's
  irreducible polynomial of degree `q` for every odd prime `q`.
* `Cslib.AffineDisperser.Li.isAffineDisperser_primeDisperser`: `primeDisperser N` is an affine
  disperser for dimension `primeThreshold N + 1`.
* `Cslib.AffineDisperser.Li.eventually_primeThreshold_le` and
  `Cslib.AffineDisperser.Li.isBigO_primeThreshold`: `primeThreshold N = O(N ^ (4 / 5))`.

## References

* [V. Shoup, *New algorithms for finding irreducible polynomials over finite fields*][Shoup1990]
* [E. Ben-Sasson, S. Kopparty, *Affine dispersers from subspace polynomials*][BenSassonKopparty2012]
* [X. Li, *Two source extractors for asymptotically optimal entropy, and (many) more*][Li2023]
-/

public section

open Cslib.BinaryField

namespace Cslib.AffineDisperser.Li

open Asymptotics BitString Filter Module Polynomial
open scoped Matrix

/-! ### Antitone counting helper and parameter selection -/

private theorem countP_range_antitone {P : ℕ → Bool}
    (hanti : ∀ {a b}, a ≤ b → P b = true → P a = true) (n : ℕ) :
    let k := (List.range n).countP P
    k ≤ n ∧ (∀ j < k, P j = true) ∧ (k < n → P k = false) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hle, hlt, hfalse⟩ := ih
    cases hPn : P n <;> simp only [List.range_succ, List.countP_append, List.countP_singleton,
      hPn, ↓reduceIte, Bool.false_eq_true, add_zero]
    · exact ⟨by omega, hlt,
        fun h => (Nat.lt_succ_iff.mp h).lt_or_eq.elim hfalse fun heq => heq.symm ▸ hPn⟩
    · have : (List.range n).countP P = n := by_contra fun hne =>
        Bool.false_ne_true ((hfalse (by omega)).symm.trans (hanti (by omega) hPn))
      exact ⟨by omega, fun j hj => hanti (by omega) hPn, by omega⟩

/-- Floor fifth root `⌊N ^ (1 / 5)⌋`. -/
@[expose] def fifthRoot (N : ℕ) : ℕ :=
  (List.range N).countP fun m => decide ((m + 1) ^ 5 ≤ N)

/-- `fifthRoot N ≤ N`. -/
theorem fifthRoot_le (N : ℕ) : fifthRoot N ≤ N := by
  simpa only [fifthRoot, List.length_range] using
    List.countP_le_length (p := fun m => decide ((m + 1) ^ 5 ≤ N)) (l := List.range N)

/-- `fifthRoot N` is the exact floor fifth root `⌊N ^ (1 / 5)⌋`. -/
theorem fifthRoot_spec (N : ℕ) :
    (fifthRoot N) ^ 5 ≤ N ∧ N < (fifthRoot N + 1) ^ 5 := by
  obtain ⟨hle, hlt, hfalse⟩ := countP_range_antitone (P := fun m => decide ((m + 1) ^ 5 ≤ N))
    (fun hab hb => decide_eq_true
      ((Nat.pow_le_pow_left (by omega) 5).trans (of_decide_eq_true hb))) N
  dsimp only [fifthRoot]
  refine ⟨?_, hle.lt_or_eq.elim
    (fun h => Nat.lt_of_not_ge (of_decide_eq_false (hfalse h))) fun h => by
      rw [h]
      exact (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) _)⟩
  cases hr : (List.range N).countP fun m => decide ((m + 1) ^ 5 ≤ N) with
  | zero => simp
  | succ k => exact of_decide_eq_true (hlt k (by omega))

/-- Lower bound `M = (max 2 ⌊N ^ (1 / 5)⌋) ^ 3` on the field prime degree. -/
@[expose] def primeThresholdBound (N : ℕ) : ℕ :=
  (max 2 (fifthRoot N)) ^ 3

/-- The least prime in `(M, 2M]` where `M = primeThresholdBound N`. -/
@[expose] def primeDeg (N : ℕ) : ℕ :=
  let M := primeThresholdBound N
  (((List.range M).map fun i => M + 1 + i).find? Nat.Prime).getD (2 * M)

/-- `primeDeg N` is a prime in `(primeThresholdBound N, 2 * primeThresholdBound N]`. -/
theorem primeDeg_spec (N : ℕ) :
    (primeDeg N).Prime ∧ primeThresholdBound N < primeDeg N ∧
      primeDeg N ≤ 2 * primeThresholdBound N := by
  obtain ⟨q, hqp, hMq, hq2M⟩ := Nat.exists_prime_lt_and_le_two_mul (primeThresholdBound N)
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 8) (Nat.pow_le_pow_left (le_max_left 2 _) 3)))
  dsimp only [primeDeg]
  cases hfind : ((List.range (primeThresholdBound N)).map fun i =>
      primeThresholdBound N + 1 + i).find? Nat.Prime with
  | none => exact absurd (List.find?_eq_none.mp hfind q (List.mem_map.mpr
      ⟨q - (primeThresholdBound N + 1), List.mem_range.mpr (by omega), by omega⟩)) (by simp [hqp])
  | some p =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
    have := List.mem_range.mp hi
    dsimp only [Option.getD]
    exact ⟨by simpa using List.find?_some hfind, by omega, by omega⟩

/-- `9 ≤ primeDeg N` for every `N`. -/
theorem nine_le_primeDeg (N : ℕ) : 9 ≤ primeDeg N :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (le_max_left 2 _) 3) (primeDeg_spec N).2.1

/-- `3 ≤ primeDeg N` for every `N`. -/
theorem three_le_primeDeg (N : ℕ) : 3 ≤ primeDeg N :=
  le_trans (by decide) (nine_le_primeDeg N)

/-! ### Multiplicative order and `q`-adic valuation of `2 ^ m - 1` -/

/-- Multiplicative order of `2` modulo `q` (returning `0` when `q ≤ 2` or `Even q`). -/
@[expose] def ordTwoMod (q : ℕ) : ℕ :=
  (((List.range (q - 1)).find? fun i => 2 ^ (i + 1) % q == 1).map (· + 1)).getD 0

/-- `q`-adic valuation of `2 ^ m - 1` capped at `q` (`max {j ≤ q | q ^ j ∣ 2 ^ m - 1}`). -/
@[expose] def qAdicValTwoPowSubOne (q m : ℕ) : ℕ :=
  (List.range q).countP fun j => decide (2 ^ m % q ^ (j + 1) == 1)

private theorem dvd_two_pow_sub_one_iff_modEq {m M : ℕ} (hM : 1 < M) :
    M ∣ 2 ^ m - 1 ↔ 2 ^ m % M = 1 := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, Nat.ModEq, Nat.mod_eq_of_lt hM, eq_comm]

private theorem not_two_dvd_prime_pow {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (t : ℕ) :
    ¬ 2 ∣ q ^ t := fun ht => by
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow ht)
  omega

private theorem zmod_unit_two_pow_eq_one_iff {M : ℕ} (hM : 1 < M)
    (hcop : Nat.Coprime 2 M) (j : ℕ) :
    (ZMod.unitOfCoprime 2 hcop) ^ j = 1 ↔ 2 ^ j % M = 1 := by
  have : NeZero M := ⟨by omega⟩
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
    ← Nat.cast_pow]
  conv_rhs => rw [← Nat.mod_eq_of_lt hM]
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

private theorem natDegree_eq_orderOf_of_dvd_cyclotomic_prime_pow {q t : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) {p : (ZMod 2)[X]}
    (hdvd : p ∣ cyclotomic (q ^ t) (ZMod 2)) (hirr : Irreducible p) :
    p.natDegree = orderOf (ZMod.unitOfCoprime 2
      (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_prime_pow hq hq3 t))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [pow_one] using Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
    (K := ZMod 2) (f := 1) ((ZMod.card 2).trans (pow_one 2).symm)
    (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_prime_pow hq hq3 t)) hdvd hirr

private theorem natDegree_dvd_of_dvd_cyclotomic_prime_pow {q t m : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (ht : 1 ≤ t) {p : (ZMod 2)[X]}
    (hdvd : p ∣ cyclotomic (q ^ t) (ZMod 2)) (hirr : Irreducible p)
    (hm : q ^ t ∣ 2 ^ m - 1) : p.natDegree ∣ m := by
  have hqt : 1 < q ^ t := Nat.one_lt_pow (by omega) (by omega)
  rw [natDegree_eq_orderOf_of_dvd_cyclotomic_prime_pow hq hq3 hdvd hirr,
    orderOf_dvd_iff_pow_eq_one, zmod_unit_two_pow_eq_one_iff hqt]
  exact (dvd_two_pow_sub_one_iff_modEq hqt).mp hm

/-- `ordTwoMod q` equals the multiplicative order of `2` modulo an odd prime `q`. -/
theorem ordTwoMod_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    let m := ordTwoMod q
    2 ≤ m ∧ m < q ∧ q ∣ 2 ^ m - 1 ∧ (∀ j, 0 < j → j < m → 2 ^ j % q ≠ 1) ∧
      m = orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
        omega)) := by
  have : NeZero q := ⟨by omega⟩
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [pow_one] using not_two_dvd_prime_pow hq hq3 1))
  set d := orderOf u
  have hu_pow (j : ℕ) : 2 ^ j % q = 1 ↔ u ^ j = 1 :=
    (zmod_unit_two_pow_eq_one_iff (by omega) _ j).symm
  have hd_pos : 0 < d := orderOf_pos u
  have hd_le : d ≤ q - 1 := Nat.le_of_dvd (by omega)
    (by simpa [ZMod.card_units_eq_totient, Nat.totient_prime hq] using orderOf_dvd_card (x := u))
  have hd_ge2 : 2 ≤ d := by_contra fun hlt => by
    simpa [Nat.mod_eq_of_lt (by omega : 2 < q)] using
      (hu_pow 1).mpr ((show d = 1 by omega) ▸ pow_orderOf_eq_one u)
  have hnot_lt (j : ℕ) (hj0 : 0 < j) (hjl : j < d) (hm : 2 ^ j % q = 1) : False :=
    (Nat.le_of_dvd hj0 (orderOf_dvd_iff_pow_eq_one.mpr ((hu_pow j).mp hm))).not_gt hjl
  have hfind : ((List.range (q - 1)).find? fun i => 2 ^ (i + 1) % q == 1) = some (d - 1) :=
    List.find?_eq_some_iff_getElem.mpr
      ⟨by simp [d, Nat.sub_add_cancel hd_pos, hu_pow, pow_orderOf_eq_one],
       d - 1, (List.length_range (n := q - 1)).symm ▸ by omega, by simp,
       fun j hj => by simpa using hnot_lt (j + 1) (by omega) (by omega)⟩
  rw [show ordTwoMod q = d by simpa [ordTwoMod, hfind] using Nat.sub_add_cancel hd_pos]
  exact ⟨hd_ge2, by omega,
    (dvd_two_pow_sub_one_iff_modEq (by omega)).mpr ((hu_pow d).mpr (pow_orderOf_eq_one u)),
    hnot_lt, rfl⟩

/-- `qAdicValTwoPowSubOne q m` gives the exact `q`-adic valuation `k ≥ 1` dividing `2 ^ m - 1`. -/
theorem qAdicValTwoPowSubOne_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    let m := ordTwoMod q
    let k := qAdicValTwoPowSubOne q m
    1 ≤ k ∧ k < q ∧ q ^ k ∣ 2 ^ m - 1 ∧ ¬ q ^ (k + 1) ∣ 2 ^ m - 1 := by
  dsimp only [qAdicValTwoPowSubOne]
  obtain ⟨hm2, hmq, hq_dvd, -, -⟩ := ordTwoMod_spec hq hq3
  set P : ℕ → Bool := fun j => decide (2 ^ ordTwoMod q % q ^ (j + 1) == 1)
  have hP_iff (j : ℕ) : P j = true ↔ q ^ (j + 1) ∣ 2 ^ ordTwoMod q - 1 := by
    simpa [P] using (dvd_two_pow_sub_one_iff_modEq (Nat.one_lt_pow (by omega) (by omega))).symm
  obtain ⟨hk_le, hlt, hfalse⟩ := countP_range_antitone (P := P)
    (fun hab hb => (hP_iff _).mpr ((Nat.pow_dvd_pow q (by omega)).trans ((hP_iff _).mp hb))) q
  have hk_lt : (List.range q).countP P < q := by_contra fun hge =>
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : ordTwoMod q ≠ 0) one_lt_two))
      (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q), hP_iff] using
        hlt (q - 1) (by omega))).not_gt <|
      (Nat.sub_lt Nat.one_le_two_pow one_pos).trans
        ((Nat.pow_le_pow_right two_pos hmq.le).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega)))
  have hk_ge1 : 1 ≤ (List.range q).countP P := Nat.pos_of_ne_zero fun h0 =>
    Bool.false_ne_true ((hfalse hk_lt).symm.trans (by simpa [h0, hP_iff] using hq_dvd))
  exact ⟨hk_ge1, hk_lt,
    by simpa only [Nat.sub_add_cancel hk_ge1, hP_iff] using
      hlt ((List.range q).countP P - 1) (by omega),
    fun h => Bool.false_ne_true ((hfalse hk_lt).symm.trans ((hP_iff _).mpr h))⟩

/-! ### Cyclotomic factor chain -/

/-- Step `k - 1` times from an irreducible factor of `Φ_q` to an irreducible factor of
`Φ_{q ^ max 1 k}` over `𝔽₂`. -/
@[expose] def shoupCyclicFactor (q k : ℕ) : List Bool :=
  (fun f => berlekampIrreducibleFactor (polyComposePow q f))^[k - 1]
    (berlekampIrreducibleFactor (List.replicate q true))

private theorem polyOfBits_replicate_true_eq_cyclotomic {q : ℕ} (hq : q.Prime) :
    polyOfBits (List.replicate q true) = cyclotomic q (ZMod 2) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [cyclotomic_prime, polyOfBits_eq_ofCoeffList, ofCoeffList_eq_sum]
  refine Finset.sum_congr (by simp) fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [bitEquiv_symm_true]

private theorem cyclotomic_prime_pow_comp_X_pow {q j : ℕ} (hq : q.Prime) :
    (cyclotomic (q ^ (j + 1)) (ZMod 2)).comp (X ^ q) = cyclotomic (q ^ (j + 2)) (ZMod 2) := by
  rw [cyclotomic_prime_pow_eq_geom_sum hq, cyclotomic_prime_pow_eq_geom_sum hq, sum_comp]
  exact Finset.sum_congr rfl fun i _ => by simp [← pow_mul, pow_succ', mul_assoc]

/-- Invariant for iterating Berlekamp factoring under `polyComposePow q` in Shoup's step. -/
theorem shoupCyclicFactor_iterate_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (s : ℕ) :
    let f := (fun g => berlekampIrreducibleFactor (polyComposePow q g))^[s]
      (berlekampIrreducibleFactor (List.replicate q true))
    polyTrim f = f ∧ polyOfBits f ∣ cyclotomic (q ^ (s + 1)) (ZMod 2) ∧
      Irreducible (polyOfBits f) ∧ 0 < (polyOfBits f).natDegree := by
  have hne2 (t : ℕ) : NeZero ((q ^ t : ℕ) : ZMod 2) :=
    ⟨fun h => not_two_dvd_prime_pow hq hq3 t ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp h)⟩
  induction s with
  | zero =>
    have hrep := polyOfBits_replicate_true_eq_cyclotomic hq
    have : NeZero (q : ZMod 2) := by simpa only [pow_one] using hne2 1
    obtain ⟨hdvd, hirr, hdeg'⟩ :=
      polyOfBits_berlekampIrreducibleFactor_dvd (hrep ▸ squarefree_cyclotomic q (ZMod 2))
        (by simpa [hrep, natDegree_cyclotomic, Nat.totient_prime hq] using
          Nat.sub_pos_of_lt hq.one_lt)
    exact ⟨polyTrim_berlekampIrreducibleFactor _, by simpa [hrep] using hdvd, hirr, hdeg'⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨_, ⟨r, hr⟩, _, hdeg⟩ := ih
    set g := (fun g => berlekampIrreducibleFactor (polyComposePow q g))^[s]
      (berlekampIrreducibleFactor (List.replicate q true))
    have hdvd_c : polyOfBits (polyComposePow q g) ∣ cyclotomic (q ^ (s + 2)) (ZMod 2) :=
      ⟨r.comp (X ^ q), by
        rw [polyOfBits_polyComposePow (by omega), ← mul_comp, ← hr,
          cyclotomic_prime_pow_comp_X_pow hq]⟩
    have := hne2 (s + 2)
    obtain ⟨hdvd', hirr', hdeg'⟩ := polyOfBits_berlekampIrreducibleFactor_dvd
      (Squarefree.squarefree_of_dvd hdvd_c (squarefree_cyclotomic (q ^ (s + 2)) (ZMod 2)))
      (by
        rw [polyOfBits_polyComposePow (by omega), natDegree_comp, natDegree_X_pow]
        exact Nat.mul_pos hdeg (by omega))
    exact ⟨polyTrim_berlekampIrreducibleFactor _, hdvd'.trans hdvd_c, hirr', hdeg'⟩

/-- `shoupCyclicFactor q k` produces an irreducible factor of degree `m = ordTwoMod q` dividing
`cyclotomic (q ^ k) (ZMod 2)`, so its root generates `𝔽_{2 ^ m}` and has multiplicative order
`q ^ k`. -/
theorem shoupCyclicFactor_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    let m := ordTwoMod q
    let k := qAdicValTwoPowSubOne q m
    let f := shoupCyclicFactor q k
    polyTrim f = f ∧ polyOfBits f ∣ cyclotomic (q ^ k) (ZMod 2) ∧
      Irreducible (polyOfBits f) ∧ (polyOfBits f).natDegree = m ∧ f.length = m + 1 := by
  dsimp only [shoupCyclicFactor]
  let m := ordTwoMod q
  let k := qAdicValTwoPowSubOne q m
  let f := (fun g => berlekampIrreducibleFactor (polyComposePow q g))^[k - 1]
    (berlekampIrreducibleFactor (List.replicate q true))
  obtain ⟨_, _, _, -, hm_ord⟩ := ordTwoMod_spec hq hq3
  obtain ⟨hk1, -, hk_dvd, -⟩ := qAdicValTwoPowSubOne_spec hq hq3
  obtain ⟨ht, hdvd, hirr, hdeg⟩ := shoupCyclicFactor_iterate_spec hq hq3 (k - 1)
  rw [Nat.sub_add_cancel hk1] at hdvd
  have hdeg_m : (polyOfBits f).natDegree = m := by
    refine Nat.dvd_antisymm
      (natDegree_dvd_of_dvd_cyclotomic_prime_pow hq hq3 hk1 hdvd hirr hk_dvd) ?_
    rw [show m = _ from hm_ord, natDegree_eq_orderOf_of_dvd_cyclotomic_prime_pow hq hq3 hdvd hirr]
    convert orderOf_map_dvd
      (Units.map (ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt hk1)) (ZMod q)).toMonoidHom)
      (ZMod.unitOfCoprime 2
        (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_prime_pow hq hq3 k)))
    ext
    simp [-ZMod.castHom_apply, map_ofNat]
  have hne : f ≠ [] := fun h => by simp [f, h] at hdeg
  exact ⟨ht, hdvd, hirr, hdeg_m, by
    have := natDegree_polyOfBits_of_polyTrim ht hne
    have := List.length_pos_of_ne_nil hne
    dsimp only [m, k, f] at *
    omega⟩

/-- Length bound along iterations of `shoupCyclicFactor`. -/
theorem length_shoupCyclicFactor_iterate_le {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) {s : ℕ}
    (hs : s ≤ qAdicValTwoPowSubOne q (ordTwoMod q) - 1) :
    ((fun g => berlekampIrreducibleFactor (polyComposePow q g))^[s]
      (berlekampIrreducibleFactor (List.replicate q true))).length ≤ q := by
  obtain ⟨hm2, hmq, -, -, -⟩ := ordTwoMod_spec hq hq3
  obtain ⟨_, -, hk_dvd, -⟩ := qAdicValTwoPowSubOne_spec hq hq3
  obtain ⟨ht, hdvd, hirr, hdeg_pos⟩ := shoupCyclicFactor_iterate_spec hq hq3 s
  have := Nat.le_of_dvd (by omega)
    (natDegree_dvd_of_dvd_cyclotomic_prime_pow hq hq3 (Nat.succ_pos s) hdvd hirr
      ((Nat.pow_dvd_pow q (by omega)).trans hk_dvd))
  have := natDegree_polyOfBits_of_polyTrim ht fun h => by simp [h] at hdeg_pos
  omega

/-! ### Irreducibility of `Y ^ q - ζ` over `K = 𝔽₂[Z] / (f)` -/

private theorem irreducible_X_pow_sub_C_of_orderOf {q k m : ℕ} {f : (ZMod 2)[X]}
    [Fact (Irreducible f)] [Finite (AdjoinRoot f)] (hq : q.Prime) (hq3 : 3 ≤ q) (hk1 : 1 ≤ k)
    (hcardK : Nat.card (AdjoinRoot f) = 2 ^ m)
    (hdvd : f ∣ cyclotomic (q ^ k) (ZMod 2))
    (hk1_ndvd : ¬ q ^ (k + 1) ∣ 2 ^ m - 1) :
    Irreducible (X ^ q - C (AdjoinRoot.root f)) := by
  let K := AdjoinRoot f
  set ζ : K := AdjoinRoot.root f
  have : NeZero ((q ^ k : ℕ) : K) := ⟨fun h => not_two_dvd_prime_pow hq hq3 k
    ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp
      ((algebraMap (ZMod 2) K).injective (by rwa [map_natCast, map_zero])))⟩
  have hζ_prim : IsPrimitiveRoot ζ (q ^ k) := Polynomial.isRoot_cyclotomic_iff.mp <| by
    simpa [Polynomial.map_cyclotomic] using
      (AdjoinRoot.isRoot_root f).dvd (map_dvd (algebraMap (ZMod 2) K) hdvd)
  have hζ_ne : ζ ≠ 0 := hζ_prim.ne_zero (pow_ne_zero k hq.ne_zero)
  refine irreducible_X_pow_sub_C_of_prime hq fun η hη => ?_
  have hη_ne : η ≠ 0 := fun h0 => hζ_ne (by simpa [h0, hq.ne_zero] using hη.symm)
  let ηu := Units.mk0 η hη_ne
  have hdiv : orderOf ηu / (orderOf ηu).gcd q = q ^ k := by
    rw [← orderOf_pow, show ηu ^ q = Units.mk0 ζ hζ_ne from Units.ext (by simp [ηu, hη]),
      ← orderOf_units, Units.val_mk0, hζ_prim.eq_orderOf]
  have hdvd_q : q ∣ orderOf ηu :=
    (dvd_pow_self q (by omega)).trans (hdiv ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hord : orderOf ηu = q ^ (k + 1) := by
    rw [Nat.gcd_eq_right hdvd_q] at hdiv
    rw [← Nat.mul_div_cancel' hdvd_q, hdiv, pow_succ']
  exact hk1_ndvd <| by simpa only [hord, Nat.card_units, hcardK] using orderOf_dvd_natCard ηu

/-! ### Explicit arithmetic in `L = K[Y] / (Y ^ q - Z)` and Shoup's irreducible polynomial -/

/-- Addition in `L = K[Y] / (Y ^ q - Z)`. -/
@[expose] def shoupLAdd (q : ℕ) (a b : List (List Bool)) : List (List Bool) :=
  (List.range q).map fun i => polyAdd (a.getD i []) (b.getD i [])

/-- Multiplication in `L = K[Y] / (Y ^ q - Z)` with modulus `f` for `K = 𝔽₂[Z] / (f)`. -/
@[expose] def shoupLMul (q : ℕ) (f : List Bool) (a b : List (List Bool)) : List (List Bool) :=
  (List.range q).map fun k =>
    let low := (List.range (k + 1)).foldl
      (fun acc i => polyAdd acc (polyMul (a.getD i []) (b.getD (k - i) []))) []
    let high := (List.range (q - 1 - k)).foldl
      (fun acc t =>
        let i := k + 1 + t
        polyAdd acc (polyMul (a.getD i []) (b.getD (q + k - i) []))) []
    polyMod (polyAdd low (false :: high)) f

/-- Frobenius power `a ^ (2 ^ q)` in `L = K[Y] / (Y ^ q - Z)`. -/
@[expose] def shoupLFrobQ (q : ℕ) (f : List Bool) (a : List (List Bool)) :
    List (List Bool) :=
  (fun x => shoupLMul q f x x)^[q] a

/-- Element `β = ∑_{s=0}^{m-1} Y ^ (2 ^ (s * q))` in `L`. -/
@[expose] def shoupBeta (q : ℕ) (f : List Bool) : List (List Bool) :=
  let m := f.length - 1
  let y := (List.range q).map fun i => if i == 1 then [true] else []
  ((List.range m).foldl
    (fun st _ => (shoupLAdd q st.1 st.2, shoupLFrobQ q f st.2))
    (List.replicate q [], y)).1

/-- Powers `[1, β, …, β ^ q]` in `L`. -/
@[expose] def shoupPowers (q : ℕ) (f : List Bool) (β : List (List Bool)) :
    List (List (List Bool)) :=
  let one := (List.range q).map fun i => if i == 0 then [true] else []
  ((List.range (q + 1)).foldl
    (fun st _ => (st.1 ++ [st.2], shoupLMul q f st.2 β)) ([], one)).1

/-- `(q * m) × (q + 1)` Boolean matrix whose columns are `[1, β, …, β ^ q]` in basis `{Z^j Y^i}`. -/
@[expose] def shoupMinPolyMatrix (q m : ℕ) (pows : List (List (List Bool))) :
    List (List Bool) :=
  (List.range (q * m)).map fun idx =>
    let i := idx / m
    let j := idx % m
    pows.map fun v => (v.getD i []).getD j false

/-- Deterministic Shoup algorithm returning an irreducible binary polynomial of degree `q`
over `𝔽₂` (for every odd prime `q`). -/
@[expose] def shoupIrreducibleBits (q : ℕ) : List Bool :=
  if q.Prime ∧ 3 ≤ q then
    let m := ordTwoMod q
    let k := qAdicValTwoPowSubOne q m
    let f := shoupCyclicFactor q k
    let β := shoupBeta q f
    let pows := shoupPowers q f β
    kernelVecBits (q + 1) (shoupMinPolyMatrix q m pows)
  else []

section FieldInterpretation

private noncomputable def evalL {K L : Type*} [CommRing K] [CommRing L]
    [Algebra (ZMod 2) K] [Algebra K L] (ζ : K) (y : L) (q : ℕ)
    (v : List (List Bool)) : L :=
  ∑ i : Fin q, algebraMap K L ((polyOfBits (v.getD i.val [])).aeval ζ) * y ^ i.val

private theorem evalL_shoupLMul {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] {ζ : K} {y : L} {q : ℕ} (hq0 : 0 < q)
    {f : List Bool} (hf_ne : polyOfBits f ≠ 0)
    (hζ : (polyOfBits f).aeval ζ = 0) (hy : y ^ q = algebraMap K L ζ)
    (a b : List (List Bool)) :
    evalL ζ y q (shoupLMul q f a b) = evalL ζ y q a * evalL ζ y q b := by
  have : NeZero q := ⟨hq0.ne'⟩
  have hmod (p : List Bool) : (polyOfBits (polyMod p f)).aeval ζ = (polyOfBits p).aeval ζ := by
    simpa [hζ] using congrArg (aeval ζ) (polyOfBits_polyDivMod_spec (a := p) hf_ne).1
  have hfold (n : ℕ) (g : ℕ → List Bool) :
      (polyOfBits ((List.range n).foldl (fun acc x => polyAdd acc (g x)) [])).aeval ζ =
        ∑ x ∈ Finset.range n, (polyOfBits (g x)).aeval ζ := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  let T (i j : ℕ) : L :=
    algebraMap K L ((polyOfBits (polyMul (a.getD i []) (b.getD j []))).aeval ζ) * y ^ (i + j)
  have hprod : evalL ζ y q a * evalL ζ y q b = ∑ p : Fin q × Fin q, T p.1.val p.2.val := by
    sum_ring [evalL, Fintype.sum_prod_type, T, polyOfBits_polyMul, map_mul, pow_add]
  let e : Fin q × Fin q ≃ Fin q × Fin q :=
    ⟨fun p => (p.1, p.2 - p.1), fun p => (p.1, p.1 + p.2),
      fun p => by ext <;> simp, fun p => by ext <;> simp⟩
  rw [hprod, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, evalL]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [shoupLMul, List.getD_map_range _ _ k.isLt, hmod, polyOfBits_polyAdd, map_add,
    polyOfBits_cons, bitEquiv_symm_false, map_zero, zero_add, map_mul, aeval_X, hfold, e,
    Equiv.coe_fn_mk, map_sum, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_fin_eq_sum_range]
  conv_rhs =>
    rw [congrArg Finset.range (show q = k.val + 1 + (q - 1 - k.val) by omega),
      Finset.sum_range_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi
      rw [dite_eq_left (by omega : i < q), Fin.sub_val_of_le (by omega : i ≤ k.val)]
      simp only [T, Nat.add_sub_cancel' (by omega : i ≤ k.val)])
    (Finset.sum_congr rfl fun t ht => by
      have := Finset.mem_range.mp ht
      rw [dite_eq_left (by omega : k.val + 1 + t < q),
        show (k - ⟨k.val + 1 + t, by omega⟩).val = q + k.val - (k.val + 1 + t) by
          simp [Fin.val_sub, Nat.mod_eq_of_lt (by omega : q - (k.val + 1 + t) + k.val < q),
            Nat.sub_add_comm (by omega : k.val + 1 + t ≤ q)]]
      dsimp only [T]
      rw [show k.val + 1 + t + (q + k.val - (k.val + 1 + t)) = q + k.val by omega, pow_add, hy]
      ring)

private theorem evalL_single {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] (ζ : K) (y : L) {q idx : ℕ} (hidx : idx < q) :
    evalL ζ y q ((List.range q).map fun i => if i == idx then [true] else []) = y ^ idx := by
  rw [evalL, Finset.sum_eq_single ⟨idx, hidx⟩]
  · rw [List.getD_map_range _ _ hidx]
    simp [bitEquiv_symm_true]
  · intro i _ hi
    rw [List.getD_map_range _ _ i.isLt, beq_false_of_ne (mt Fin.ext hi)]
    simp
  · exact fun hm => absurd (Finset.mem_univ _) hm

private theorem evalL_shoupBeta {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] {ζ : K} {y : L} {q : ℕ} (hq : 2 ≤ q)
    {f : List Bool} (hf_ne : polyOfBits f ≠ 0)
    (hζ : (polyOfBits f).aeval ζ = 0) (hy : y ^ q = algebraMap K L ζ) :
    evalL ζ y q (shoupBeta q f) = ∑ s ∈ Finset.range (f.length - 1), y ^ (2 ^ (s * q)) := by
  have hfrob (a : List (List Bool)) :
      evalL ζ y q (shoupLFrobQ q f a) = (evalL ζ y q a) ^ (2 ^ q) := by
    suffices ∀ s,
        evalL ζ y q ((fun x => shoupLMul q f x x)^[s] a) = (evalL ζ y q a) ^ (2 ^ s) from this q
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', evalL_shoupLMul (by omega) hf_ne hζ hy, ih, ← sq, ← pow_mul,
        ← pow_succ]
  suffices ∀ k,
      let st := (List.range k).foldl (fun st _ => (shoupLAdd q st.1 st.2, shoupLFrobQ q f st.2))
        (List.replicate q [], (List.range q).map fun i => if i == 1 then [true] else [])
      evalL ζ y q st.1 = (∑ s ∈ Finset.range k, y ^ (2 ^ (s * q))) ∧
        evalL ζ y q st.2 = y ^ (2 ^ (k * q)) from (this (f.length - 1)).1
  intro k
  induction k with
  | zero => exact ⟨by simp [evalL], by simpa using evalL_single ζ y (by omega : 1 < q)⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, by rw [hfrob, ih.2, ← pow_mul, ← pow_add, Nat.succ_mul]⟩
    rw [Finset.sum_range_succ, ← ih.1, ← ih.2]
    sum_ring [evalL, shoupLAdd, List.getD_map_range _ _ (Fin.isLt _), polyOfBits_polyAdd,
      map_add, add_mul]

private theorem shoupPowers_spec {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] {ζ : K} {y : L} {q m : ℕ} (hq : 0 < q) (hm1 : 1 ≤ m)
    {f : List Bool} (hf_trim : polyTrim f = f) (hf_len : f.length = m + 1)
    (hf_ne : polyOfBits f ≠ 0) (hζ : (polyOfBits f).aeval ζ = 0) (hy : y ^ q = algebraMap K L ζ)
    (β : List (List Bool)) :
    (shoupPowers q f β).length = q + 1 ∧
      (∀ c < q + 1, evalL ζ y q ((shoupPowers q f β).getD c []) = (evalL ζ y q β) ^ c) ∧
      (∀ c < q + 1, ∀ i < q, (((shoupPowers q f β).getD c []).getD i []).length ≤ m) := by
  let init := (List.range q).map fun i => if i == 0 then [true] else []
  have hpows : shoupPowers q f β =
      (List.range (q + 1)).map fun c => (fun x => shoupLMul q f x β)^[c] init := by
    suffices ∀ n,
        (List.range n).foldl (fun st _ => (st.1 ++ [st.2], shoupLMul q f st.2 β)) ([], init) =
        ((List.range n).map fun c => (fun x => shoupLMul q f x β)^[c] init,
         (fun x => shoupLMul q f x β)^[n] init) from congrArg Prod.fst (this (q + 1))
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih, Function.iterate_succ_apply']
  refine ⟨by simp [hpows], fun c hc => ?_, fun c hc i hi => ?_⟩
  · rw [hpows, List.getD_map_range _ _ hc]
    clear hc
    induction c with
    | zero => simpa [init] using evalL_single ζ y hq
    | succ c ih => rw [Function.iterate_succ_apply', evalL_shoupLMul hq hf_ne hζ hy, ih, pow_succ]
  · rw [hpows, List.getD_map_range _ _ hc]
    cases c with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init, List.getD_map_range _ _ hi]
      split_ifs <;> simp [hm1]
    | succ c =>
      rw [Function.iterate_succ_apply', shoupLMul, List.getD_map_range _ _ hi]
      exact Nat.lt_add_one_iff.mp
        (lt_of_lt_of_eq (polyOfBits_polyDivMod_spec hf_ne).2.1 (by rw [hf_trim, hf_len]))

private theorem shoupMinPolyMatrix_mulVec_zero_iff {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] [Algebra (ZMod 2) L] [IsScalarTower (ZMod 2) K L]
    {q m : ℕ} (hm0 : 0 < m) (pbK : PowerBasis (ZMod 2) K) (pbL : PowerBasis K L)
    (hdimK : pbK.dim = m) (hdimL : pbL.dim = q) (βL : L)
    (pows : List (List (List Bool))) (hpows_len : pows.length = q + 1)
    (hpows_eval : ∀ c < q + 1, evalL pbK.gen pbL.gen q (pows.getD c []) = βL ^ c)
    (hpows_entry_len : ∀ c < q + 1, ∀ i < q, ((pows.getD c []).getD i []).length ≤ m)
    (v : Fin (q + 1) → ZMod 2) :
    rowsToZModMatrix (q * m) (q + 1) (shoupMinPolyMatrix q m pows) *ᵥ v = 0 ↔
      ∑ c : Fin (q + 1), v c • βL ^ c.val = 0 := by
  subst hdimK hdimL
  let d (i : Fin pbL.dim) (j : Fin pbK.dim) : ZMod 2 :=
    ∑ c : Fin (pbL.dim + 1),
      v c * bitEquiv.symm (((pows.getD c.val []).getD i.val []).getD j.val false)
  have hterm (c : Fin (pbL.dim + 1)) : βL ^ c.val = ∑ i : Fin pbL.dim, (∑ j : Fin pbK.dim,
      bitEquiv.symm (((pows.getD c.val []).getD i.val []).getD j.val false) • pbK.basis j) •
        pbL.basis i := by
    rw [← hpows_eval c.val c.isLt, evalL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_polyOfBits, pbL.basis_eq_pow, Algebra.smul_def]
    congr 2
    simp_rw [pbK.basis_eq_pow, Fin.sum_univ_eq_sum_range (fun j =>
      bitEquiv.symm (((pows.getD c.val []).getD i.val []).getD j false) • pbK.gen ^ j) pbK.dim]
    exact Finset.sum_subset (Finset.range_mono (hpows_entry_len c.val c.isLt i.val i.isLt))
      fun j _ hj => by
        rw [List.getD_eq_default _ _ (by simpa using hj), bitEquiv_symm_false, zero_smul]
  have hmul (p : Fin pbL.dim × Fin pbK.dim) :
      (rowsToZModMatrix (pbL.dim * pbK.dim) (pbL.dim + 1)
        (shoupMinPolyMatrix pbL.dim pbK.dim pows) *ᵥ v) (finProdFinEquiv p) = d p.1 p.2 := by
    simp only [Matrix.mulVec, dotProduct, d]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rowsToZModMatrix, BitString.bitsToZMod, shoupMinPolyMatrix,
      List.getD_map_range _ _ (finProdFinEquiv p).isLt,
      List.getD_eq_getElem _ _ (by simp [lt_of_lt_of_eq c.isLt hpows_len.symm]),
      List.getElem_map, ← List.getD_eq_getElem pows [] (lt_of_lt_of_eq c.isLt hpows_len.symm),
      mul_comm, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Nat.add_mul_div_left _ _ hm0,
      Nat.div_eq_of_lt p.2.isLt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  rw [show (∑ c : Fin (pbL.dim + 1), v c • βL ^ c.val) =
      ∑ i : Fin pbL.dim, (∑ j : Fin pbK.dim, d i j • pbK.basis j) • pbL.basis i by
    sum_ring [hterm, d, Algebra.smul_def, IsScalarTower.algebraMap_apply (ZMod 2) K L,
      map_sum, map_mul],
    funext_iff, ← finProdFinEquiv.forall_congr_right]
  simp only [Pi.zero_apply, hmul, Prod.forall]
  exact ⟨fun h0 => by simp [h0], fun h0 i j =>
    Fintype.linearIndependent_iff.mp pbK.basis.linearIndependent _
      (Fintype.linearIndependent_iff.mp pbL.basis.linearIndependent _ h0 i) j⟩

private theorem shoupBeta_minpoly_natDegree {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra K L] [Algebra (ZMod 2) L] [IsScalarTower (ZMod 2) K L]
    [Module.Finite (ZMod 2) L] [CharP L 2]
    {q m : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hm2 : 2 ≤ m)
    (hm_min : ∀ j, 0 < j → j < m → 2 ^ j % q ≠ 1)
    (ζ : K) (pbL : PowerBasis K L) (hdimL : pbL.dim = q)
    (hy_pow : pbL.gen ^ q = algebraMap K L ζ)
    (hy_card : pbL.gen ^ (2 ^ (m * q)) = pbL.gen) :
    (minpoly (ZMod 2) (∑ s ∈ Finset.range m, pbL.gen ^ (2 ^ (s * q)))).natDegree = q := by
  subst hdimL
  let βL : L := ∑ s ∈ Finset.range m, pbL.gen ^ (2 ^ (s * pbL.dim))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hβ_frob : βL ^ (2 ^ pbL.dim) = βL := by
    dsimp only [βL]
    rw [sum_pow_char_pow, ← Nat.sub_add_cancel (by omega : 1 ≤ m), Finset.sum_range_succ,
      Finset.sum_range_succ']
    simp only [zero_mul, pow_zero, pow_one, ← pow_mul, ← pow_add, ← Nat.succ_mul,
      Nat.succ_eq_add_one]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hy_card, add_comm]
  refine (hq.eq_one_or_self_of_dvd _ <| (Cslib.pow_card_pow_eq_self_iff
    (minpoly.irreducible (IsIntegral.of_finite (ZMod 2) βL)) (minpoly.aeval (ZMod 2) βL)).mp
      (by rwa [ZMod.card])).resolve_left fun h1 => ?_
  obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp h1
  have : Fact pbL.dim.Prime := ⟨hq⟩
  have hmod (s : ℕ) : 2 ^ (s * pbL.dim) % pbL.dim = 2 ^ s % pbL.dim :=
    (ZMod.natCast_eq_natCast_iff' ..).mp (by simp [mul_comm s pbL.dim, pow_mul, ZMod.pow_card])
  have hrepr := congrArg (fun x => pbL.basis.repr x ⟨1, by omega⟩) ha.symm
  rw [map_sum, sum_apply, Finset.sum_eq_single 0] at hrepr
  · rw [zero_mul, pow_zero, pow_one, ← pow_one pbL.gen, ← pbL.basis_eq_pow ⟨1, by omega⟩,
      IsScalarTower.algebraMap_apply (ZMod 2) K L, Algebra.algebraMap_eq_smul_one,
      ← pow_zero pbL.gen, ← pbL.basis_eq_pow ⟨0, by omega⟩,
      map_smul, smul_apply, Basis.repr_self, Basis.repr_self] at hrepr
    simp at hrepr
  · intro s hs hs0
    nth_rw 1 [← Nat.div_add_mod (2 ^ (s * pbL.dim)) pbL.dim]
    rw [pow_add, pow_mul, hy_pow, ← map_pow, ← Algebra.smul_def,
      ← pbL.basis_eq_pow ⟨2 ^ (s * pbL.dim) % pbL.dim, Nat.mod_lt _ (by omega)⟩,
      map_smul, smul_apply, Basis.repr_self, Finsupp.single_apply,
      ite_eq_right fun hfin => hm_min s (Nat.pos_of_ne_zero hs0) (Finset.mem_range.mp hs)
        (hmod s ▸ congrArg Fin.val hfin.symm), smul_zero]
  · exact fun hm0 => absurd (Finset.mem_range.mpr (by omega : 0 < m)) hm0

private theorem kernelVecBits_eq_minpoly {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {q r : ℕ} {βL : L} (hβ_int : IsIntegral (ZMod 2) βL)
    (hmin_deg : (minpoly (ZMod 2) βL).natDegree = q)
    {M : List (List Bool)} (hM_len : M.length = r) (hM_mem : ∀ row ∈ M, row.length = q + 1)
    (hmul_iff : ∀ v : Fin (q + 1) → ZMod 2,
      rowsToZModMatrix r (q + 1) M *ᵥ v = 0 ↔ ∑ c : Fin (q + 1), v c • βL ^ c.val = 0) :
    let kv := kernelVecBits (q + 1) M
    Irreducible (polyOfBits kv) ∧ (polyOfBits kv).natDegree = q ∧
      polyTrim kv = kv ∧ kv.length = q + 1 := by
  set P := minpoly (ZMod 2) βL
  set kv := kernelVecBits (q + 1) M
  obtain ⟨_, hb, hb'⟩ := List.any_eq_true.mp (kernelVecBits_any_of_exists M hM_len hM_mem
    ⟨fun c => P.coeff c.val,
      fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0)
        (((minpoly.monic hβ_int).coeff_natDegree.symm.trans (congrArg P.coeff hmin_deg)).trans
          (congrFun h0 ⟨q, Nat.lt_succ_self q⟩)),
      (hmul_iff _).mpr <| by
        have hev : P.aeval βL = 0 := minpoly.aeval (ZMod 2) βL
        rw [aeval_def, eval₂_eq_sum_range, hmin_deg, ← Fin.sum_univ_eq_sum_range] at hev
        simpa only [Algebra.smul_def] using hev⟩)
  have hkv_len : kv.length = q + 1 := length_kernelVecBits (q + 1) M
  have hkv_ne0 : polyOfBits kv ≠ 0 := polyOfBits_ne_zero_of_mem (by simpa using hb' ▸ hb)
  have hpoly_eq : polyOfBits kv = P :=
    (eq_of_monic_of_associated (minpoly.monic hβ_int) (Cslib.monic_of_ne_zero hkv_ne0)
      (associated_of_dvd_of_natDegree_le (minpoly.dvd (ZMod 2) βL (by
          rw [aeval_polyOfBits, hkv_len, ← Fin.sum_univ_eq_sum_range]
          exact (hmul_iff _).mp (mulVec_kernelVecBits M hM_len hM_mem))) hkv_ne0
        ((natDegree_ofCoeffList_le _).trans_eq
          (by rw [List.length_map, hkv_len, Nat.add_sub_cancel, ← hmin_deg])))).symm
  have hlast : kv.getLast (List.ne_nil_of_length_pos (by omega)) = true :=
    bitEquiv.symm.injective <| by
      rw [List.getLast_eq_getElem, ← List.getD_eq_getElem kv false (by omega), hkv_len,
        Nat.add_sub_cancel, ← coeff_polyOfBits, hpoly_eq, ← hmin_deg,
        (minpoly.monic hβ_int).coeff_natDegree, bitEquiv_symm_true]
  exact ⟨hpoly_eq ▸ minpoly.irreducible hβ_int, hpoly_eq ▸ hmin_deg,
    by rw [← List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega : 0 < kv.length)),
      hlast, polyTrim_append_true], hkv_len⟩

/-- Correctness of Shoup's deterministic algorithm: `shoupIrreducibleBits q` is trimmed and
represents an irreducible binary polynomial of degree `q`. -/
theorem shoupIrreducibleBits_spec {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Irreducible (polyOfBits (shoupIrreducibleBits q)) ∧
      (polyOfBits (shoupIrreducibleBits q)).natDegree = q ∧
      polyTrim (shoupIrreducibleBits q) = shoupIrreducibleBits q ∧
      (shoupIrreducibleBits q).length = q + 1 := by
  set m := ordTwoMod q
  set k := qAdicValTwoPowSubOne q m
  set f := shoupCyclicFactor q k
  obtain ⟨hm2, _, -, hm_min, -⟩ := ordTwoMod_spec hq hq3
  obtain ⟨hk1, -, _, hk1_ndvd⟩ := qAdicValTwoPowSubOne_spec hq hq3
  obtain ⟨hf_trim, hf_cyc, hf_irr, hf_deg, hf_len⟩ := shoupCyclicFactor_spec hq hq3
  have : Fact (Irreducible (polyOfBits f)) := ⟨hf_irr⟩
  let K := AdjoinRoot (polyOfBits f)
  let pbK := AdjoinRoot.powerBasis hf_irr.ne_zero
  have hdimK : pbK.dim = m := by simpa [pbK, AdjoinRoot.powerBasis_dim] using hf_deg
  have : Module.Finite (ZMod 2) K := pbK.finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have hG_irr := irreducible_X_pow_sub_C_of_orderOf hq hq3 hk1
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, pbK.finrank, hdimK])
    hf_cyc hk1_ndvd
  have : Fact (Irreducible (X ^ q - C (AdjoinRoot.root (polyOfBits f)))) := ⟨hG_irr⟩
  let L := AdjoinRoot (X ^ q - C (AdjoinRoot.root (polyOfBits f)))
  let pbL := AdjoinRoot.powerBasis hG_irr.ne_zero
  have hdimL : pbL.dim = q := (AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow_sub_C ..)
  have : Module.Finite K L := pbL.finite
  have : Module.Finite (ZMod 2) L := Module.Finite.trans K L
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = 2 ^ (m * q) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      ← Module.finrank_mul_finrank (ZMod 2) K, pbK.finrank, pbL.finrank, hdimK, hdimL]
  have hζ_root : (polyOfBits f).aeval pbK.gen = 0 := by
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hy_pow : pbL.gen ^ q = algebraMap K L pbK.gen := by
    have hy0 := AdjoinRoot.eval₂_root (X ^ q - C (AdjoinRoot.root (polyOfBits f)))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hy0
    exact hy0
  obtain ⟨hpows_len, hpows_eval, hpows_entry⟩ := shoupPowers_spec (by omega) (by omega)
    hf_trim hf_len hf_irr.ne_zero hζ_root hy_pow (shoupBeta q f)
  simp only [shoupIrreducibleBits, hq, hq3, and_self, ↓reduceIte]
  exact kernelVecBits_eq_minpoly (IsIntegral.of_finite (ZMod 2) _)
    ((by simpa only [hf_len, Nat.add_sub_cancel] using
        evalL_shoupBeta (by omega) hf_irr.ne_zero hζ_root hy_pow :
        evalL pbK.gen pbL.gen q (shoupBeta q f) = _).symm ▸
      shoupBeta_minpoly_natDegree hq hq3 hm2 hm_min pbK.gen pbL hdimL hy_pow
        (hcardL ▸ FiniteField.pow_card pbL.gen))
    (by simp [shoupMinPolyMatrix, m])
    (List.forall_mem_map.mpr fun _ _ => (List.length_map ..).trans hpows_len)
    (shoupMinPolyMatrix_mulVec_zero_iff (by omega) pbK pbL hdimK hdimL _
      (shoupPowers q f (shoupBeta q f)) hpows_len hpows_eval hpows_entry)

end FieldInterpretation

/-- `polyOfBits (shoupIrreducibleBits q)` is irreducible for any odd prime `q`. -/
theorem irreducible_polyOfBits_shoupIrreducibleBits {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Irreducible (polyOfBits (shoupIrreducibleBits q)) :=
  (shoupIrreducibleBits_spec hq hq3).1

/-- `(polyOfBits (shoupIrreducibleBits q)).natDegree = q` for any odd prime `q`. -/
theorem natDegree_polyOfBits_shoupIrreducibleBits {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    (polyOfBits (shoupIrreducibleBits q)).natDegree = q :=
  (shoupIrreducibleBits_spec hq hq3).2.1

/-! ### Single-prime multiplication table and `O(N ^ (4 / 5))` affine disperser -/

/-- Symmetric-polynomial degree `t = max 1 ⌊N ^ (1 / 5)⌋` for the single-prime disperser. -/
@[expose] def primeSymDeg (N : ℕ) : ℕ := max 1 (fifthRoot N)

/-- Raw-bit evaluator for `primeDisperser` on a bit list of length `N`. -/
@[expose] def primeDisperserBits (N : ℕ) (x : List Bool) : Bool :=
  let q := primeDeg N
  let g := shoupIrreducibleBits q
  traceSymCoords (powerMulTable g) (N / q) (primeSymDeg N) x

/-- Unconditional explicit affine disperser for dimension `O(N ^ (4 / 5))`, evaluating
Ben-Sasson and Kopparty's `traceSym 1 r t` over `𝔽_{2 ^ q}` (`q = primeDeg N ≈ N ^ (3 / 5)`). -/
@[expose] def primeDisperser (N : ℕ) (x : BitString N) : Bool :=
  primeDisperserBits N (List.ofFn x)

/-- Explicit dimension threshold (`primeThreshold N + 1 = O(N ^ (4 / 5))`) at which
`primeDisperser N` is guaranteed to be an affine disperser. -/
@[expose] def primeThreshold (N : ℕ) : ℕ :=
  let q := primeDeg N
  let r := N / q
  let t := primeSymDeg N
  (N - r * q) + (r * (r + 1) + r * (r + 1) + q * t + q * r / t)

/-- `primeDisperser N` is an affine disperser for dimension `primeThreshold N + 1`. -/
theorem isAffineDisperser_primeDisperser (N : ℕ) :
    IsAffineDisperser (primeDisperser N) (primeThreshold N + 1) := by
  obtain ⟨hirr, -, htrim, hlen⟩ :=
    shoupIrreducibleBits_spec (primeDeg_spec N).1 (three_le_primeDeg N)
  obtain ⟨l, hl⟩ : ∃ l, shoupIrreducibleBits (primeDeg N) = l ++ [true] :=
    (polyTrim_eq_nil_or_append_true _).elim (fun h => by simp [htrim ▸ h] at hlen)
      fun ⟨l, h⟩ => ⟨l, htrim ▸ h⟩
  have hq_len : l.length = primeDeg N := by grind
  have : Fact (Irreducible (polyOfBits (l ++ [true]))) := ⟨hl ▸ hirr⟩
  let b := modulusBasis l
  have : Module.Finite (ZMod 2) (AdjoinRoot (polyOfBits (l ++ [true]))) := Module.Finite.of_basis b
  have : Finite (AdjoinRoot (polyOfBits (l ++ [true]))) := Module.finite_of_finite (ZMod 2)
  have hfinrank : finrank (ZMod 2) (AdjoinRoot (polyOfBits (l ++ [true]))) = l.length :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hl_prime : l.length.Prime := hq_len.symm ▸ (primeDeg_spec N).1
  rw [show primeDisperser N =
      traceSymBits 1 (N / l.length) (primeSymDeg N) b
        (blockPos (Nat.div_mul_le_self N l.length)) from
    funext fun x => by
      dsimp only [primeDisperser, primeDisperserBits]
      rw [hl, ← hq_len, traceSymCoords_eq (isMulTable_modulusBasis l)
        (lt_of_lt_of_le one_pos (le_max_left _ _) : 0 < primeSymDeg N) _, ofList_ofFn]]
  exact isAffineDisperser_of_forall_exists_ne fun V hV =>
    exists_traceSymBits_ne (s := 1) hfinrank (fun K hK => by
        simpa only [Nat.sub_add_cancel hl_prime.one_lt.le, Nat.div_self hl_prime.pos] using
          Cslib.card_subfield_le_of_lt_prime (n := l.length) (L := l.length - 1) hfinrank
            (fun p hp hpq => ((Nat.prime_dvd_prime_iff_eq hp hl_prime).mp hpq).symm ▸
              Nat.sub_lt hl_prime.pos one_pos) K hK)
      one_ne_zero (lt_of_lt_of_le one_pos (le_max_left _ _)) b (pos := blockPos _)
      (fun _ _ h =>
        finProdFinEquiv.injective (Fin.ext (by simpa [blockPos] using congrArg Fin.val h))) V
      (by simpa only [hV, primeThreshold, primeSymDeg, ← hq_len,
        max_eq_left (Nat.le_add_left 1 _)] using Nat.lt_succ_self _)

/-- For all sufficiently large `N`, `primeThreshold N + 1 ≤ 2148 * (fifthRoot N) ^ 4`. -/
theorem eventually_primeThreshold_le :
    ∀ᶠ N in atTop, primeThreshold N + 1 ≤ 2148 * (fifthRoot N) ^ 4 := by
  refine eventually_atTop.mpr ⟨32, fun N hN => ?_⟩
  set u := fifthRoot N
  set q := primeDeg N
  set r := N / q
  have hu2 : 2 ≤ u := by_contra fun hlt => by
    linarith [(fifthRoot_spec N).2, Nat.pow_le_pow_left (show u + 1 ≤ 2 by omega) 5]
  obtain ⟨_, hq_low, hq_high⟩ := primeDeg_spec N
  rw [primeThresholdBound, max_eq_right hu2] at hq_low hq_high
  have hN_ub : N ≤ 32 * u ^ 5 := (fifthRoot_spec N).2.le.trans
    ((Nat.pow_le_pow_left (show u + 1 ≤ 2 * u by omega) 5).trans_eq (by ring))
  have hr_ub : r ≤ 32 * u ^ 2 := Nat.div_le_of_le_mul <|
    hN_ub.trans ((by ring : 32 * u ^ 5 = u ^ 3 * (32 * u ^ 2)) ▸ Nat.mul_le_mul_right _ hq_low.le)
  have hwaste : N - r * q < q :=
    Nat.sub_eq_of_eq_add' (mul_comm q r ▸ (Nat.div_add_mod N q).symm) ▸ Nat.mod_lt N (by omega)
  have hqr_t_ub : q * r / u ≤ 32 * u ^ 4 :=
    Nat.div_le_of_le_mul <| (Nat.mul_div_le N q).trans (hN_ub.trans_eq (by ring))
  change (N - r * q) + (r * (r + 1) + r * (r + 1) + q * primeSymDeg N +
    q * r / primeSymDeg N) + 1 ≤ 2148 * u ^ 4
  rw [show primeSymDeg N = u from max_eq_right (by omega)]
  nlinarith [Nat.pow_pos (by omega : 0 < u) (n := 2), Nat.pow_pos (by omega : 0 < u) (n := 4)]

/-- Real-valued bound `primeThreshold N + 1 ≤ 2148 * N ^ (4 / 5)` for all large `N`. -/
theorem eventually_primeThreshold_real_le :
    ∀ᶠ N in atTop, ((primeThreshold N + 1 : ℕ) : ℝ) ≤ 2148 * (N : ℝ) ^ ((4 : ℝ) / 5) := by
  filter_upwards [eventually_primeThreshold_le] with N hle
  have h5 : ((fifthRoot N : ℝ) ^ (5 : ℕ)) ^ ((4 : ℝ) / 5) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (fifthRoot_spec N).1) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    show ((5 : ℕ) : ℝ) * (4 / 5) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h5
  exact ((Nat.cast_le (α := ℝ)).mpr hle).trans (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      mul_le_mul_of_nonneg_left h5 (by norm_num))

/-- Asymptotic threshold bound `primeThreshold N + 1 = O(N ^ (4 / 5))`. -/
theorem isBigO_primeThreshold :
    (fun N => ((primeThreshold N + 1 : ℕ) : ℝ)) =O[atTop] fun N => (N : ℝ) ^ ((4 : ℝ) / 5) := by
  refine IsBigO.of_bound 2148 ?_
  filter_upwards [eventually_primeThreshold_real_le] with N hrhs
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- `primeThreshold N + 1 < N` for all sufficiently large `N`. -/
theorem eventually_primeThreshold_lt : ∀ᶠ N in atTop, primeThreshold N + 1 < N := by
  filter_upwards [eventually_primeThreshold_le, eventually_ge_atTop (2149 ^ 5)] with N hle hN
  have hu : 2149 ≤ fifthRoot N := by_contra fun h => by
    linarith [(fifthRoot_spec N).2, Nat.pow_le_pow_left (show fifthRoot N + 1 ≤ 2149 by omega) 5]
  exact hle.trans_lt (((Nat.mul_lt_mul_of_pos_right (by omega : 2148 < fifthRoot N)
    (Nat.pow_pos (by omega : 0 < fifthRoot N) (n := 4))).trans_eq
    (pow_succ' (fifthRoot N) 4).symm).trans_le (fifthRoot_spec N).1)

end Cslib.AffineDisperser.Li
