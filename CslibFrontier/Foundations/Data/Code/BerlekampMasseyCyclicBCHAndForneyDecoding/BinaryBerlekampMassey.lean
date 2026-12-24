/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The Berlekamp–Massey algorithm for binary BCH codes

The syndromes `S₁, S₂, …` of a binary word satisfy `S₂ⱼ = Sⱼ ^ 2`. For such a sequence, over any
field of characteristic 2, every second discrepancy of the Berlekamp–Massey algorithm is zero. The
algorithm can therefore skip every second step, and it still finds the error locator of a binary
BCH code. The library numbers sequences from zero, `s j = Sⱼ₊₁`, so the relation reads
`s (2 * j + 1) = s j ^ 2` and the skipped steps are the odd ones.

Nothing is assumed about the number of errors in the first two results, as [Blahut2003] (§7.3,
p. 193) points out: they hold for every sequence with the relation.

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.binaryBerlekampMasseyRun`: the algorithm that performs only
  the even steps.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.lfsrDiscrepancy_berlekampMasseyLFSR_odd`: the discrepancy
  of every odd step is zero.
* `Cslib.Code.BerlekampMasseyBCHForney.binaryBerlekampMasseyRun_eq`: `k` steps of the shortened
  algorithm reach the same state as `2 * k` steps of the full one.
* `Cslib.Code.BerlekampMasseyBCHForney.binaryBerlekampMasseyRun_eq_locator`: `t` steps find the
  number of errors and the error locator of a binary word with at most `t` errors.

## Implementation notes

The proof follows [Berlekamp1968] (Lemma 7.61 and Theorem 7.62). Let `T = 1 + S₁ X + S₂ X ^ 2 + ⋯`.
The relation says that the even part of `T` is `T ^ 2`, so the only even term of `T⁻¹` is the
constant one. By induction, the product of `T` with the current connection polynomial has no odd
terms among those already read, and dividing by `T` shows that the next even term is zero too.
Berlekamp's algorithm keeps the evaluator polynomials as well, and has a further rule for a nonzero
discrepancy at an odd step, which cannot occur here. The induction is for `berlekampMasseyRun`,
which has neither.

[Blahut2003] concludes on p. 193 that every second discrepancy is zero, and gives the combined
iteration, with the skipped step first. The supporting Theorem 7.3.1 is about a connection
polynomial of degree `ν` whose recurrence also holds at the index `ν`, where it uses a term `S₀`
before the start of the sequence. The proof here does not use that theorem and needs no such term.

An even step still uses the syndromes `S₂ⱼ` in its discrepancy. No operation count is claimed.

## References

* [Berlekamp1968], §7.6, pp. 192–194.
* [Blahut2003], §7.3, pp. 191–193.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open PowerSeries

universe u

variable {F : Type u} [Field F]

/-- The power series `1 + s 0 X + s 1 X ^ 2 + ⋯`. -/
private noncomputable def genSeries (s : ℕ → F) : F⟦X⟧ := 1 + X * mk s

/-- The discrepancy is a coefficient of the product of the two series. -/
private theorem coeff_connectionPoly_mul (R : LFSRConfig F) (s : ℕ → F) {m : ℕ} (h : R.len ≤ m) :
    coeff (m + 1) ((R.connectionPoly : F⟦X⟧) * genSeries s) = lfsrDiscrepancy R s m := by
  rw [genSeries, mul_add, mul_one, mul_left_comm, map_add, coeff_succ_X_mul, Polynomial.coeff_coe,
    R.coeff_connectionPoly, R.conn_eq_zero_of_gt _ (by omega), zero_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, lfsrDiscrepancy_eq_sum_of_le R s m m h]
  simp [LFSRConfig.coeff_connectionPoly]

/-- In characteristic 2, squaring a power series squares the coefficients and doubles indices. -/
private theorem coeff_sq [CharP F 2] (p : F⟦X⟧) (n : ℕ) :
    coeff n (p ^ 2) = if Even n then coeff (n / 2) p ^ 2 else 0 := by
  rw [← map_frobenius_expand 2 two_ne_zero, coeff_map, coeff_expand]
  simp only [even_iff_two_dvd]
  split_ifs <;> simp [frobenius_def]

/-- The generating series starts with 1. -/
private theorem constantCoeff_genSeries (s : ℕ → F) : constantCoeff (genSeries s) = 1 := by
  simp [genSeries]

/-- The even coefficients of the generating series are those of its square. -/
private theorem coeff_genSeries_even [CharP F 2] {s : ℕ → F} {N : ℕ}
    (hs : ∀ j, 2 * j + 1 < N → s (2 * j + 1) = s j ^ 2) {n : ℕ} (hn : Even n) (hN : n ≤ N) :
    coeff n (genSeries s) = coeff n (genSeries s ^ 2) := by
  rw [coeff_sq, ite_eq_left hn]
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k) / 2 = k by omega]
  cases k with
  | zero => simp [constantCoeff_genSeries]
  | succ j =>
    rw [show j + 1 + (j + 1) = 2 * j + 1 + 1 by omega]
    simp only [genSeries, map_add, coeff_succ_X_mul, coeff_mk, coeff_one, Nat.succ_ne_zero,
      ite_false, zero_add]
    exact hs j (by omega)

/-- The reciprocal of the generating series has no even term but the constant one. -/
private theorem coeff_inv_genSeries [CharP F 2] {s : ℕ → F} {N : ℕ}
    (hs : ∀ j, 2 * j + 1 < N → s (2 * j + 1) = s j ^ 2) {n : ℕ} (hn : Even n) (h0 : n ≠ 0)
    (hN : n ≤ N) : coeff n (genSeries s)⁻¹ = 0 := by
  have hT : genSeries s * (genSeries s)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_genSeries]; exact one_ne_zero)
  calc coeff n (genSeries s)⁻¹
      = coeff n ((genSeries s)⁻¹ ^ 2 * genSeries s) := by
        rw [sq, mul_assoc, mul_comm _ (genSeries s), hT, mul_one]
    _ = coeff n ((genSeries s)⁻¹ ^ 2 * genSeries s ^ 2) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : Even i
        · rw [coeff_genSeries_even hs (by grind) (by omega)]
        · rw [coeff_sq _ i, ite_eq_right hi, zero_mul, zero_mul]
    _ = 0 := by rw [← mul_pow, mul_comm, hT, one_pow, coeff_one, ite_eq_right h0]

/-- If a polynomial `P` of degree below `n` has a product with the generating series without odd
terms below the even index `n`, then the product has no term at `n` either. -/
private theorem coeff_mul_genSeries_eq_zero [CharP F 2] {s : ℕ → F} {N : ℕ}
    (hs : ∀ j, 2 * j + 1 < N → s (2 * j + 1) = s j ^ 2) {n : ℕ} (hn : Even n) (hN : n ≤ N)
    {P : F⟦X⟧} (hP : coeff n P = 0)
    (hodd : ∀ i < n, Odd i → coeff i (P * genSeries s) = 0) :
    coeff n (P * genSeries s) = 0 := by
  have hT : genSeries s * (genSeries s)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_genSeries]; exact one_ne_zero)
  have h : coeff n (P * genSeries s * (genSeries s)⁻¹) = 0 := by rwa [mul_assoc, hT, mul_one]
  rw [coeff_mul, Finset.sum_eq_single (n, 0)] at h
  · simpa [constantCoeff_genSeries] using h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp_all)
    by_cases hi : Odd i
    · rw [hodd i (by omega) hi, zero_mul]
    · rw [coeff_inv_genSeries hs (by grind) hj (by omega), mul_zero]
  · simp

/-- Shifting by one more place moves the coefficients up by one. -/
private theorem coeff_shift_succ (p q : F⟦X⟧) (k i : ℕ) :
    coeff (i + 1) (X ^ (k + 1) * p * q) = coeff i (X ^ k * p * q) := by
  rw [pow_succ', mul_assoc X, mul_assoc X, coeff_succ_X_mul]

/-- The state before an even step: the products of the current register and of the shifted
reference register with the generating series have no odd terms among those already read. -/
private structure EvenInv (s : ℕ → F) (m : ℕ) (st : BMState F) : Prop where
  cur : ∀ i ≤ m, Odd i → coeff i ((st.cur.connectionPoly : F⟦X⟧) * genSeries s) = 0
  prev : ∀ i ≤ m, Odd i → coeff i (X ^ st.shift * (st.prev.connectionPoly : F⟦X⟧) * genSeries s) = 0
  disc : coeff (m + 1) (X ^ st.shift * (st.prev.connectionPoly : F⟦X⟧) * genSeries s) = st.prevDisc
  disc_ne : st.prevDisc ≠ 0

/-- The invariant holds at the start. -/
private theorem evenInv_init (s : ℕ → F) : EvenInv s 0 (bmInitState F) := by
  have h2 : (bmInitState F).prev.connectionPoly = 1 := by
    simp [LFSRConfig.connectionPoly, bmInitState]
  refine ⟨fun i hi ho => ?_, fun i hi ho => ?_, ?_, one_ne_zero⟩
  · obtain rfl : i = 0 := by omega
    simp at ho
  · obtain rfl : i = 0 := by omega
    simp at ho
  · rw [h2, Polynomial.coe_one, show (bmInitState F).shift = 0 + 1 from rfl, coeff_shift_succ]
    simp [constantCoeff_genSeries, bmInitState]

variable [DecidableEq F]

/-- Skip a step: count it, but leave the registers alone. This is what `bmStep` does when the
discrepancy is zero. -/
@[expose] def BMState.skip (st : BMState F) : BMState F :=
  { st with shift := st.shift + 1, shift_pos := Nat.succ_le_succ (Nat.zero_le st.shift) }

/-- A step with zero discrepancy is skipped. -/
private theorem bmStep_of_eq_zero {st : BMState F} {s : ℕ → F} {m : ℕ}
    (h : lfsrDiscrepancy st.cur s m = 0) : bmStep st s m = st.skip := by
  unfold bmStep
  exact ite_eq_left h

/-- The new reference register at a nonzero discrepancy. -/
private theorem bmStep_prev_of_ne_zero {st : BMState F} {s : ℕ → F} {m : ℕ}
    (h : lfsrDiscrepancy st.cur s m ≠ 0) :
    (bmStep st s m).prev = st.cur ∧ (bmStep st s m).shift = 1 ∧
        (bmStep st s m).prevDisc = lfsrDiscrepancy st.cur s m ∨
      (bmStep st s m).prev = st.prev ∧ (bmStep st s m).shift = st.shift + 1 ∧
        (bmStep st s m).prevDisc = st.prevDisc := by
  unfold bmStep
  extract_lets d newLen scale coeffs newConn nextCfg
  rw [ite_eq_right h]
  split_ifs
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

/-- After an even step the current register still gives no odd term, one place further. -/
private theorem EvenInv.step_cur {s : ℕ → F} {m : ℕ} {st : BMState F} (h : EvenInv s m st)
    (hbal : st.cur.len + st.prev.len + st.shift = m + 1) (hlen : st.cur.len ≤ m) :
    ∀ i ≤ m + 1, Odd i →
      coeff i (((bmStep st s m).cur.connectionPoly : F⟦X⟧) * genSeries s) = 0 := by
  intro i hi hodd
  rw [connectionPoly_bmStep st s m hbal.le, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, sub_mul,
    mul_assoc, map_sub, coeff_C_mul]
  obtain hi | rfl := Nat.lt_or_eq_of_le hi
  · rw [h.cur i (by omega) hodd, h.prev i (by omega) hodd, mul_zero, sub_zero]
  · rw [coeff_connectionPoly_mul _ s hlen, h.disc, mul_assoc, inv_mul_cancel₀ h.disc_ne, mul_one,
      sub_self]

/-- An even step followed by a skipped one keeps the invariant. -/
private theorem EvenInv.step_skip {s : ℕ → F} {m : ℕ} (hm : Even m) {st : BMState F}
    (h : EvenInv s m st)
    (hbal : st.cur.len + st.prev.len + st.shift = m + 1) (hlen : st.cur.len ≤ m) :
    EvenInv s (m + 2) (bmStep st s m).skip := by
  have hcur : ∀ i ≤ m + 2, Odd i →
      coeff i (((bmStep st s m).skip.cur.connectionPoly : F⟦X⟧) * genSeries s) = 0 :=
    fun i hi hodd => h.step_cur hbal hlen i (by grind) hodd
  have key : ∀ (k : ℕ) (R : LFSRConfig F),
      (∀ i ≤ m, Odd i → coeff i (X ^ k * (R.connectionPoly : F⟦X⟧) * genSeries s) = 0) →
      ∀ i ≤ m + 2, Odd i → coeff i (X ^ (k + 2) * (R.connectionPoly : F⟦X⟧) * genSeries s) = 0 := by
    intro k R hR i hi hodd
    match i with
    | 0 => simp at hodd
    | 1 => rw [coeff_shift_succ, pow_succ', mul_assoc, mul_assoc, coeff_zero_X_mul]
    | i + 2 => rw [coeff_shift_succ, coeff_shift_succ]; exact hR i (by omega) (by grind)
  by_cases hd : lfsrDiscrepancy st.cur s m = 0
  · rw [bmStep_of_eq_zero hd] at hcur ⊢
    refine ⟨hcur, key _ _ h.prev, ?_, h.disc_ne⟩
    exact (coeff_shift_succ ..).trans ((coeff_shift_succ ..).trans h.disc)
  · obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := bmStep_prev_of_ne_zero hd
    · refine ⟨hcur, ?_, ?_, ?_⟩ <;> simp only [BMState.skip, h1, h2, h3]
      · exact key 0 _ (by simpa using h.cur)
      · rw [coeff_shift_succ, coeff_shift_succ, pow_zero, one_mul,
          coeff_connectionPoly_mul _ s hlen]
      · exact hd
    · refine ⟨hcur, ?_, ?_, ?_⟩ <;> simp only [BMState.skip, h1, h2, h3]
      · exact key _ _ h.prev
      · rw [coeff_shift_succ, coeff_shift_succ, h.disc]
      · exact h.disc_ne

/-- The discrepancy of an odd step after an even one is zero. -/
private theorem EvenInv.discrepancy_eq_zero [CharP F 2] {s : ℕ → F} {N m : ℕ}
    (hs : ∀ j, 2 * j + 1 < N → s (2 * j + 1) = s j ^ 2) (hm : Even m) (hN : m + 1 < N)
    (h : EvenInv s m (berlekampMasseyRun s m)) :
    lfsrDiscrepancy (berlekampMasseyLFSR s (m + 1)) s (m + 1) = 0 := by
  have hl := (berlekampMasseyLFSR_generates_and_minimal s (m + 1)).1
  rw [← coeff_connectionPoly_mul _ s hl]
  refine coeff_mul_genSeries_eq_zero hs (by grind) hN
    (by rw [Polynomial.coeff_coe, LFSRConfig.coeff_connectionPoly]
        exact LFSRConfig.conn_eq_zero_of_gt _ _ (by omega))
    fun i hi hodd => h.step_cur (berlekampMasseyRun_length_balance s m)
      (berlekampMasseyLFSR_generates_and_minimal s m).1 i (by omega) hodd

/-- The invariant holds before every even step. -/
private theorem evenInv_run [CharP F 2] {s : ℕ → F} {N : ℕ}
    (hs : ∀ j, 2 * j + 1 < N → s (2 * j + 1) = s j ^ 2) (k : ℕ) (hk : 2 * k ≤ N) :
    EvenInv s (2 * k) (berlekampMasseyRun s (2 * k)) := by
  induction k with
  | zero => exact evenInv_init s
  | succ k ih =>
    have h := ih (by omega)
    have hd := h.discrepancy_eq_zero hs (even_two_mul k) (by omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, berlekampMasseyRun, bmStep_of_eq_zero hd]
    exact h.step_skip (even_two_mul k) (berlekampMasseyRun_length_balance s _)
      (berlekampMasseyLFSR_generates_and_minimal s _).1

/-- **Every second discrepancy is zero** (the claim about the discrepancies in [Berlekamp1968],
Theorem 7.62; [Blahut2003], §7.3, p. 193): in characteristic 2, if `s (2 * j + 1) = s j ^ 2` for
every `j ≤ k`, then the register found from the first `2 * k + 1` terms also generates the next one,
`s (2 * k + 1)`. -/
theorem lfsrDiscrepancy_berlekampMasseyLFSR_odd [CharP F 2] {s : ℕ → F} {k : ℕ}
    (hs : ∀ j ≤ k, s (2 * j + 1) = s j ^ 2) :
    lfsrDiscrepancy (berlekampMasseyLFSR s (2 * k + 1)) s (2 * k + 1) = 0 :=
  have hs' : ∀ j, 2 * j + 1 < 2 * k + 2 → s (2 * j + 1) = s j ^ 2 := fun j _ => hs j (by omega)
  (evenInv_run hs' k (by omega)).discrepancy_eq_zero hs' (even_two_mul k) (by omega)

/-- The Berlekamp–Massey algorithm for binary BCH codes ([Berlekamp1968], Algorithm 7.64;
[Blahut2003], §7.3, p. 193): step `k` reads `s (2 * k)` and skips `s (2 * k + 1)`. The state is that
of `berlekampMasseyRun`, so the choice between registers uses the stored length, where Berlekamp
uses the degree of the connection polynomial. -/
@[expose] def binaryBerlekampMasseyRun (s : ℕ → F) : ℕ → BMState F
  | 0 => bmInitState F
  | k + 1 => (bmStep (binaryBerlekampMasseyRun s k) s (2 * k)).skip

/-- **Skipping every second step is correct**: in characteristic 2, if `s (2 * j + 1) = s j ^ 2` for
the terms read, `k` steps of the shortened algorithm give the state of the full algorithm after
`2 * k` steps. -/
theorem binaryBerlekampMasseyRun_eq [CharP F 2] {s : ℕ → F} {k : ℕ}
    (hs : ∀ j < k, s (2 * j + 1) = s j ^ 2) :
    binaryBerlekampMasseyRun s k = berlekampMasseyRun s (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binaryBerlekampMasseyRun, ih fun j hj => hs j (by omega),
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, berlekampMasseyRun]
    exact (bmStep_of_eq_zero (lfsrDiscrepancy_berlekampMasseyLFSR_odd
      fun j hj => hs j (by omega))).symm

/-- The first `k` steps of the shortened algorithm depend only on the terms below `2 * k - 1`. -/
private theorem binaryBerlekampMasseyRun_congr {s s' : ℕ → F} {k : ℕ}
    (h : ∀ j < 2 * k - 1, s j = s' j) :
    binaryBerlekampMasseyRun s k = binaryBerlekampMasseyRun s' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binaryBerlekampMasseyRun, binaryBerlekampMasseyRun, ih fun j hj => h j (by omega)]
    have hd : lfsrDiscrepancy (binaryBerlekampMasseyRun s' k).cur s (2 * k) =
        lfsrDiscrepancy (binaryBerlekampMasseyRun s' k).cur s' (2 * k) :=
      Finset.sum_congr rfl fun j _ => by rw [h _ (by omega)]
    simp only [bmStep, hd]

/-- **Binary BCH decoding needs only every second step**: if a received binary word `c + e` differs
from a word `c` with `2 * t` zero syndromes, starting at the exponent 1, in at most `t` places, then
`t` steps of the shortened algorithm on its syndromes give the number of errors and the error
locator polynomial. The last syndrome, number `2 * t`, is not used. -/
theorem binaryBerlekampMasseyRun_eq_locator [CharP F 2] {n : ℕ} (loc : Fin n → F)
    (hloc_ne : ∀ i, loc i ≠ 0) (hloc_inj : Function.Injective loc) (t : ℕ) {c e : Fin n → F}
    (hc : IsAlternantBCHWord loc 1 t c) (he : cyclicWordWeight e ≤ t)
    (hbin : ∀ i, (c + e) i ^ 2 = (c + e) i) {syn : ℕ → F}
    (hsyn : ∀ j < 2 * t - 1, syn j = ∑ i, (c + e) i * loc i ^ (1 + j)) :
    let R := (binaryBerlekampMasseyRun syn t).cur
    R.len = cyclicWordWeight e ∧ R.connectionPoly = bchErrorLocator loc e := by
  rw [binaryBerlekampMasseyRun_congr hsyn]
  have hrel : ∀ j < t, (∑ i, (c + e) i * loc i ^ (1 + (2 * j + 1))) =
      (∑ i, (c + e) i * loc i ^ (1 + j)) ^ 2 := fun j _ => by
    rw [CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, hbin, ← pow_mul]
    ring
  rw [binaryBerlekampMasseyRun_eq hrel]
  obtain ⟨h1, h2, -⟩ :=
    berlekampMassey_eq_locator_evaluator loc hloc_ne hloc_inj 1 t hc he fun _ _ => rfl
  exact ⟨h1, h2⟩

end Cslib.Code.BerlekampMasseyBCHForney
