/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# Tests for linear complexity

Two shift-register sequences over `𝔽₂` of period `127`, with the irreducible characteristic
polynomials `p₁ = X ^ 7 + X ^ 6 + 1` and `p₂ = X ^ 7 + X + 1` and the state `1`, have certified
linear complexity `7`. Their sum has minimal polynomial `p₁ p₂`, both from the theorem on
distinct irreducible polynomials and from a certificate of its own, so its linear complexity is
`14`. The distinctness hypothesis of the theorem matters: a sum of two nonzero sequences with
the same polynomial `p₁` has linear complexity `7`. A wrong claim for the sum is rejected, and
a sequence of period `4` that no irreducible polynomial generates has a certificate too.

The first `28 = 2 * 14` bits of the sum have certified linear complexity `14`, and they
determine the sum among the sequences of linear complexity at most `14`; the first `20` bits have
linear complexity `10`, and a sequence of linear complexity at most `10` agrees with the sum on
them. Adding the period-`4` sequence, whose minimal polynomial `(X + 1)⁴` is coprime to `p₁`,
to the first register gives least period `lcm(127, 4) = 508`. The one-bit prefix `1` has a
certificate at the bound `2d = n + 1` of the check, and the impulse `1, 0, 0, …` shows that a
window of `2L` terms away from the start needs a minimal polynomial with nonzero constant term.

The period words and the certificates were computed by an untrusted script (Berlekamp–Massey
for the polynomial, Gaussian elimination for the Hankel inverse), which is not part of the
library. Each kernel check takes under 0.3 s. The final section tests ultimate periodicity,
preperiods, and Hankel singularity at `r > L` on preperiodic binary sequences (`impulse` plus
`periodicSeq 3 3` of period `3`, and a three-summand sum of period `12`) as well as the
non-ultimately-periodic rational sequence `2 ^ n`.
-/

public section

namespace CslibFrontierTests.LinearComplexity

open Cslib Cslib.LinearRecurringSeq Polynomial

/-- `X ^ 7 + X ^ 6 + 1`. -/
abbrev p₁ : ℕ := 0b11000001

/-- `X ^ 7 + X + 1`. -/
abbrev p₂ : ℕ := 0b10000011

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₁ : ℕ := 4040834931373573182622934195791118209

/-- One period of the sequence with characteristic polynomial `p₂` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₂ : ℕ := 168363426675789975674233829124643250305

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 1, 0, 1, 0, 1`. -/
def x₁ : ℕ := 167503989922316372984526455981787244117

/-- The first sequence. -/
abbrev u₁ : ℕ → ZMod 2 := periodicSeq 127 w₁

/-- The second sequence. -/
abbrev u₂ : ℕ → ZMod 2 := periodicSeq 127 w₂

/-- The third sequence, with the polynomial of the first. -/
abbrev v₁ : ℕ → ZMod 2 := periodicSeq 127 x₁

/-! ### Single shift registers -/

/-- The certificate for `u₁`. -/
def cert₁ : PeriodicMinpolyCert := ⟨127, w₁, p₁, [1, 96, 48, 24, 12, 6, 2]⟩

/-- The certificate for `u₂`. -/
def cert₂ : PeriodicMinpolyCert := ⟨127, w₂, p₂, [1, 64, 32, 16, 8, 4, 2]⟩

/-- The certificate for `v₁`. -/
def certV₁ : PeriodicMinpolyCert := ⟨127, x₁, p₁, [98, 49, 120, 60, 30, 15, 5]⟩

theorem cert₁_check : cert₁.check = true := by decide +kernel

theorem cert₂_check : cert₂.check = true := by decide +kernel

theorem certV₁_check : certV₁.check = true := by decide +kernel

theorem minpoly_u₁ : minpoly u₁ = polyOfCode p₁ := cert₁.minpoly_eq cert₁_check

theorem minpoly_u₂ : minpoly u₂ = polyOfCode p₂ := cert₂.minpoly_eq cert₂_check

theorem minpoly_v₁ : minpoly v₁ = polyOfCode p₁ := certV₁.minpoly_eq certV₁_check

theorem linearComplexity_u₁ : linearComplexity u₁ = 7 :=
  (cert₁.linearComplexity_eq cert₁_check).trans (by decide +kernel)

theorem linearComplexity_u₂ : linearComplexity u₂ = 7 :=
  (cert₂.linearComplexity_eq cert₂_check).trans (by decide +kernel)

theorem irreducible_p₁ : Irreducible (polyOfCode p₁) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

theorem irreducible_p₂ : Irreducible (polyOfCode p₂) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

/-! ### The sum of two shift registers -/

/-- **The sum of the two registers has minimal polynomial `p₁ p₂` and linear complexity
`7 + 7`**, from `minpoly_sum_of_irreducible`. -/
theorem minpoly_u₁_add_u₂ :
    minpoly (u₁ + u₂) = polyOfCode p₁ * polyOfCode p₂ ∧ linearComplexity (u₁ + u₂) = 7 + 7 := by
  have h := minpoly_sum_of_irreducible Finset.univ ![polyOfCode p₁, polyOfCode p₂] ![u₁, u₂]
    (fun i _ => by fin_cases i <;> simp [irreducible_p₁, irreducible_p₂])
    (fun i _ => by
      fin_cases i <;> exact monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree (by decide)).1)
    (fun i _ j _ hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (polyOfCode_injective hij) (by decide))
    (fun i _ => by
      fin_cases i
      · exact minpoly_dvd_iff.1 minpoly_u₁.dvd
      · exact minpoly_dvd_iff.1 minpoly_u₂.dvd)
    (fun i _ h => by
      have := congrFun h 0
      fin_cases i <;> revert this <;> decide +kernel)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [h.1, h.2, natDegree_polyOfCode (by decide), natDegree_polyOfCode (by decide),
    ← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two]
  exact ⟨rfl, by decide +kernel⟩

/-- The certificate for `u₁ + u₂`: the polynomial `25027` is `p₁ p₂`. -/
def certSum : PeriodicMinpolyCert := ⟨127, w₁ ^^^ w₂, 25027,
  [8739, 979, 12552, 6276, 3138, 1569, 4562, 10954, 14150, 7075, 15664, 7832, 3916, 9605]⟩

theorem certSum_check : certSum.check = true := by decide +kernel

/-- **The certified linear complexity of the sum is `7 + 7`**, checked directly. -/
theorem linearComplexity_u₁_add_u₂ : linearComplexity (u₁ + u₂) = 14 := by
  rw [periodicSeq_add]
  exact (certSum.linearComplexity_eq certSum_check).trans (by decide +kernel)

/-- **A rejected claim**: the sum does not have linear complexity `7` with polynomial `p₁`; the
check fails with the certificate of `u₁`, and the claim is false, since the minimal polynomial is
`p₁ p₂` (`minpoly_u₁_add_u₂`). -/
theorem certSum_wrong : ({ certSum with poly := p₁, rows := cert₁.rows } :
    PeriodicMinpolyCert).check = false := by decide +kernel

/-- A wrong Hankel inverse is rejected even with the right polynomial. -/
theorem certSum_wrong_rows : ({ certSum with rows := certSum.rows.reverse } :
    PeriodicMinpolyCert).check = false := by decide +kernel

/-! ### Distinct polynomials matter -/

/-- The certificate for `u₁ + v₁`, two sequences with the same polynomial `p₁`. -/
def certMerge : PeriodicMinpolyCert := ⟨127, w₁ ^^^ x₁, p₁, [44, 22, 11, 101, 82, 41, 88]⟩

theorem certMerge_check : certMerge.check = true := by decide +kernel

/-- **Equal polynomials merge**: `u₁` and `v₁` are nonzero with minimal polynomial `p₁`, but
their sum has linear complexity `7`, not `14`. -/
theorem linearComplexity_u₁_add_v₁ : linearComplexity (u₁ + v₁) = 7 := by
  rw [periodicSeq_add]
  exact (certMerge.linearComplexity_eq certMerge_check).trans (by decide +kernel)

/-! ### A sequence that is not a single register with irreducible polynomial -/

/-- The sequence `1, 0, 0, 0, 1, 0, 0, 0, …` of period `4` has minimal polynomial
`X⁴ + 1 = (X + 1)⁴`. -/
def certPeriod4 : PeriodicMinpolyCert := ⟨4, 1, 0b10001, [1, 8, 4, 2]⟩

theorem certPeriod4_check : certPeriod4.check = true := by decide +kernel

theorem linearComplexity_period4 : linearComplexity (periodicSeq 4 1) = 4 :=
  (certPeriod4.linearComplexity_eq certPeriod4_check).trans (by decide +kernel)

theorem minpoly_period4 : minpoly (periodicSeq 4 1) = polyOfCode 0b10001 :=
  certPeriod4.minpoly_eq certPeriod4_check

/-! ### Finite prefixes of the sum -/

theorem minpoly_u₁_add_u₂_ne_zero : minpoly (u₁ + u₂) ≠ 0 := fun h => by
  have := linearComplexity_u₁_add_u₂
  rw [linearComplexity, h, natDegree_zero] at this
  exact absurd this (by decide)

/-- The first `127` terms of `u₁ + u₂` are the bits of `w₁ ^^^ w₂`. -/
theorem bitSeq_eq_u₁_add_u₂ : ∀ j < 127, bitSeq (w₁ ^^^ w₂) j = (u₁ + u₂) j := fun j hj => by
  rw [periodicSeq_add, periodicSeq, bitSeq, Nat.mod_eq_of_lt hj]

/-- The certificate for the first `28` terms: the generator `p₁ p₂` and the Hankel inverse of
the periodic certificate, whose `14 × 14` Hankel matrix uses only the first `27` terms. -/
def certPrefix28 : PrefixLinearComplexityCert := ⟨28, w₁ ^^^ w₂, 25027, certSum.rows⟩

theorem certPrefix28_check : certPrefix28.check = true := by decide +kernel

/-- **The first `28` terms have linear complexity `14`**, from the prefix certificate. -/
theorem prefixLinearComplexity_28 : prefixLinearComplexity 28 (u₁ + u₂) = 14 := by
  rw [← prefixLinearComplexity_congr fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)]
  exact (certPrefix28.prefixLinearComplexity_eq certPrefix28_check).trans (by decide +kernel)

/-- The certificate for the first `20` terms, with a generator of degree `10`. -/
def certPrefix20 : PrefixLinearComplexityCert :=
  ⟨20, w₁ ^^^ w₂, 1581, [395, 979, 884, 49, 782, 12, 6, 3, 791, 790]⟩

theorem certPrefix20_check : certPrefix20.check = true := by decide +kernel

/-- **A short prefix has a smaller linear complexity**: the first `20` terms of `u₁ + u₂` have
linear complexity `10`, not `14`. -/
theorem prefixLinearComplexity_20 : prefixLinearComplexity 20 (u₁ + u₂) = 10 := by
  rw [← prefixLinearComplexity_congr fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)]
  exact (certPrefix20.prefixLinearComplexity_eq certPrefix20_check).trans (by decide +kernel)

/-- **The check accepts `2d = n + 1`**: the one-bit prefix `1` has linear complexity `1`, with the
generator `X + 1` (code `3`) and the `1 × 1` Hankel matrix `(1)`. A prefix of length `n` whose
linear complexity exceeds `(n + 1) / 2` has no certificate. -/
theorem prefixLinearComplexity_one_bit : prefixLinearComplexity 1 (bitSeq 1) = 1 :=
  (PrefixLinearComplexityCert.prefixLinearComplexity_eq (c := ⟨1, 1, 3, [1]⟩)
    (by decide +kernel)).trans (by decide +kernel)

/-! ### Determination by the first `2L` terms -/

/-- **`u₁ + u₂` is determined by its first `28` bits** among the sequences of linear complexity
at most `14`. -/
theorem eq_u₁_add_u₂_of_forall_lt_28 {v : ℕ → ZMod 2} (hv : minpoly v ≠ 0)
    (hvk : linearComplexity v ≤ 14) (h : ∀ j < 28, v j = (u₁ + u₂) j) : v = u₁ + u₂ :=
  eq_of_forall_lt_two_mul hv minpoly_u₁_add_u₂_ne_zero hvk linearComplexity_u₁_add_u₂.le h

/-- **Twenty bits do not determine it**: the generator of degree `10` of the first `20` terms,
extended to a whole sequence, gives a sequence of linear complexity at most `10` that agrees with
`u₁ + u₂` on them. -/
theorem exists_ne_u₁_add_u₂_of_forall_lt_20 : ∃ v : ℕ → ZMod 2, minpoly v ≠ 0 ∧
    linearComplexity v ≤ 10 ∧ (∀ j < 20, v j = (u₁ + u₂) j) ∧ v ≠ u₁ + u₂ := by
  have hd : (polyOfCode 1581).natDegree = 10 :=
    (natDegree_polyOfCode_eq_log2 (by decide)).trans (by decide +kernel)
  have hw : windowsCheck 1581 (w₁ ^^^ w₂) 10 = true := by decide +kernel
  have hm : (polyOfCode 1581).Monic :=
    monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree (by decide)).1
  have hgen : GeneratesPrefix 20 (u₁ + u₂) (polyOfCode 1581) :=
    GeneratesPrefix.congr ⟨hm, fun j hj => (windowsCheck_iff (by decide)).1 hw j (by omega)⟩
      fun j hj => bitSeq_eq_u₁_add_u₂ j (by omega)
  obtain ⟨v, hv, hvu⟩ := hgen.exists_extension
  have hv0 : minpoly v ≠ 0 := minpoly_ne_zero hm.ne_zero hv
  have hle : linearComplexity v ≤ 10 :=
    hd ▸ natDegree_le_of_dvd (minpoly_dvd_iff.2 hv) hm.ne_zero
  refine ⟨v, hv0, hle, hvu, fun h => ?_⟩
  have := linearComplexity_u₁_add_u₂
  rw [← h] at this
  omega

/-- The impulse `1, 0, 0, …`. -/
def impulse : ℕ → ZMod 2 := fun n => if n = 0 then 1 else 0

/-- **A window away from the start needs the constant-term hypothesis** of
`eq_of_forall_lt_two_mul_add`: the impulse has minimal polynomial `X`, with constant term `0`,
and linear complexity `1`; the zero sequence has linear complexity `0`. They agree at indices `1`
and `2`, a window of `2 * 1` terms, and differ at index `0`. -/
theorem impulse_window : minpoly impulse = X ∧ linearComplexity impulse = 1 ∧
    linearComplexity (0 : ℕ → ZMod 2) = 0 ∧
    (∀ i < 2 * 1, impulse (1 + i) = (0 : ℕ → ZMod 2) (1 + i)) ∧ impulse ≠ 0 := by
  have hne : impulse ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hX : minpoly impulse = X := by
    refine minpoly_eq_of_irreducible irreducible_X monic_X (funext fun n => ?_) hne
    rw [aeval_X, ← pow_one shift, shift_pow_apply]
    simp [impulse]
  refine ⟨hX, ?_, ?_, fun i _ => by simp [impulse], hne⟩
  · rw [linearComplexity, hX, natDegree_X]
  · rw [linearComplexity, minpoly_eq_one_iff.2 rfl, natDegree_one]

/-! ### Periods -/

theorem minimalPeriod_u₁ : Function.minimalPeriod shift u₁ = 127 := by
  have h := (isPeriodicPt_shift_iff.2 (periodicSeq_periodic 127 w₁)).minimalPeriod_dvd
  rcases (Nat.dvd_prime (by decide +kernel)).1 h with h1 | h1
  · have := isPeriodicPt_shift_iff.1 (h1 ▸ Function.isPeriodicPt_minimalPeriod shift u₁) 0
    revert this
    decide +kernel
  · exact h1

theorem minimalPeriod_period4 : Function.minimalPeriod shift (periodicSeq 4 1) = 4 := by
  have h := (isPeriodicPt_shift_iff.2 (periodicSeq_periodic 4 1)).minimalPeriod_dvd
  have h2 : ¬ Function.minimalPeriod shift (periodicSeq 4 1) ∣ 2 := fun h2 => by
    have := isPeriodicPt_shift_iff.1 ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h2) 0
    revert this
    decide +kernel
  have := Nat.le_of_dvd (by decide) h
  interval_cases hm : Function.minimalPeriod shift (periodicSeq 4 1) <;> simp_all

/-- The order of `X` modulo `p₁` is `127`, from the least period of `u₁`. -/
example : orderOf (AdjoinRoot.root (polyOfCode p₁)) = 127 := by
  rw [← minpoly_u₁, ← minimalPeriod_shift_eq_orderOf, minimalPeriod_u₁]

/-- **The least period of a sum with coprime minimal polynomials is the lcm**: `u₁` (period
`127`, minimal polynomial `p₁`) plus the period-`4` sequence (minimal polynomial `(X + 1)⁴`) has
least period `lcm(127, 4) = 508`. -/
theorem minimalPeriod_u₁_add_period4 :
    Function.minimalPeriod shift (u₁ + periodicSeq 4 1) = 508 := by
  have hcop : IsCoprime (minpoly u₁) (minpoly (periodicSeq 4 1)) := by
    rw [minpoly_u₁, minpoly_period4, irreducible_p₁.coprime_iff_not_dvd]
    intro h
    have := natDegree_le_of_dvd h (polyOfCode_ne_zero_and_natDegree (by decide)).1
    rw [natDegree_polyOfCode_eq_log2 (by decide), natDegree_polyOfCode_eq_log2 (by decide)] at this
    revert this
    decide +kernel
  rw [minimalPeriod_shift_add_of_isCoprime hcop, minimalPeriod_u₁, minimalPeriod_period4]
  rfl

/-! ### Ultimate periodicity, preperiodic sums, and Hankel vanishing -/

/-- The purely periodic sequence `1, 1, 0, 1, 1, 0, …` of period `3` has minimal polynomial
`X ^ 2 + X + 1` (code `7 = 0b111`). -/
def certPeriod3 : PeriodicMinpolyCert := ⟨3, 3, 0b111, [2, 3]⟩

theorem certPeriod3_check : certPeriod3.check = true := by decide +kernel

theorem minpoly_period3 : minpoly (periodicSeq 3 3) = polyOfCode 0b111 :=
  certPeriod3.minpoly_eq certPeriod3_check

theorem linearComplexity_period3 : linearComplexity (periodicSeq 3 3) = 2 :=
  (certPeriod3.linearComplexity_eq certPeriod3_check).trans (by decide +kernel)

theorem leastPeriod_period3 : leastPeriod (periodicSeq 3 3) = 3 := by
  have h3 : leastPeriod (periodicSeq 3 3) ∣ 3 :=
    leastPeriod_dvd_iff.2 ⟨0, fun n _ => periodicSeq_periodic 3 3 n⟩
  rcases (Nat.dvd_prime (by decide)).1 h3 with h1 | h1
  · obtain ⟨n₀, hn₀⟩ := leastPeriod_dvd_iff.1 h1.dvd
    have h0 := hn₀ (3 * n₀) (by omega)
    have h1' := hn₀ (3 * n₀ + 1) (by omega)
    have heq : periodicSeq 3 3 0 = periodicSeq 3 3 2 := by
      have hm0 : 3 * n₀ % 3 = 0 := by omega
      have hm1 : (3 * n₀ + 1) % 3 = 1 := by omega
      have hm2 : (3 * n₀ + 1 + 1) % 3 = 2 := by omega
      simp only [periodicSeq, hm0, hm1, hm2] at h0 h1' ⊢
      exact h0.symm.trans h1'.symm
    revert heq
    decide +kernel
  · exact h1

/-- **Preperiodic impulse witness** (Lidl–Niederreiter Theorem 8.51, pp. 422–423, at `r = 1`,
and forward direction of Theorem 8.75, pp. 438–439, at every `r > 1`): `impulse = (1, 0, 0, …)`
has minimal polynomial `X`, pure minimal period `0`, ultimate `leastPeriod = 1`, `preperiod = 1`,
invertible `1 × 1` Hankel matrix, and singular `r × r` Hankel matrix for every `r > 1`. -/
theorem impulse_ultimate_period_and_hankel :
    leastPeriod impulse = 1 ∧ preperiod impulse = 1 ∧
      Function.minimalPeriod shift impulse = 0 ∧
      (hankel impulse 1).det ≠ 0 ∧ ∀ r > 1, (hankel impulse r).det = 0 := by
  have hX : minpoly impulse = X := impulse_window.1
  have hL : linearComplexity impulse = 1 := impulse_window.2.1
  have hne : minpoly impulse ≠ 0 := by
    rw [hX]
    exact X_ne_zero
  refine ⟨?_, ?_, ?_, ?_, fun r hr => det_hankel_eq_zero hne (by omega)⟩
  · rw [leastPeriod_eq_polyOrder, hX]
    exact Nat.dvd_one.1 (polyOrder_dvd_iff.2 ⟨1, by simp⟩)
  · rw [preperiod_eq_trailingDegree, hX, trailingDegree_X]
  · exact Nat.eq_zero_of_not_pos (mt minimalPeriod_shift_pos_iff.1 (by simp [hX]))
  · exact hL ▸ det_hankel_ne_zero hne

/-- `minpoly impulse = X` is coprime to `minpoly (periodicSeq 3 3) = X ^ 2 + X + 1`. -/
private theorem isCoprime_minpoly_impulse_period3 :
    IsCoprime (minpoly impulse) (minpoly (periodicSeq 3 3)) := by
  rw [impulse_window.1, minpoly_period3, irreducible_X.coprime_iff_not_dvd, X_dvd_iff,
    coeff_polyOfCode]
  decide

/-- **Preperiodic sum witness for Lidl–Niederreiter Theorems 8.44, 8.51, 8.59, and 8.75**
(nonsingular `3 × 3` Hankel matrix at `r = L = 3` by Theorem 8.51, pp. 422–423; singular `4 × 4`
Hankel matrix at `r = 4 > L` by the forward direction of Theorem 8.75, pp. 438–439):
adding `impulse = (1, 0, 0, …)` (minimal polynomial `X`, ultimate period `1`, pure period `0`)
to `periodicSeq 3 3 = (1, 1, 0, …)` (minimal polynomial `X ^ 2 + X + 1`, period `3`) yields
ultimate `leastPeriod = lcm 1 3 = 3` and `preperiod = 1` (whereas pure periodicity collapses to
`0`), with linear complexity `3`, `(hankel _ 3).det ≠ 0`, and `(hankel _ 4).det = 0`. -/
theorem preperiodic_sum_period3 :
    leastPeriod (impulse + periodicSeq 3 3) = 3 ∧
      preperiod (impulse + periodicSeq 3 3) = 1 ∧
      Function.minimalPeriod shift (impulse + periodicSeq 3 3) = 0 ∧
      linearComplexity (impulse + periodicSeq 3 3) = 3 ∧
      (hankel (impulse + periodicSeq 3 3) 3).det ≠ 0 ∧
      (hankel (impulse + periodicSeq 3 3) 4).det = 0 := by
  have hcop := isCoprime_minpoly_impulse_period3
  have hmin : minpoly (impulse + periodicSeq 3 3) = X * polyOfCode 0b111 := by
    rw [minpoly_add_of_isCoprime hcop, impulse_window.1, minpoly_period3]
  have hp0 : (polyOfCode 0b111 : (ZMod 2)[X]).coeff 0 ≠ 0 := by
    rw [coeff_polyOfCode]
    decide
  have hne : minpoly (impulse + periodicSeq 3 3) ≠ 0 := by
    rw [hmin]
    exact mul_ne_zero X_ne_zero (polyOfCode_ne_zero_and_natDegree (by decide)).1
  have hL : linearComplexity (impulse + periodicSeq 3 3) = 3 := by
    rw [linearComplexity_add_of_isCoprime hcop, impulse_window.2.1, linearComplexity_period3]
  have hdet3 : (hankel (impulse + periodicSeq 3 3) 3).det ≠ 0 := by
    have h := det_hankel_ne_zero hne
    rwa [hL] at h
  refine ⟨?_, ?_, ?_, hL, hdet3, det_hankel_eq_zero hne (by omega)⟩
  · rw [leastPeriod_add_of_isCoprime hcop, impulse_ultimate_period_and_hankel.1,
      leastPeriod_period3]
    rfl
  · rw [preperiod_eq_trailingDegree, hmin, trailingDegree_mul, trailingDegree_X,
      trailingDegree_eq_natTrailingDegree (polyOfCode_ne_zero_and_natDegree (by decide)).1,
      natTrailingDegree_eq_zero.2 (Or.inr hp0), Nat.cast_zero, add_zero]
  · exact Nat.eq_zero_of_not_pos (mt minimalPeriod_shift_pos_iff.1 (by simp [hmin]))

/-- **Three-summand preperiodic witness for `leastPeriod_sum_of_pairwise_isCoprime`**:
`impulse` (period `1`, `minpoly = X`), `periodicSeq 3 3` (period `3`, `minpoly = X ^ 2 + X + 1`),
and `periodicSeq 4 1` (period `4`, `minpoly = X ^ 4 + 1 = (X + 1) ^ 4`) have pairwise coprime
minimal polynomials, so their sum has ultimate `leastPeriod = lcm(1, 3, 4) = 12`. -/
theorem preperiodic_sum3_period12 :
    leastPeriod (∑ i : Fin 3, ![impulse, periodicSeq 3 3, periodicSeq 4 1] i) = 12 := by
  have hirr3 : Irreducible (polyOfCode 0b111) := (isIrreducibleCode_iff _).1 (by decide +kernel)
  have hcop02 : IsCoprime (minpoly impulse) (minpoly (periodicSeq 4 1)) := by
    rw [impulse_window.1, minpoly_period4, irreducible_X.coprime_iff_not_dvd, X_dvd_iff,
      coeff_polyOfCode]
    decide
  have hcop12 : IsCoprime (minpoly (periodicSeq 3 3)) (minpoly (periodicSeq 4 1)) := by
    rw [minpoly_period3, hirr3.coprime_iff_not_dvd]
    intro hdvd
    have hper4 : Function.Periodic (periodicSeq 3 3) 4 := periodic_iff_aeval_shift.2
      (minpoly_dvd_iff.1 ((minpoly_period3 ▸ hdvd).trans
        (minpoly_dvd_X_pow_sub_one (periodicSeq_periodic 4 1))))
    have h1 := hper4 1
    revert h1
    decide +kernel
  have hpair : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise fun i j =>
      IsCoprime (minpoly (![impulse, periodicSeq 3 3, periodicSeq 4 1] i))
        (minpoly (![impulse, periodicSeq 3 3, periodicSeq 4 1] j)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [isCoprime_minpoly_impulse_period3,
      isCoprime_minpoly_impulse_period3.symm, hcop02.symm, hcop12.symm]
  have hlp4 : leastPeriod (periodicSeq 4 1) = 4 := by
    have hp4 : (minpoly (periodicSeq 4 1)).coeff 0 ≠ 0 := by
      rw [minpoly_period4, coeff_polyOfCode]
      decide
    rw [← minimalPeriod_shift_eq_leastPeriod hp4, minimalPeriod_period4]
  rw [leastPeriod_sum_of_pairwise_isCoprime Finset.univ _ hpair]
  have hlcm : (Finset.univ : Finset (Fin 3)).lcm
      (fun i => leastPeriod (![impulse, periodicSeq 3 3, periodicSeq 4 1] i)) =
      Nat.lcm (leastPeriod impulse)
        (Nat.lcm (leastPeriod (periodicSeq 3 3)) (leastPeriod (periodicSeq 4 1))) := by
    change Finset.lcm ({0, 1, 2} : Finset (Fin 3)) _ = _
    simp only [Finset.lcm_insert, Finset.lcm_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, normalize_eq]
    rfl
  rw [hlcm, impulse_ultimate_period_and_hankel.1, leastPeriod_period3, hlp4]
  decide

/-- **Infinite-field boundary witness**: over `ℚ`, `u n = 2 ^ n` has nonzero minimal polynomial
`X - 2` (trailing degree `0`), yet is not ultimately periodic (`leastPeriod u = 0` and
`preperiod u = ⊤`, distinct from purely periodic `preperiod = 0`). -/
example : let u : ℕ → ℚ := fun n => (2 : ℚ) ^ n
    minpoly u = X - C 2 ∧ leastPeriod u = 0 ∧ preperiod u = ⊤ := by
  intro u
  have hann : aeval shift (X - C (2 : ℚ)) u = 0 := funext fun n => by
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ← pow_one shift, shift_pow_apply, Pi.zero_apply, sub_eq_zero]
    exact pow_succ' (2 : ℚ) n
  have hne : u ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [u] at this
  have hmin : minpoly u = X - C 2 :=
    minpoly_eq_of_irreducible (irreducible_X_sub_C 2) (monic_X_sub_C 2) hann hne
  have hnot : ¬ ∃ r > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, u (n + r) = u n := by
    rintro ⟨r, hr, n₀, hper⟩
    have h := hper n₀ le_rfl
    have hpow : (2 : ℚ) ^ n₀ * (2 : ℚ) ^ r = (2 : ℚ) ^ n₀ * 1 := by
      simpa [u, pow_add] using h
    have hr1 : (2 : ℚ) ^ r = 1 := mul_left_cancel₀ (pow_ne_zero n₀ (by norm_num)) hpow
    have hgt : (1 : ℚ) < (2 : ℚ) ^ r := one_lt_pow₀ (by norm_num) hr.ne'
    linarith
  refine ⟨hmin, Nat.eq_zero_of_not_pos (mt leastPeriod_pos_iff.1 hnot), ?_⟩
  by_contra htop
  obtain ⟨m, hm⟩ : ∃ m : ℕ, preperiod u = m := ⟨(preperiod u).toNat, (ENat.natCast_toNat htop).symm⟩
  obtain ⟨r, hr, hper⟩ := preperiod_le_iff.1 (le_of_eq hm)
  exact hnot ⟨r, hr, m, hper⟩

end CslibFrontierTests.LinearComplexity
