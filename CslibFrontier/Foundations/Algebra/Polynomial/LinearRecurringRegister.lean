/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence

/-!
# Linear feedback shift registers: the period and the known-plaintext attack

A linear recurrence of order `m`, `u (n + m) = ∑ⱼ cⱼ u (n + j)` (Mathlib's `LinearRecurrence`), is
run by a register of `m` cells that holds `m` consecutive terms; one clock of the register is
Mathlib's `LinearRecurrence.tupleSucc`. Stinson and Paterson use it as the keystream generator of a
stream cipher over `ℤ₂` [Stinson and Paterson, §2.1.7, pp. 36–37][StinsonPaterson2019].

**The period.** Over a finite nontrivial ring with `q` elements the sequence is periodic from some
point on with a period of at most `q^m − 1` (`exists_eventually_periodic_le`,
`leastPeriod_le_card_pow`): if the contents ever reach zero they stay zero, with period `1`, and
otherwise two of the first `q^m` contents are equal nonzero contents. When `c₀` is a unit the clock
is injective, so the sequence is periodic from the start (`exists_periodic_le`). This is Stinson and
Paterson's Exercise 2.20 (p. 54), that a keystream generator with a finite set of states has period
at most the number of states, applied to the `q^m − 1` nonzero contents. They also
say that with suitable coefficients every nonzero initialization vector over `ℤ₂` gives period
`2^m − 1` (p. 36).

**The attack.** Known plaintext gives the keystream. From `2m` terms, the `m` equations of the
recurrence at times `0, …, m − 1` say `H c = (u m, …, u (2m − 1))` for the Hankel matrix
`H = (u (i + j))ᵢⱼ` (`hankel`), so when `H` is invertible the coefficients are
`H⁻¹ (u m, …, u (2m − 1))` [Stinson and Paterson, §2.2.5, pp. 49–50][StinsonPaterson2019]. `H` is
invertible exactly when no recurrence of smaller order makes the sequence (`isUnit_det_hankel_iff`):
the Hankel facts `Cslib.LinearRecurringSeq.det_hankel_ne_zero` and
`Cslib.LinearRecurringSeq.det_hankel_eq_zero`, read for recurrences. Stinson and Paterson say that
`H` is invertible whenever `m` is the degree of the recurrence that made the keystream, with
`c₀ = 1` (pp. 36 and 50, and Exercise 2.27, p. 57). That needs `m` to be least:
`not_isUnit_det_hankel_example` is a counterexample over `ℤ₂` with `c₀ = 1` and a nonzero
initialization vector. Parts (a)–(c) of the exercise do prove the other direction, that a
singular `H` gives a recurrence of smaller degree.

## Main definitions

* `stateAt`: the contents of the register at time `n`.

## Main results

* `tupleSucc_stateAt`, `stateAt_eq_iterate`: one clock moves the contents on by one place.
* `tupleSucc_injective`: when `c₀` is a unit, a clock is injective.
* `exists_eventually_periodic_le`, `leastPeriod_le_card_pow`: the eventual period is at most
  `q^m − 1`.
* `exists_periodic_le`: when `c₀` is a unit, the sequence is periodic from the start.
* `hankel_mulVec`, `coeffs_eq_of_isUnit`: the known-plaintext attack, over a field.
* `linearComplexity_le_order`, `exists_isSolution_order_eq_linearComplexity`: the least order of a
  recurrence that makes a sequence is its linear complexity.
* `isUnit_det_hankel_iff`, `coeffs_eq_of_minimal`: the attack works exactly when the order is
  least.
* `not_isUnit_det_hankel_example`: it can fail when it is not.

## References

* [D. R. Stinson, M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  §2.1.7 and §2.2.5.
-/

public section

namespace Cslib.LinearRecurringSeq

open LinearRecurrence Matrix Polynomial

variable {R : Type*} [CommRing R]

/-- The contents of a register of `d` cells that holds the sequence `u` at time `n`: the terms
`u n, …, u (n + d − 1)`. -/
@[expose] def stateAt (d : ℕ) (u : ℕ → R) (n : ℕ) : Fin d → R := fun j => u (n + j)

variable (E : LinearRecurrence R) {u : ℕ → R}

/-- One clock of the register moves a solution's contents on by one place. -/
theorem tupleSucc_stateAt (hu : E.IsSolution u) (n : ℕ) :
    E.tupleSucc (stateAt E.order u n) = stateAt E.order u (n + 1) := by
  funext j
  simp only [tupleSucc, LinearMap.coe_mk, AddHom.coe_mk, stateAt]
  split_ifs with h
  · congr 1; omega
  · have : n + 1 + j = n + E.order := by omega
    rw [this, hu n]

/-- The contents at time `n` are `n` clocks from the initial contents. -/
theorem stateAt_eq_iterate (hu : E.IsSolution u) (n : ℕ) :
    stateAt E.order u n = E.tupleSucc^[n] (stateAt E.order u 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, tupleSucc_stateAt E hu]

/-- When `c₀` is a unit, a clock of the register is injective. -/
theorem tupleSucc_injective (h0 : 0 < E.order) (hc : IsUnit (E.coeffs ⟨0, h0⟩)) :
    Function.Injective E.tupleSucc := by
  refine (injective_iff_map_eq_zero E.tupleSucc).2 fun X hX => ?_
  have hs : ∀ k : ℕ, (hk : k + 1 < E.order) → X ⟨k + 1, hk⟩ = 0 := by
    intro k hk
    have := congrFun hX ⟨k, by omega⟩
    simpa [tupleSucc, hk] using this
  have hpos : ∀ i : Fin E.order, (i : ℕ) ≠ 0 → X i = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have := hs k (by omega)
    rwa [show (⟨k + 1, _⟩ : Fin E.order) = i from Fin.ext hk.symm] at this
  have hlast := congrFun hX ⟨E.order - 1, by omega⟩
  simp only [tupleSucc, LinearMap.coe_mk, AddHom.coe_mk, show ¬(E.order - 1 + 1 < E.order) by omega,
    ↓reduceDIte, Pi.zero_apply] at hlast
  rw [Finset.sum_eq_single ⟨0, h0⟩ (fun i _ hi => by
      rw [hpos i fun h => hi (Fin.ext h), mul_zero]) (by simp)] at hlast
  have h0X : X ⟨0, h0⟩ = 0 := (hc.mul_right_eq_zero).1 hlast
  funext i
  by_cases hi : (i : ℕ) = 0
  · rw [show i = ⟨0, h0⟩ from Fin.ext hi, h0X]; rfl
  · exact hpos i hi

/-- Once the register holds zero, it holds zero ever after. -/
private theorem stateAt_add_eq_zero (hu : E.IsSolution u) {n : ℕ}
    (hn : stateAt E.order u n = 0) (k : ℕ) : stateAt E.order u (n + k) = 0 := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [← Nat.add_assoc, ← tupleSucc_stateAt E hu, ih, map_zero]

private theorem one_le_card_pow_sub_one [Fintype R] [Nontrivial R] (h0 : 0 < E.order) :
    1 ≤ Fintype.card R ^ E.order - 1 := by
  have := Nat.one_lt_pow h0.ne' (Fintype.one_lt_card (α := R))
  omega

/-- **The period of an LFSR.** Over a finite nontrivial ring with `q` elements, if `c₀` is a unit,
the keystream is periodic from the start with a period of at most `q^m − 1`. From zero contents
the keystream is zero, with period `1`. -/
theorem exists_periodic_le [Fintype R] [Nontrivial R] (h0 : 0 < E.order)
    (hc : IsUnit (E.coeffs ⟨0, h0⟩)) (hu : E.IsSolution u) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card R ^ E.order - 1 ∧ Function.Periodic u d := by
  classical
  by_cases hinit : stateAt E.order u 0 = 0
  · refine ⟨1, one_pos, one_le_card_pow_sub_one E h0, fun n => ?_⟩
    have h : ∀ k, u k = 0 := fun k => by
      simpa [stateAt] using congrFun (stateAt_add_eq_zero E hu hinit k) ⟨0, h0⟩
    rw [h, h]
  have hinj := tupleSucc_injective E h0 hc
  -- the contents are never zero
  have hne : ∀ n, stateAt E.order u n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      rw [← tupleSucc_stateAt E hu]
      exact fun h => ih (hinj (h.trans (map_zero E.tupleSucc).symm))
  set N := Fintype.card R ^ E.order - 1
  have hcard : Fintype.card {x : Fin E.order → R // x ≠ 0} = N := by
    rw [Fintype.card_subtype_compl (fun x : Fin E.order → R => x = 0), Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin]
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => (⟨stateAt E.order u k, hne k⟩ : {x : Fin E.order → R // x ≠ 0}))
    (by simp_all)
  simp only [Subtype.mk.injEq] at he
  -- from `s i = s j` with `i < j`, the contents return after `j − i` clocks
  have key : ∀ a b : Fin (N + 1), a < b → stateAt E.order u a = stateAt E.order u b →
      ∃ d, 0 < d ∧ d ≤ N ∧ Function.Periodic u d := by
    intro a b hab he
    refine ⟨b - a, by omega, by omega, fun n => ?_⟩
    have h1 : stateAt E.order u 0 = stateAt E.order u (b - a) := by
      rw [stateAt_eq_iterate E hu a, stateAt_eq_iterate E hu b,
        show (b : ℕ) = a + (b - a) by omega, Function.iterate_add_apply] at he
      rw [stateAt_eq_iterate E hu (b - a)]
      exact (Function.Injective.iterate hinj a) he
    have h2 : stateAt E.order u (n + (b - a)) = stateAt E.order u n := by
      rw [stateAt_eq_iterate E hu, stateAt_eq_iterate E hu n, Function.iterate_add_apply,
        ← stateAt_eq_iterate E hu (b - a), ← h1]
    simpa [stateAt] using congrFun h2 ⟨0, h0⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

/-- **The eventual period of an LFSR.** Over a finite nontrivial ring with `q` elements the
keystream is periodic from some point on with a period of at most `q^m − 1`, whatever `c₀` and the
initialization vector. If the contents ever reach zero the keystream is zero from then on, with
period `1`; otherwise two of the first `q^m` contents are equal nonzero contents. -/
theorem exists_eventually_periodic_le [Fintype R] [Nontrivial R] (h0 : 0 < E.order)
    (hu : E.IsSolution u) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card R ^ E.order - 1 ∧ ∃ n₀, ∀ n ≥ n₀, u (n + d) = u n := by
  classical
  by_cases hz : ∃ n₀, stateAt E.order u n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hz
    have h : ∀ n ≥ n₀, u n = 0 := fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      simpa [stateAt] using congrFun (stateAt_add_eq_zero E hu hn₀ k) ⟨0, h0⟩
    exact ⟨1, one_pos, one_le_card_pow_sub_one E h0, n₀, fun n hn => by
      rw [h n hn, h (n + 1) (by omega)]⟩
  push Not at hz
  set N := Fintype.card R ^ E.order - 1
  have hcard : Fintype.card {x : Fin E.order → R // x ≠ 0} = N := by
    rw [Fintype.card_subtype_compl (fun x : Fin E.order → R => x = 0), Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin]
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => (⟨stateAt E.order u k, hz k⟩ : {x : Fin E.order → R // x ≠ 0}))
    (by simp_all)
  simp only [Subtype.mk.injEq] at he
  have key : ∀ a b : Fin (N + 1), a < b → stateAt E.order u a = stateAt E.order u b →
      ∃ d, 0 < d ∧ d ≤ N ∧ ∃ n₀, ∀ n ≥ n₀, u (n + d) = u n := by
    intro a b hab he
    refine ⟨b - a, by omega, by omega, a, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hc : ∀ c : ℕ, stateAt E.order u (t + c) = E.tupleSucc^[t] (stateAt E.order u c) :=
      fun c => by rw [stateAt_eq_iterate E hu, stateAt_eq_iterate E hu c,
        Function.iterate_add_apply]
    have h2 : stateAt E.order u (a + t + (b - a)) = stateAt E.order u (a + t) := by
      rw [show (a : ℕ) + t + (b - a) = t + b by omega, show (a : ℕ) + t = t + a by omega, hc, hc,
        he]
    simpa [stateAt] using congrFun h2 ⟨0, h0⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

/-- **The period of an LFSR**, with frontier's `leastPeriod`, the eventual period: over a finite
nontrivial ring with `q` elements the keystream's least period is positive and at most
`q^m − 1`. -/
theorem leastPeriod_le_card_pow [Fintype R] [Nontrivial R] (h0 : 0 < E.order)
    (hu : E.IsSolution u) :
    0 < Cslib.LinearRecurringSeq.leastPeriod u ∧
      Cslib.LinearRecurringSeq.leastPeriod u ≤ Fintype.card R ^ E.order - 1 := by
  obtain ⟨d, hd, hle, n₀, hp⟩ := exists_eventually_periodic_le E h0 hu
  have hdvd := Cslib.LinearRecurringSeq.leastPeriod_dvd_iff.2 ⟨n₀, hp⟩
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hd, (Nat.le_of_dvd hd hdvd).trans hle⟩

variable {F : Type*} [Field F] (E : LinearRecurrence F) {u : ℕ → F}

/-- The `m` equations of the recurrence at times `0, …, m − 1`, as one matrix equation: the Hankel
matrix `H = (u (i + j))ᵢⱼ` (frontier's `hankel`) times the coefficients is
`(u m, …, u (2m − 1))`. -/
theorem hankel_mulVec (hu : E.IsSolution u) :
    hankel u E.order *ᵥ E.coeffs = fun i : Fin E.order => u (E.order + i) := by
  funext i
  simp only [hankel, mulVec, dotProduct, of_apply]
  rw [show E.order + (i : ℕ) = i + E.order from Nat.add_comm _ _, hu i]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The known-plaintext attack on an LFSR** (Stinson–Paterson, §2.2.5, p. 50): if the matrix of
the first `2m − 1` keystream terms is invertible, the coefficients are `H⁻¹ (z m, …, z (2m − 1))`.
The book writes the system with the coefficients as a row vector on the left, `z = c H`; since `H`
is symmetric this is the same system. -/
theorem coeffs_eq_of_isUnit (hu : E.IsSolution u) (hH : IsUnit (hankel u E.order).det) :
    (hankel u E.order)⁻¹ *ᵥ (fun i : Fin E.order => u (E.order + i)) = E.coeffs := by
  rw [← hankel_mulVec E hu, mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]

/-- A recurrence that a sequence satisfies has order at least the sequence's linear complexity. -/
theorem linearComplexity_le_order (hu : E.IsSolution u) : linearComplexity u ≤ E.order :=
  natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order ▸
    natDegree_le_of_dvd (minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu))
      E.charPoly_monic.ne_zero

/-- The minimal polynomial of a sequence that satisfies a recurrence is itself a recurrence the
sequence satisfies, of order its linear complexity. -/
theorem exists_isSolution_order_eq_linearComplexity (hu : E.IsSolution u) :
    ∃ E' : LinearRecurrence F, E'.IsSolution u ∧ E'.order = linearComplexity u := by
  have hne := minpoly_ne_zero E.charPoly_monic.ne_zero ((E.isSolution_iff_aeval_shift u).1 hu)
  set L := linearComplexity u with hL
  let E' : LinearRecurrence F := ⟨L, fun i => -(minpoly u).coeff i⟩
  have hdeg : E'.charPoly.natDegree = L :=
    natDegree_eq_of_degree_eq_some E'.charPoly_degree_eq_order
  have hE' : E'.charPoly = minpoly u := by
    ext n
    rcases lt_trichotomy n L with h | rfl | h
    · rw [show n = ((⟨n, h⟩ : Fin E'.order) : ℕ) from rfl, LinearRecurrence.charPoly_coeff]
      simp [E']
    · rw [← hdeg, E'.charPoly_monic.coeff_natDegree, hdeg, hL, linearComplexity,
        (monic_minpoly hne).coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ h), coeff_eq_zero_of_natDegree_lt h]
  exact ⟨E', (E'.isSolution_iff_aeval_shift u).2 (hE' ▸ aeval_minpoly u), rfl⟩

/-- **When the attack works** (the corrected Stinson–Paterson Exercise 2.27). Over a field, for a
keystream made by a recurrence of degree `m`, the matrix `H` of its first `2m − 1` terms is
invertible exactly when the keystream satisfies no linear recurrence of degree less than `m`. This
is frontier's `det_hankel_ne_zero` and `det_hankel_eq_zero`, read for recurrences. -/
theorem isUnit_det_hankel_iff (hu : E.IsSolution u) :
    IsUnit (hankel u E.order).det ↔
      ∀ E' : LinearRecurrence F, E'.IsSolution u → E.order ≤ E'.order := by
  have hne := minpoly_ne_zero E.charPoly_monic.ne_zero ((E.isSolution_iff_aeval_shift u).1 hu)
  rw [isUnit_iff_ne_zero]
  refine ⟨fun hH E' hu' => not_lt.1 fun hlt =>
    hH (det_hankel_eq_zero hne ((linearComplexity_le_order E' hu').trans_lt hlt)), fun hmin => ?_⟩
  obtain ⟨E', hu', hE'⟩ := exists_isSolution_order_eq_linearComplexity E hu
  rw [← le_antisymm (linearComplexity_le_order E hu) (hE' ▸ hmin E' hu')]
  exact det_hankel_ne_zero hne

/-- **The attack, when `m` is least.** If no recurrence of degree less than `m` makes the
keystream, `2m` of its terms give the coefficients. -/
theorem coeffs_eq_of_minimal (hu : E.IsSolution u)
    (hmin : ∀ E' : LinearRecurrence F, E'.IsSolution u → E.order ≤ E'.order) :
    (hankel u E.order)⁻¹ *ᵥ (fun i : Fin E.order => u (E.order + i)) = E.coeffs :=
  coeffs_eq_of_isUnit E hu ((isUnit_det_hankel_iff E hu).2 hmin)

/-- **Stinson–Paterson's claim needs `m` to be least.** Over `ZMod 2`, `z (i + 2) = z i`, with
`c₀ = 1` and the nonzero initialization vector `(1, 1)`, makes `1 1 1 ⋯`. That keystream also
satisfies `z (i + 1) = z i`, and its `H` is singular. -/
theorem not_isUnit_det_hankel_example :
    (⟨2, ![1, 0]⟩ : LinearRecurrence (ZMod 2)).IsSolution (fun _ => 1) ∧
      (⟨1, ![1]⟩ : LinearRecurrence (ZMod 2)).IsSolution (fun _ => 1) ∧
      stateAt 2 (fun _ => (1 : ZMod 2)) 0 ≠ 0 ∧ ¬IsUnit (hankel (fun _ => (1 : ZMod 2)) 2).det := by
  refine ⟨fun n => by simp [Fin.sum_univ_two], fun n => by simp, fun h => ?_, ?_⟩
  · have := congrFun h 0
    simp [stateAt] at this
  · simp [hankel, det_fin_two]

end Cslib.LinearRecurringSeq
