/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BerlekampMassey
public import Mathlib.Algebra.Polynomial.FieldDivision
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes

/-!
# Polynomial recurrences and Berlekamp–Massey synthesis

For a polynomial `b` and a prefix length `N`, the normalized solutions of
`σ b ≡ ω (mod X ^ N)` are the recurrences of [Roth2006], §6.7.1, p. 197.
The least order agrees with the shortest LFSR length on the coefficients of `b`.
Roth's algorithm has a different initial comparison polynomial from
`berlekampMasseyLFSR`. On input with nonzero constant term it leaves `σ = 1`
at the first update, so the connection polynomials can differ before uniqueness holds.
The noncomputable polynomial operations model field arithmetic. The equality test used
in the update is explicit as `DecidableEq F`, which exists classically for every field.

## Main results

* `RecurrencePair.IsMinimal.isCoprime` and `RecurrencePair.IsMinimal.lt_order_of_ne`
  give coprimality and uniqueness through half the prefix length.
* `RecurrencePair.minimum_order_lower_bound` gives the initial order, monotonicity and the
  lower bound when any minimizer fails to extend.
* `RecurrencePair.IsMinimal.order_eq_length` identifies minimum order with LFSR length.
* `RecurrencePair.run_isMinimal` and `RecurrencePair.run_order_succ` give optimality and
  the exact order change for the polynomial algorithm.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §6.7, pp. 197–204][Roth2006]
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

/-- A candidate recurrence, with connection and evaluator polynomials in ascending order. -/
@[ext] structure RecurrencePair (F : Type*) [Field F] where
  /-- The connection polynomial. -/
  σ : F[X]
  /-- The evaluator polynomial. -/
  ω : F[X]

namespace RecurrencePair

variable {F : Type*} [Field F] {P Q : RecurrencePair F} {b : F[X]} {n : ℕ}

/-- Roth's recurrence order. Using `X * ω` gives the zero evaluator a contribution of zero. -/
@[expose] noncomputable def order (P : RecurrencePair F) : ℕ :=
  max P.σ.natDegree (X * P.ω).natDegree

/-- An `n`-recurrence of `b`, as in [Roth2006], §6.7.1, p. 197. -/
@[expose] def IsRecurrence (P : RecurrencePair F) (b : F[X]) (n : ℕ) : Prop :=
  P.σ.coeff 0 = 1 ∧ X ^ n ∣ P.σ * b - P.ω

/-- An `n`-recurrence of least order among all `n`-recurrences of the same polynomial. -/
@[expose] def IsMinimal (P : RecurrencePair F) (b : F[X]) (n : ℕ) : Prop :=
  P.IsRecurrence b n ∧ ∀ Q, IsRecurrence Q b n → P.order ≤ Q.order

private theorem coeff_ω_eq_zero (h : P.order ≤ n) : P.ω.coeff n = 0 := by
  rw [← coeff_X_mul]
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ((max_le_iff.mp h).2))

private noncomputable def IsRecurrence.register (h : P.IsRecurrence b n) : LFSRConfig F :=
  ⟨P.order, P.σ.coeff, h.1, fun _ hj =>
    coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt hj)⟩

private theorem IsRecurrence.discrepancy (h : P.IsRecurrence b n) {m : ℕ} (hm : P.order ≤ m) :
    lfsrDiscrepancy h.register b.coeff m = (P.σ * b).coeff m := by
  rw [lfsrDiscrepancy_eq_sum_of_le _ _ _ m hm, poly_coeff_mul_eq_sum_range]
  rfl

private theorem IsRecurrence.generates (h : P.IsRecurrence b n) :
    GeneratesSeqPrefix h.register b.coeff n := by
  intro m hm hmn
  rw [h.discrepancy hm]
  simpa only [coeff_sub, coeff_ω_eq_zero (P := P) hm, sub_zero] using
    X_pow_dvd_iff.mp h.2 m hmn

/-- [Roth2006], Lemma 6.7, pp. 199–200. The minimum order starts at zero and never
decreases. If any minimizing pair fails to extend, the stronger lower bound holds
for every next recurrence, hence in particular for a minimizing one. -/
theorem minimum_order_lower_bound (b : F[X]) :
    (∀ P : RecurrencePair F, P.IsMinimal b 0 → P.order = 0) ∧
    ∀ (n : ℕ) (P Q : RecurrencePair F), P.IsMinimal b n → Q.IsRecurrence b (n + 1) →
      P.order ≤ Q.order ∧
      (¬ P.IsRecurrence b (n + 1) → max P.order (n + 1 - P.order) ≤ Q.order) := by
  constructor
  · intro P hp
    have h := hp.2 ⟨1, 0⟩ (by simp [IsRecurrence])
    simpa [order] using h
  intro n P Q hp hq
  have hle := hp.2 Q ⟨hq.1, (pow_dvd_pow X (Nat.le_succ n)).trans hq.2⟩
  refine ⟨hle, fun hfail => max_le hle ?_⟩
  by_cases ho : P.order ≤ n
  · refine massey_length_lower_bound _ _ _ _ ho hp.1.generates ?_ hq.generates
    rw [hp.1.discrepancy ho]
    intro hd
    refine hfail ⟨hp.1.1, X_pow_dvd_iff.mpr fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact X_pow_dvd_iff.mp hp.1.2 i hi
    rw [coeff_sub, hd, coeff_ω_eq_zero ho, sub_zero]
  omega

/-- [Roth2006], Proposition 6.6(i), p. 197. Every least-order recurrence is coprime,
expressing the monic gcd condition over an arbitrary field. -/
theorem IsMinimal.isCoprime (h : P.IsMinimal b n) : IsCoprime P.σ P.ω := by
  have hσ : P.σ ≠ 0 := fun e => by simpa [e] using h.1.1
  refine isCoprime_of_dvd _ _ (fun e => hσ e.1) ?_
  rintro g hnu hg ⟨a, ha⟩ ⟨c, hc⟩
  have h0 := h.1.1
  rw [ha, mul_coeff_zero] at h0
  have hX : IsCoprime X g := irreducible_X.coprime_iff_not_dvd.mpr fun hd => by
    simp [X_dvd_iff.mp hd] at h0
  have hd : X ^ n ∣ g * (a * b - c) := by
    rw [mul_sub, ← mul_assoc, ← ha, ← hc]
    exact h.1.2
  let Q : RecurrencePair F := ⟨C (g.coeff 0) * a, C (g.coeff 0) * c⟩
  have hQ : Q.IsRecurrence b n := by
    refine ⟨by simpa [Q, coeff_C_mul] using h0, ?_⟩
    dsimp only [Q]
    rw [mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right (hX.pow_left.dvd_of_dvd_mul_left hd) _
  have hle := h.2 Q hQ
  have hgpos : 0 < g.natDegree := by
    by_contra! hz
    apply hnu
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg, Nat.eq_zero_of_le_zero hz, Nat.cast_zero]
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ hσ)
  have hlt : Q.order < P.order := by
    unfold order
    dsimp only [Q]
    rw [ha, hc, mul_left_comm X, mul_left_comm X g, natDegree_mul hg ha0]
    refine max_lt ((natDegree_C_mul_le _ _).trans_lt (by omega))
      ((natDegree_C_mul_le _ _).trans_lt ?_)
    by_cases hz : X * c = 0
    · rw [hz, natDegree_zero]
      omega
    rw [natDegree_mul hg hz]
    omega
  exact hlt.not_ge hle

/-- The current recurrence and the shifted, normalized comparison pair of Figure 6.5. -/
structure State (F : Type*) [Field F] where
  /-- The current pair `(σᵢ, ωᵢ)`. -/
  current : RecurrencePair F
  /-- The saved pair multiplied by `X ^ (i - μ) / δ_μ`. -/
  backup : RecurrencePair F

/-- Multiplication of both polynomials by `X * C c`. -/
@[expose] noncomputable def shift (P : RecurrencePair F) (c : F) : RecurrencePair F :=
  ⟨X * (C c * P.σ), X * (C c * P.ω)⟩

/-- Cancel the discrepancy with the normalized comparison pair. -/
@[expose] noncomputable def update (P Q : RecurrencePair F) (d : F) : RecurrencePair F :=
  ⟨P.σ - C d * Q.σ, P.ω - C d * Q.ω⟩

/-- [Roth2006], Figure 6.5, p. 200. Storing the comparison pair already shifted and
scaled turns the initial Laurent term `−X⁻¹` into `−1`. The conditional replaces the
comparison pair precisely when the algorithm sets `μ ← i`. -/
@[expose] noncomputable def run [DecidableEq F] (b : F[X]) : ℕ → State F
  | 0 => ⟨⟨1, 0⟩, ⟨0, -1⟩⟩
  | i + 1 =>
    let st := run b i
    let d := (st.current.σ * b).coeff i
    ⟨st.current.update st.backup d,
      if d ≠ 0 ∧ 2 * st.current.order ≤ i then st.current.shift d⁻¹
      else st.backup.shift 1⟩

private theorem order_shift_le (P : RecurrencePair F) (c : F) :
    (P.shift c).order ≤ P.order + 1 := by
  unfold order shift
  dsimp only
  rw [mul_left_comm X (C c) P.ω]
  have h (p : F[X]) : (X * (C c * p)).natDegree ≤ 1 + p.natDegree := by
    compute_degree!
  exact max_le (le_trans (h _) (by omega)) (le_trans (h _) (by omega))

private theorem order_update_le (P Q : RecurrencePair F) (d : F) :
    (P.update Q d).order ≤ max P.order Q.order := by
  unfold order update
  dsimp only
  rw [mul_sub, mul_left_comm X (C d)]
  have h (p q : F[X]) :
      (p - C d * q).natDegree ≤ max p.natDegree q.natDegree := by
    compute_degree!
  exact max_le ((h _ _).trans (by omega)) ((h _ _).trans (by omega))

private def IsBackup (Q : RecurrencePair F) (b : F[X]) (n : ℕ) : Prop :=
  Q.σ.coeff 0 = 0 ∧ X ^ n ∣ Q.σ * b - Q.ω ∧ (Q.σ * b - Q.ω).coeff n = 1

private theorem shift_isBackup {c : F} (hd : X ^ n ∣ P.σ * b - P.ω)
    (hc : c * (P.σ * b - P.ω).coeff n = 1) : (P.shift c).IsBackup b (n + 1) := by
  unfold IsBackup shift
  dsimp only
  rw [coeff_X_mul_zero, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, coeff_X_mul,
    coeff_C_mul, pow_succ']
  exact ⟨rfl, mul_dvd_mul_left X (dvd_mul_of_dvd_right hd _), hc⟩

private theorem IsRecurrence.update (h : P.IsRecurrence b n) (ho : P.order ≤ n)
    (hq : Q.IsBackup b n) :
    (P.update Q ((P.σ * b).coeff n)).IsRecurrence b (n + 1) := by
  let d := (P.σ * b).coeff n
  refine ⟨by simp [RecurrencePair.update, h.1, hq.1], ?_⟩
  change X ^ (n + 1) ∣ (P.σ - C d * Q.σ) * b - (P.ω - C d * Q.ω)
  rw [sub_mul, mul_assoc, sub_sub_sub_comm, ← mul_sub, X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, coeff_C_mul]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · rw [X_pow_dvd_iff.mp h.2 i hi, X_pow_dvd_iff.mp hq.2.1 i hi, mul_zero, sub_zero]
  rw [hq.2.2, mul_one, coeff_sub, coeff_ω_eq_zero ho, sub_zero, sub_self]

variable [DecidableEq F]

private theorem order_update_eq (hp : P.IsRecurrence b n)
    (he : P.order = (berlekampMasseyLFSR b.coeff n).len) (hq : Q.IsBackup b n)
    (hbound : P.order + Q.order ≤ n + 1) :
    let d := (P.σ * b).coeff n
    (P.update Q d).order = (berlekampMasseyLFSR b.coeff (n + 1)).len ∧
      (P.update Q d).order =
        if d = 0 then P.order else max P.order (n + 1 - P.order) := by
  have ho : P.order ≤ n := he.le.trans (berlekampMasseyLFSR_generates_and_minimal _ _).1
  have hu := hp.update ho hq
  obtain ⟨_, hg, hm⟩ := berlekampMasseyLFSR_generates_and_minimal b.coeff (n + 1)
  have hlo : (berlekampMasseyLFSR b.coeff (n + 1)).len ≤
      (P.update Q ((P.σ * b).coeff n)).order := hm _ hu.generates
  have hmono : P.order ≤ (berlekampMasseyLFSR b.coeff (n + 1)).len := by
    rw [he, bmStep_len_eq]
    split <;> omega
  dsimp only
  split
  next hd =>
    have heq : P.update Q ((P.σ * b).coeff n) = P := by simp [update, hd]
    rw [heq] at hlo ⊢
    exact ⟨le_antisymm hmono hlo, rfl⟩
  next hd =>
    have hl : n + 1 - P.order ≤ (berlekampMasseyLFSR b.coeff (n + 1)).len :=
      massey_length_lower_bound _ _ _ _ ho hp.generates (by rwa [hp.discrepancy ho]) hg
    have := order_update_le P Q ((P.σ * b).coeff n)
    constructor <;> omega

private theorem run_invariant (b : F[X]) (n : ℕ) :
    let st := run b n
    st.current.IsRecurrence b n ∧
    st.current.order = (berlekampMasseyLFSR b.coeff n).len ∧
    st.backup.IsBackup b n ∧ st.current.order + st.backup.order ≤ n + 1 := by
  induction n with
  | zero =>
    simp [run, IsRecurrence, IsBackup, order, berlekampMasseyLFSR, berlekampMasseyRun,
      bmInitState]
  | succ n ih =>
    obtain ⟨hp, he, hq, hbound⟩ := ih
    have ho := he.le.trans (berlekampMasseyLFSR_generates_and_minimal _ _).1
    obtain ⟨he', hu⟩ := order_update_eq hp he hq hbound
    rw [run]
    dsimp only
    refine ⟨hp.update ho hq, he', ?_⟩
    split
    next h =>
      refine ⟨shift_isBackup hp.2 ?_, ?_⟩
      · rw [coeff_sub, coeff_ω_eq_zero ho, sub_zero, inv_mul_cancel₀ h.1]
      · have := order_shift_le (run b n).current (((run b n).current.σ * b).coeff n)⁻¹
        rw [ite_eq_right h.1] at hu
        omega
    next h =>
      refine ⟨shift_isBackup hq.2.1 (by rw [one_mul, hq.2.2]), ?_⟩
      have := order_shift_le (run b n).backup 1
      split at hu
      · omega
      next hd =>
        have hgt : ¬ 2 * (run b n).current.order ≤ n := fun hle => h ⟨hd, hle⟩
        omega

/-- [Roth2006], Corollary 6.11, p. 203. At every prefix length, the output of Figure 6.5
is a normalized polynomial recurrence of least order. -/
theorem run_isMinimal (b : F[X]) (n : ℕ) : (run b n).current.IsMinimal b n := by
  obtain ⟨hp, he, _⟩ := run_invariant b n
  exact ⟨hp, fun Q hq =>
    he.le.trans ((berlekampMasseyLFSR_generates_and_minimal _ _).2.2 _ hq.generates)⟩

/-- The least recurrence order is the shortest register length for the first `n`
coefficients, even when the two algorithms select different minimizers. -/
theorem IsMinimal.order_eq_length (h : P.IsMinimal b n) :
    P.order = (berlekampMasseyLFSR b.coeff n).len := by
  obtain ⟨hp, he, _⟩ := run_invariant b n
  exact le_antisymm ((h.2 _ hp).trans he.le)
    ((berlekampMasseyLFSR_generates_and_minimal _ _).2.2 _ h.1.generates)

/-- [Roth2006], Proposition 6.10, p. 203. Together with `run_isMinimal`, this gives
`Uᵢ = Lᵢ` and the exact next order as a function of the discrepancy for every `i`. -/
theorem run_order_succ (b : F[X]) (i : ℕ) :
    let P := (run b i).current
    (run b (i + 1)).current.order =
      if (P.σ * b).coeff i = 0 then P.order else max P.order (i + 1 - P.order) := by
  obtain ⟨hp, he, hq, hbound⟩ := run_invariant b i
  rw [run]
  exact (order_update_eq hp he hq hbound).2

omit [DecidableEq F] in
/-- [Roth2006], Proposition 6.6(ii), p. 197. If twice the minimum order is at most
the prefix length, every other recurrence has strictly larger order. -/
theorem IsMinimal.lt_order_of_ne (h : P.IsMinimal b n) (hshort : 2 * P.order ≤ n)
    (hq : Q.IsRecurrence b n) (hne : Q ≠ P) : P.order < Q.order := by
  classical
  by_contra! hle
  have he := h.order_eq_length
  have heq := (le_antisymm hle (h.2 _ hq)).trans he
  have hu := (berlekampMasseyLFSR_unique_iff b.coeff n).mpr (he ▸ hshort)
  have hσ : Q.σ = P.σ := by
    ext j
    exact (hu _ heq hq.generates j).trans (hu _ he h.1.generates j).symm
  apply hne
  refine RecurrencePair.ext hσ ?_
  ext j
  by_cases hj : j < n
  · have h₁ := X_pow_dvd_iff.mp hq.2 j hj
    have h₂ := X_pow_dvd_iff.mp h.1.2 j hj
    rw [hσ, coeff_sub, sub_eq_zero] at h₁
    rw [coeff_sub, sub_eq_zero] at h₂
    exact h₁.symm.trans h₂
  rw [coeff_ω_eq_zero (P := P) (by omega), coeff_ω_eq_zero (P := Q) (by omega)]

-- The initial comparison leaves the connection polynomial unchanged at the first jump.
private example (F : Type*) [Field F] [DecidableEq F] :
    (run (1 : F[X]) 1).current = ⟨1, 1⟩ := by
  simp [run, update]

end RecurrencePair
end Cslib.Code.BerlekampMasseyBCHForney
