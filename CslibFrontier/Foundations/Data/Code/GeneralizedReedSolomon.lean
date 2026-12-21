/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.WeightedChecks

/-!
# Decoding generalized Reed–Solomon codes

Use the canonical parity-check matrix with arbitrary nonzero column multipliers `v`.
Multiplying symbols by these weights converts its checks to consecutive power checks
starting at zero. The error locations stay fixed, and the magnitude at position `i`
is scaled by `v i`. This reduces decoding to the existing locator and evaluator API.

The number of checks is `r = d - 1`. Euclid and the polynomial-pair Berlekamp–Massey
algorithm consume all `r` coefficients. The error word is the output of Figure 6.2.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Chapter 6, pp. 183–204][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r : ℕ} {loc v c e : Fin n → F}

variable [DecidableEq F]

/-- Roth's locator and evaluator. The evaluator uses errors scaled by the column multipliers. -/
@[expose] noncomputable def grsErrorPair (loc v e : Fin n → F) : RecurrencePair F :=
  ⟨bchErrorLocator loc e, bchErrorEvaluator loc 0 (e * v)⟩

private theorem scale_support (hv : ∀ i, v i ≠ 0) (e : Fin n → F) :
    (univ.filter fun i => (e * v) i ≠ 0) = univ.filter fun i => e i ≠ 0 := by
  ext i
  simp [hv i]

/-- The true pair is a normalized recurrence. Its locator has degree equal to the
number of errors, the evaluator has strictly lower degree, and the pair is coprime.
The zero-error pair has evaluator of degree `⊥`. -/
theorem grs_key_equation (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (e : Fin n → F) :
    let P := grsErrorPair loc v e
    P.IsRecurrence (bchSyndromePrefix loc 0 r ((c + e) * v)) r ∧
      P.σ.natDegree = cyclicWordWeight e ∧ P.ω.degree < ↑(cyclicWordWeight e) ∧
      IsCoprime P.σ P.ω := by
  have hw : cyclicWordWeight (e * v) = cyclicWordWeight e :=
    congrArg Finset.card (scale_support hv e)
  have hl : bchErrorLocator loc (e * v) = bchErrorLocator loc e := by
    rw [bchErrorLocator, scale_support hv, bchErrorLocator]
  have checks : ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
    simpa only [zero_add] using mem_parityCheckCode_grsParityCheck.mp hc
  obtain ⟨hz, hd, hg, hcop, hk, _⟩ :=
    bch_key_equation_and_forney_formula loc hn hi 0 r (e := e * v) checks
  rw [hl] at hz hd hcop hk
  rw [hw] at hd hg
  rw [← add_mul] at hk
  refine ⟨⟨hz, hk⟩, hd, ?_, hcop⟩
  dsimp only [grsErrorPair]
  rcases hg with h | h
  · rw [h, degree_zero]
    exact WithBot.bot_lt_coe _
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr h)

/-- Forney's formula with general column multipliers, including the nonvanishing
of the derivative at every error location. -/
theorem grs_forney (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) {i : Fin n} (he : e i ≠ 0) :
    let P := grsErrorPair loc v e
    let x := (loc i)⁻¹
    P.σ.derivative.eval x ≠ 0 ∧
      -loc i * P.ω.eval x / (v i * P.σ.derivative.eval x) = e i := by
  obtain ⟨hd, hf⟩ := bch_forney_formula hn hi 0 (e * v)
    (E := univ.filter fun j => e j ≠ 0) (mem_filter.mpr ⟨mem_univ i, he⟩)
  rw [Pi.mul_apply, pow_zero, inv_one, mul_one, ← div_eq_mul_inv] at hf
  refine ⟨hd, ?_⟩
  dsimp only [grsErrorPair, bchErrorEvaluator, bchErrorLocator]
  rw [scale_support hv, mul_comm (v i), ← div_div, ← hf, mul_div_cancel_right₀ _ (hv i)]

/-- The error word computed in the root search and magnitude steps of Figure 6.2. -/
@[expose] noncomputable def grsForneyErrors (loc v : Fin n → F) (P : RecurrencePair F) :
    Fin n → F := fun i =>
  let x := (loc i)⁻¹
  if P.σ.eval x = 0 then -loc i * P.ω.eval x / (v i * P.σ.derivative.eval x) else 0

/-- Scaling both polynomials preserves the root test and the quotient of evaluations. -/
theorem grsForneyErrors_scale (loc v : Fin n → F) (P : RecurrencePair F) {a : F}
    (ha : a ≠ 0) :
    grsForneyErrors loc v ⟨C a * P.σ, C a * P.ω⟩ = grsForneyErrors loc v P := by
  funext i
  simp only [grsForneyErrors, derivative_C_mul, eval_mul, eval_C, mul_eq_zero,
    ha, false_or, mul_left_comm (-loc i) a, mul_left_comm (v i) a, mul_div_mul_left _ _ ha]

/-- Forney recovery from the true pair, including error-free positions. -/
theorem grsForneyErrors_eq (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (e : Fin n → F) :
    grsForneyErrors loc v (grsErrorPair loc v e) = e := by
  funext i
  simp only [grsForneyErrors, grsErrorPair, bchErrorLocator_eval_inv_eq_zero_iff hn hi]
  split
  · next h => exact (grs_forney hn hi hv h).2
  · next h => exact (not_not.mp h).symm

/-- [Roth2006], Proposition 6.1, pp. 187–188, with the corrected (6.8). All bounded
solutions are polynomial multiples. For a nonzero locator, attaining the lower bound
on its degree is equivalent to coprimality and forces a common nonzero scalar. -/
theorem grs_key_solutions (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (he : 2 * cyclicWordWeight e ≤ r) {lam omg : F[X]}
    (hl : lam.natDegree ≤ r / 2) (hg : omg.degree < ↑((r + 1) / 2)) :
    let P := grsErrorPair loc v e
    let S := bchSyndromePrefix loc 0 r ((c + e) * v)
    (X ^ r ∣ lam * S - omg ↔ ∃ q : F[X], lam = P.σ * q ∧ omg = P.ω * q) ∧
      (X ^ r ∣ lam * S - omg → lam ≠ 0 →
        cyclicWordWeight e ≤ lam.natDegree ∧
        (lam.natDegree = cyclicWordWeight e ↔ IsCoprime lam omg) ∧
        (lam.natDegree = cyclicWordWeight e →
          ∃ a : F, a ≠ 0 ∧ lam = C a * P.σ ∧ omg = C a * P.ω)) := by
  intro P S
  obtain ⟨hp, hL, hO, hcp⟩ := grs_key_equation hn hi hv hc e
  change P.IsRecurrence S r at hp
  change P.σ.natDegree = _ at hL
  have hnz : P.σ ≠ 0 := fun hz => (zero_ne_one : (0 : F) ≠ 1) (by simpa [hz] using hp.1)
  have iff := keyEquation_iff_mul (Λ := P.σ) hcp (by omega)
    (hO.trans_le (Nat.cast_le.mpr (by omega))) hp.2 hl hg
  refine ⟨iff, fun hk hne => ?_⟩
  obtain ⟨q, rfl, rfl⟩ := iff.mp hk
  have hq : q ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul hnz hq, hL]
  have scalar (h : cyclicWordWeight e + q.natDegree = cyclicWordWeight e) :
      ∃ a : F, a ≠ 0 ∧ q = C a := by
    have eq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
    exact ⟨_, fun hz => hq (by rw [eq, hz, map_zero]), eq⟩
  refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨a, ha, eq⟩ := scalar h
    rw [eq, isCoprime_mul_unit_right ((isUnit_iff_ne_zero.mpr ha).map C)]
    exact hcp
  · have hu := h.isUnit_of_dvd' (dvd_mul_left q _) (dvd_mul_left q _)
    rw [natDegree_eq_zero_of_isUnit hu, add_zero]
  · obtain ⟨a, ha, eq⟩ := scalar h
    exact ⟨a, ha, by rw [eq, mul_comm], by rw [eq, mul_comm]⟩

/-- [Roth2006], Corollary 6.5, p. 194 and §6.7.1, pp. 198–199. For any correctable error,
the normalized Euclidean solution and Figure 6.5's final recurrence are the true
pair. The minimal order is exactly the error weight, even when it is zero. -/
theorem grs_keySolvers (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (he : 2 * cyclicWordWeight e ≤ r) :
    let P := grsErrorPair loc v e
    let S := bchSyndromePrefix loc 0 r ((c + e) * v)
    sugiyamaKeySolvePrefix r S = P ∧ (RecurrencePair.run S r).current = P ∧
      P.order = cyclicWordWeight e := by
  intro P S
  obtain ⟨hp, hL, hO, hcp⟩ := grs_key_equation hn hi hv hc e
  change P.IsRecurrence S r at hp
  change P.σ.natDegree = _ at hL
  change P.ω.degree < _ at hO
  have ho : P.order = cyclicWordWeight e := by
    rw [RecurrencePair.order, hL, max_eq_left]
    by_cases h : P.ω = 0
    · simp [h]
    rw [natDegree_X_mul h]
    exact (natDegree_lt_iff_degree_lt h).mpr hO
  have hS : S.degree < ↑r := bchSyndromePrefix_degree_lt _ _ _ _
  have hs := sugiyamaKeySolvePrefix_eq hS hp hcp (by omega)
    (hO.trans_le (Nat.cast_le.mpr (by omega)))
  refine ⟨hs, ?_, ho⟩
  let Q := (RecurrencePair.run S r).current
  have hm : Q.IsMinimal S r := RecurrencePair.run_isMinimal S r
  have hq := hm.2 P hp
  have hl : Q.σ.natDegree ≤ Q.order := le_max_left _ _
  have hg : Q.ω.degree < ↑((r + 1) / 2) := by
    by_cases h : Q.ω = 0
    · rw [h, degree_zero]
      exact WithBot.bot_lt_coe _
    have hx : (X * Q.ω).natDegree ≤ Q.order := le_max_right _ _
    rw [natDegree_X_mul h] at hx
    exact (natDegree_lt_iff_degree_lt h).mp (by omega)
  exact (sugiyamaKeySolvePrefix_eq hS hm.1 hm.isCoprime (by omega) hg).symm.trans hs

end Cslib.Code
