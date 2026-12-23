/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Automata.SeparatingWords.HornerUpperBound
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Tests for Horner Automata Word Separation and Sublinear Upper Bound

Concrete non-vacuous witnesses and model-boundary checks exercising `hornerDFA`,
`hornerDist`, `maxForallSepDist`, `VanishesMod`, `vanishesMod_prime_iff_X_pow_sub_X_dvd`,
and `sum_totient_le_natDegree_of_vanishesMod` (including [Tran2023], §3.3, Example 5).
-/

open Cslib.Automata Polynomial

namespace CslibFrontierTests.Computability.Automata.SeparatingWords.Horner

-- Concrete universal-start separation witness: `hornerDFA 0 2` universally separates
-- `[false, true]` from `[true, false]`, pinning `hornerDist [false, true] [true, false] = 2`.
example :
    ForallSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] ∧
      hornerDist [false, true] [true, false] = 2 := by
  have hex : ExistsSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] :=
    ⟨0, by decide⟩
  have hfa : ForallSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] :=
    (hornerDFA_forallSeparates_iff_existsSeparates 0 2 (by decide)
      (s := [false, true]) (t := [true, false]) rfl).mpr hex
  have hle : hornerDist [false, true] [true, false] ≤ 2 :=
    hornerDist_le_of_existsSeparates (by decide) (by decide) hex
  have hge : (2 : ℕ∞) ≤ hornerDist [false, true] [true, false] := two_le_hornerDist
  exact ⟨hfa, le_antisymm hle hge⟩

-- Equal-word boundary witness: no DFA or Horner automaton separates a word from itself, so both
-- `ENat`-valued distances equal `⊤` rather than `0`.
example :
    forallSepDist ([] : List Bool) [] = ⊤ ∧
      hornerDist [] [] = ⊤ ∧
      forallSepDist ([()] : List Unit) [()] = ⊤ :=
  ⟨forallSepDist_self _, hornerDist_self _, forallSepDist_self _⟩

-- Concrete Horner evaluation check (`evalFrom_hornerDFA`): reading `[true, false, true]` (binary
-- value `5`) in `hornerDFA 2 5` from state `3` yields `(3 * 2^3 + 5) mod 5 = 4`.
example :
    ((hornerDFA 2 5 (by decide)).evalFrom ⟨3, by decide⟩ [true, false, true]).val = 4 := by
  decide

-- Model-boundary witness: on unequal-length words `[]` and `[false, false]`, `hornerDFA 0 2`
-- separates existentially (from state `1`) yet fails universal-start separation (state `0` maps to
-- `0` on both), witnessing why `s.length = t.length` is essential in
-- `hornerDFA_forallSeparates_iff_existsSeparates`.
example :
    ExistsSeparates (hornerDFA 0 2 (by decide)) [] [false, false] ∧
      ¬ ForallSeparates (hornerDFA 0 2 (by decide)) [] [false, false] :=
  ⟨⟨⟨1, by decide⟩, by decide⟩, fun h ↦ h ⟨0, by decide⟩ (by decide)⟩

-- Model-boundary witness for `[Nontrivial α]` in `maxForallSepDist_eq_bool`: a trivial alphabet
-- (`Unit`) has `maxForallSepDist Unit 1 = 0`, whereas `maxForallSepDist Bool 1 = 2`.
example :
    maxForallSepDist Unit 1 = 0 ∧ maxForallSepDist Bool 1 = 2 := by
  have hunit : maxForallSepDist Unit 1 = 0 :=
    Nat.eq_zero_of_le_zero (maxForallSepDist_le fun x y hx hy hne ↦ by
      exfalso
      apply hne
      refine List.ext_getElem (hx.trans hy.symm) fun i _ _ ↦ Subsingleton.elim _ _)
  have hbool_le : maxForallSepDist Bool 1 ≤ 2 :=
    (maxForallSepDist_le_hornerSepDist Bool 1).trans (hornerSepDist_le_two_mul 1)
  have hbool_ge : 2 ≤ maxForallSepDist Bool 1 :=
    ENat.natCast_le_natCast.mp (two_le_forallSepDist.trans
      (forallSepDist_le_maxForallSepDist (x := [false]) (y := [true]) rfl (by decide)))
  exact ⟨hunit, le_antisymm hbool_le hbool_ge⟩

-- Concrete positive witnesses for the explicit constant in `hornerSepDist_lower_bound`:
-- at `n = 2`, the bound evaluates to `√(8 / 27) > 0`; at `n = 256 = 2^8`, `ln 2` cancels to give
-- `2 < √(128 / 27) ≤ hornerSepDist 256`, yielding `3 ≤ hornerSepDist 256` directly.
example :
    (0 < Real.sqrt (8 / 27) ∧ Real.sqrt (8 / 27) ≤ (hornerSepDist 2 : ℝ)) ∧
      (2 < Real.sqrt (128 / 27) ∧ Real.sqrt (128 / 27) ≤ (hornerSepDist 256 : ℝ) ∧
        3 ≤ hornerSepDist 256) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have h2_eq :
      Real.sqrt (4 * Real.log 2 / 27) * Real.sqrt (((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ)) =
        Real.sqrt (8 / 27) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp [hlog2.ne']
    ring
  have h2_le : Real.sqrt (8 / 27) ≤ (hornerSepDist 2 : ℝ) :=
    h2_eq ▸ hornerSepDist_lower_bound (n := 2) (by decide)
  have hlog256 : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
    rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h256_eq :
      Real.sqrt (4 * Real.log 2 / 27) *
          Real.sqrt (((256 : ℕ) : ℝ) / Real.log ((256 : ℕ) : ℝ)) =
        Real.sqrt (128 / 27) := by
    rw [← Real.sqrt_mul (by positivity), hlog256]
    congr 1
    push_cast
    field_simp [hlog2.ne']
    ring
  have h256_le : Real.sqrt (128 / 27) ≤ (hornerSepDist 256 : ℝ) :=
    h256_eq ▸ hornerSepDist_lower_bound (n := 256) (by decide)
  have h2_lt : (2 : ℝ) < Real.sqrt (128 / 27) := by
    rw [show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3_le : 3 ≤ hornerSepDist 256 := by
    have hlt : (2 : ℕ) < hornerSepDist 256 := by exact_mod_cast h2_lt.trans_le h256_le
    omega
  exact ⟨⟨Real.sqrt_pos.mpr (by norm_num), h2_le⟩, ⟨h2_lt, h256_le, h3_le⟩⟩

-- Domain-boundary witness at `n = 1` (`Real.log 1 = 0`) and negative witness separating the
-- explicit constant `√(4 ln 2 / 27)` from a purely existential `∃ c > 0` bound: at `n = 1` the
-- expression collapses to `0` while `hornerSepDist 1 = 2`, and `f n = max 2 ⌈√(ln 2 / 27) *
-- √(n / ln n)⌉₊` satisfies the existential bound yet violates the explicit bound at `n = 256`.
example :
    (Real.sqrt (4 * Real.log 2 / 27) *
        Real.sqrt (((1 : ℕ) : ℝ) / Real.log ((1 : ℕ) : ℝ)) = 0 ∧ hornerSepDist 1 = 2) ∧
      ∃ f : ℕ → ℕ,
        (∀ n : ℕ, 1 ≤ n → 2 ≤ f n) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
          c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (f n : ℝ)) ∧
        ¬ (∀ n : ℕ, 2 ≤ n →
          Real.sqrt (4 * Real.log 2 / 27) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
            (f n : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have h1_zero :
      Real.sqrt (4 * Real.log 2 / 27) *
        Real.sqrt (((1 : ℕ) : ℝ) / Real.log ((1 : ℕ) : ℝ)) = 0 := by
    simp
  have h1_eq : hornerSepDist 1 = 2 :=
    le_antisymm (hornerSepDist_le_two_mul 1) (two_le_hornerSepDist (by decide))
  refine ⟨⟨h1_zero, h1_eq⟩,
    fun n ↦ max 2 ⌈Real.sqrt (Real.log 2 / 27) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))⌉₊,
    fun _ _ ↦ le_max_left _ _,
    ⟨Real.sqrt (Real.log 2 / 27), Real.sqrt_pos.mpr (by positivity), fun n _ ↦ ?_⟩, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  · intro hexp
    have hlog256 : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
      rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hsmall :
        Real.sqrt (Real.log 2 / 27) *
            Real.sqrt (((256 : ℕ) : ℝ) / Real.log ((256 : ℕ) : ℝ)) ≤ 2 := by
      rw [← Real.sqrt_mul (by positivity), hlog256,
        show (Real.log 2 / 27) * (((256 : ℕ) : ℝ) / (8 * Real.log 2)) = 32 / 27 by
          push_cast; field_simp [hlog2.ne']; ring]
      calc Real.sqrt (32 / 27) ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hf256 :
        max 2 ⌈Real.sqrt (Real.log 2 / 27) *
          Real.sqrt (((256 : ℕ) : ℝ) / Real.log ((256 : ℕ) : ℝ))⌉₊ = 2 :=
      max_eq_left (Nat.ceil_le.mpr (by exact_mod_cast hsmall))
    have hbig :
        (2 : ℝ) < Real.sqrt (4 * Real.log 2 / 27) *
          Real.sqrt (((256 : ℕ) : ℝ) / Real.log ((256 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), hlog256,
        show (4 * Real.log 2 / 27) * (((256 : ℕ) : ℝ) / (8 * Real.log 2)) = 128 / 27 by
          push_cast; field_simp [hlog2.ne']; ring,
        show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hbound := hexp 256 (by decide)
    dsimp only at hbound
    rw [hf256, Nat.cast_ofNat] at hbound
    exact not_le_of_gt hbig hbound

end CslibFrontierTests.Computability.Automata.SeparatingWords.Horner

namespace CslibFrontierTests.Computability.Automata.SeparatingWords.HornerUpperBound

-- Concrete positive witness for `vanishesMod_prime_iff_X_pow_sub_X_dvd` using the opaque
-- `binaryPoly` interface: `binaryPoly [true, false, false, false] - binaryPoly [false, false,
-- true, false] = X ^ 3 - X` vanishes modulo `p = 3 ≥ 1 + √4`.
example :
    VanishesMod (binaryPoly [true, false, false, false] -
      binaryPoly [false, false, true, false]) 3 := by
  have h1 : binaryPoly [true, false, false, false] = (X : ℤ[X]) ^ 3 := by
    change binaryPoly ((([true] ++ [false]) ++ [false]) ++ [false]) = _
    simp only [binaryPoly_append_singleton, binaryPoly_singleton, ↓reduceIte, Bool.false_eq_true]
    ring
  have h2 : binaryPoly [false, false, true, false] = (X : ℤ[X]) := by
    change binaryPoly ((([false] ++ [false]) ++ [true]) ++ [false]) = _
    simp only [binaryPoly_append_singleton, binaryPoly_singleton, ↓reduceIte, Bool.false_eq_true]
    ring
  refine (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 4) (p := 3) (by decide) ?_
    (abs_coeff_sub_binaryPoly_le_one _ _) ?_).mpr ⟨1, by rw [h1, h2]; ring⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_binaryPoly_le _).trans (by decide))
        ((natDegree_binaryPoly_le _).trans (by decide)))
  · have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num

-- Tran (2023), §3.3, Example 5 (p. 250): `P(X) = X^11 + X^9 - X^5 - X^3` has `natDegree = 11` and
-- `{-1, 0, 1}` coefficients; primes `5, 7 ≥ 1 + √11` satisfy `(X^p - X) ∣ P`, so `VanishesMod P 5`,
-- `VanishesMod P 7`, `∑ p ∈ {5, 7}, φ(p - 1) ≤ P.natDegree`, while `¬ VanishesMod P 11` (`x = 2`).
example :
    let P : ℤ[X] := X ^ 11 + X ^ 9 - X ^ 5 - X ^ 3
    VanishesMod P 5 ∧ VanishesMod P 7 ∧ ¬ VanishesMod P 11 ∧
      ∑ p ∈ ({5, 7} : Finset ℕ), Nat.totient (p - 1) ≤ P.natDegree := by
  intro P
  have hdeg : P.natDegree ≤ 11 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 11)
        ((natDegree_X_pow_le 9).trans (by decide))))
      ((natDegree_X_pow_le 5).trans (by decide))))
      ((natDegree_X_pow_le 3).trans (by decide)))
  have hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1 := fun j ↦ by
    simp only [P, coeff_sub, coeff_add, coeff_X_pow]
    split_ifs <;> first | omega | norm_num
  have hsqrt11 : Real.sqrt (11 : ℝ) ≤ 4 := by
    calc Real.sqrt (11 : ℝ) ≤ Real.sqrt ((4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h5 : VanishesMod P 5 :=
    (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 11) (p := 5) (by decide) hdeg hcoeff
      (by norm_num; linarith)).mpr ⟨X ^ 6 + X ^ 4 + X ^ 2, by simp only [P]; ring⟩
  have h7 : VanishesMod P 7 :=
    (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 11) (p := 7) (by decide) hdeg hcoeff
      (by norm_num; linarith)).mpr ⟨X ^ 4 + X ^ 2, by simp only [P]; ring⟩
  have h11 : ¬ VanishesMod P 11 := fun h ↦ by
    have h2 := h 2
    simp only [P, eval_sub, eval_add, eval_pow, eval_X] at h2
    norm_num at h2
  have hPne : P ≠ 0 := fun h0 ↦ h11 fun x ↦ by simp [h0]
  have hsum := sum_totient_le_natDegree_of_vanishesMod hPne hcoeff ({5, 7} : Finset ℕ)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    (fun p hp ↦ by
      have hsq : Real.sqrt (P.natDegree : ℝ) ≤ Real.sqrt (11 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hdeg)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num <;> linarith)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h5
      · exact h7)
  exact ⟨h5, h7, h11, hsum⟩

-- Model-boundary witness for `1 + √n ≤ p` in `vanishesMod_prime_iff_X_pow_sub_X_dvd`: for
-- `P = X ^ 2 + X` (`natDegree = 2`, `|coeff| ≤ 1`) and `p = 2 < 1 + √2`, `VanishesMod P 2` holds
-- yet `(X ^ 2 - X) ∤ P` in `ℤ[X]`.
example :
    VanishesMod (X ^ 2 + X : ℤ[X]) 2 ∧ ¬ ((X ^ 2 - X : ℤ[X]) ∣ (X ^ 2 + X : ℤ[X])) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [eval_add, eval_pow, eval_X]
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  · rintro ⟨Q, hQ⟩
    have h1 := congrArg (eval (1 : ℤ)) hQ
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X] at h1
    norm_num at h1

end CslibFrontierTests.Computability.Automata.SeparatingWords.HornerUpperBound
