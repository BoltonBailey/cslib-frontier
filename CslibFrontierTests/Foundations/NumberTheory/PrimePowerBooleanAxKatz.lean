/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Tests for `PrimePowerBooleanAxKatz`

Strict `module` client checks verifying:
* zero `Real` dependency (`assert_not_exists Real`);
* concrete non-vacuous finite witnesses exercising Fleck–Weisman congruences, mixed prime-power
  signed Boolean Ax–Katz, mixed `ZMod (2 ^ e i)` character & unsigned zero counts, McEliece binary
  Reed–Muller weight and Walsh divisibility, and every branch of the sharp `MOD_{p^e}` degree
  pincer (`OR_n`, `THR_k`, `MAJ_{2m+1}`, odd-prime `MAJ_{p^a}`, Fermat `MAJ_{2^a+1}`, `PARITY_n`,
  and `MOD_3`), including two-sided disjoint-image weak representations (such as `X 0 + X 1 + X 2`
  for `MAJ_3` over `ZMod 4` and `ZMod 9`) and negative checks.
-/

assert_not_exists Real

public section

namespace CslibFrontierTests.Foundations.NumberTheory.PrimePowerBooleanAxKatz

open Finset MvPolynomial Cslib.NumberTheory.BooleanAxKatz

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Fleck–Weisman and signed Boolean Ax–Katz witnesses -/

theorem fleckSum_concrete_checks :
    fleckSum 3 4 0 = -3 ∧
    fleckSum 3 4 1 = -3 ∧
    fleckSum 4 6 0 = 16 ∧
    (3 : ℤ) ^ 1 ∣ fleckSum 3 4 0 ∧
    (2 : ℤ) ^ 2 ∣ fleckSum 4 6 0 ∧
    (∃ c < 3 ^ 2, ¬ (3 : ℤ) ^ 2 ∣ fleckSum (3 ^ 2) 10 c) ∧
    (∃ P : MvPolynomial (Fin 9) (ZMod (3 ^ 2)),
      P.totalDegree ≤ 1 ∧
      (3 : ℤ) ^ 1 ∣ signedBoolZeroSum (m := fun _ : Fin 1 => 3 ^ 2) (fun _ => P) ∧
      ¬ (3 : ℤ) ^ 2 ∣ signedBoolZeroSum (m := fun _ : Fin 1 => 3 ^ 2) (fun _ => P)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simpa using prime_pow_dvd_fleckSum (p := 3) (e := 1) le_rfl 4 0
  · simpa using prime_pow_dvd_fleckSum (p := 2) (e := 2) (by decide) 6 0
  · simpa using exists_fleckSum_not_prime_pow_succ_dvd (p := 3) (e := 2) (by decide) 10
  · simpa using exists_signedBoolZeroSum_exact_valuation (p := 3) (e := 2) (d := 1)
      (by decide) le_rfl 9

theorem mixed_prime_power_signed_witness :
    let e : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 2
    let P : ∀ i : Fin 2, MvPolynomial (Fin 15) (ZMod (3 ^ e i)) := fun i =>
      match i with
      | ⟨0, _⟩ => X 0 + X 1
      | ⟨1, _⟩ => X 2 + X 3
    (3 : ℤ) ^ 1 ∣ signedBoolZeroSum P := by
  intro e P
  let d : Fin 2 → ℕ := fun _ => 1
  have hdeg : ∀ i : Fin 2, (P i).totalDegree ≤ d i := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
    | 1, _ =>
      exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
  have hmax : ∀ i : Fin 2, 3 ^ (e i - 1) * d i ≤ 3 := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [e, d]
    | 1, _ => simp [e, d]
  have he : ∀ i : Fin 2, 1 ≤ e i := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [e]
    | 1, _ => simp [e]
  have h := prime_pow_dvd_signedBoolZeroSum (p := 3) (n := 15) (r := 2) (M := 3)
    (by decide) e d he P hdeg hmax
  have hexp :
      (15 - ∑ i : Fin 2, (3 ^ e i - 1) * d i + (3 - 1) * 3 - 1) / ((3 - 1) * 3) = 1 := by
    decide
  rwa [hexp] at h

/-! ### 2. `ZMod (2 ^ e i)` character/unsigned zero-count and McEliece Walsh witnesses -/

theorem two_pow_and_mceliece_witnesses :
    (∃ P : MvPolynomial (Fin 6) (ZMod (2 ^ 2)),
      P.totalDegree ≤ 1 ∧
      1 ≤ (univ.filter fun x : Fin 6 → Bool => evalOnBool P x = 0).card ∧
      2 ^ 2 ∣ (univ.filter fun x : Fin 6 → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ 3 ∣ (univ.filter fun x : Fin 6 → Bool => evalOnBool P x = 0).card) ∧
    (∃ P : MvPolynomial (Fin 5) (ZMod 2),
      P.totalDegree ≤ 2 ∧ (polyWalshSum P univ).natAbs = 8) ∧
    (let P : MvPolynomial (Fin 5) (ZMod 2) := X 0 * X 1 + X 2 * X 3 + X 4;
      2 ^ 2 ∣ (univ.filter fun x : Fin 5 → Bool => evalOnBool P x ≠ 0).card ∧
      (2 : ℤ) ^ 3 ∣ polyWalshSum P univ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using exists_bool_zeros_two_pow_exact_valuation (e := 2) (d := 1) (by decide) le_rfl 6
  · simpa using exists_polyWalshSum_abs_eq_two_pow 5 2 (by decide)
  · intro P
    have hdeg : P.totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_X_le _).trans (by decide)))
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
    simpa using two_pow_dvd_polyWalshSum (n := 5) (d := 2) (by decide) P hdeg univ

theorem mixed_two_pow_char_and_card_witness :
    let e : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 2
    let P : ∀ i : Fin 2, MvPolynomial (Fin 8) (ZMod (2 ^ e i)) := fun i =>
      match i with
      | ⟨0, _⟩ => X 0 + X 1
      | ⟨1, _⟩ => X 2 + X 3
    (2 : ℤ) ^ 2 ∣ charBoolZeroSum P {0, 1} ∧
    2 ^ 2 ∣ (univ.filter fun x : Fin 8 → Bool => ∀ i : Fin 2, evalOnBool (P i) x = 0).card := by
  intro e P
  let d : Fin 2 → ℕ := fun _ => 1
  have hdeg : ∀ i : Fin 2, (P i).totalDegree ≤ d i := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
    | 1, _ =>
      exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
  have hmax : ∀ i : Fin 2, 2 ^ (e i - 1) * d i ≤ 2 := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [e, d]
    | 1, _ => simp [e, d]
  have he : ∀ i : Fin 2, 1 ≤ e i := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [e]
    | 1, _ => simp [e]
  have hexp : (8 - ∑ i : Fin 2, (2 ^ e i - 1) * d i + 2 - 1) / 2 = 2 := by decide
  refine ⟨?_, ?_⟩
  · have h := two_pow_dvd_charBoolZeroSum (n := 8) (r := 2) (M := 2) (by decide) e d he P hdeg
      hmax {0, 1}
    rwa [hexp] at h
  · have h := two_pow_dvd_card_bool_common_zeros (n := 8) (r := 2) (M := 2) (by decide) e d he P
      hdeg hmax
    rwa [hexp] at h

/-! ### 3. Sharp `MOD_{p^e}` degree pincer witnesses -/

theorem weak_or_sharp_boundary_checks :
    (∃ P : MvPolynomial (Fin 8) (ZMod (3 ^ 2)),
      P.totalDegree ≤ 1 ∧
      ∀ x : Fin 8 → Bool, evalOnBool P x = 0 ↔ ∀ v : Fin 8, x v = false) ∧
    (¬ ∃ P : MvPolynomial (Fin 9) (ZMod (3 ^ 2)),
      P.totalDegree ≤ 1 ∧
      ∀ x : Fin 9 → Bool, evalOnBool P x = 0 ↔ ∀ v : Fin 9, x v = false) := by
  rw [exists_weak_bool_or_prime_pow_iff (p := 3) (e := 2) (by decide),
    exists_weak_bool_or_prime_pow_iff (p := 3) (e := 2) (by decide)]
  decide

private theorem sep_of_zero_iff {R : Type*} [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin n) R}
    {q : (Fin n → Bool) → Prop} (hrep : ∀ x, evalOnBool P x = 0 ↔ q x) :
    ∀ x y, q x → ¬ q y → evalOnBool P x ≠ evalOnBool P y :=
  fun x y hx hy heq => hy ((hrep y).mp (heq.symm.trans ((hrep x).mpr hx)))

private theorem weakRep_of_zero_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin n) R}
    {f : (Fin n → Bool) → Bool} (hrep : ∀ x, evalOnBool P x = 0 ↔ f x = false) :
    ∀ x y, f x ≠ f y → evalOnBool P x ≠ evalOnBool P y := fun x y hne heq => hne (by
  have hiff : f x = false ↔ f y = false := by rw [← hrep x, ← hrep y, heq]
  cases hfx : f x <;> cases hfy : f y <;> simp_all)

private theorem boolCubeWeight_le {n : ℕ} (x : Fin n → Bool) : boolCubeWeight x ≤ n := by
  simpa only [boolCubeWeight, card_univ, Fintype.card_fin] using
    card_filter_le (univ : Finset (Fin n)) (fun v => x v = true)

private theorem evalOnBool_esymm {R : Type*} [CommSemiring R] (n k : ℕ) (x : Fin n → Bool) :
    evalOnBool (esymm (Fin n) R k) x = ((boolCubeWeight x).choose k : R) := by
  classical
  simp only [esymm, evalOnBool, map_sum, map_prod, eval_X, boolPoint]
  have hterm : ∀ s ∈ (univ : Finset (Fin n)).powersetCard k,
      (∏ v ∈ s, (if x v = true then (1 : R) else 0)) =
      if s ⊆ univ.filter (fun v : Fin n => x v = true) then 1 else 0 := by
    intro s _
    by_cases hsub : s ⊆ univ.filter (fun v : Fin n => x v = true)
    · rw [ite_eq_left hsub]
      refine prod_eq_one fun v hv => ?_
      have hxv : x v = true := (mem_filter.mp (hsub hv)).right
      simp [hxv]
    · rw [ite_eq_right hsub]
      rw [subset_iff] at hsub
      push Not at hsub
      obtain ⟨v, hv, hnot⟩ := hsub
      have hxv : x v ≠ true := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      exact prod_eq_zero hv (by simp [hxv])
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hfilt : ((univ : Finset (Fin n)).powersetCard k).filter
      (fun s => s ⊆ univ.filter (fun v : Fin n => x v = true)) =
      (univ.filter (fun v : Fin n => x v = true)).powersetCard k := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  rw [hfilt, card_powersetCard]
  rfl

theorem majority_parity_mod3_degree_checks :
    (let P : MvPolynomial (Fin 9) (ZMod (3 ^ 1)) :=
        esymm (Fin 9) (ZMod (3 ^ 1)) 5 - esymm (Fin 9) (ZMod (3 ^ 1)) 6 +
          esymm (Fin 9) (ZMod (3 ^ 1)) 9;
      (∀ x : Fin 9 → Bool, evalOnBool P x = 0 ↔ 2 * boolCubeWeight x < 9) ∧
      5 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 3) (ZMod (2 ^ 1)) := esymm (Fin 3) (ZMod (2 ^ 1)) 2;
      (∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ 1) ∧
      2 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 3) (ZMod (3 ^ 1)) :=
        esymm (Fin 3) (ZMod (3 ^ 1)) 1 + esymm (Fin 3) (ZMod (3 ^ 1)) 2 +
          esymm (Fin 3) (ZMod (3 ^ 1)) 3;
      (∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ Even (boolCubeWeight x)) ∧
      2 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 4) (ZMod (2 ^ 1)) :=
        esymm (Fin 4) (ZMod (2 ^ 1)) 1 + esymm (Fin 4) (ZMod (2 ^ 1)) 2 +
          esymm (Fin 4) (ZMod (2 ^ 1)) 4;
      (∀ x : Fin 4 → Bool, evalOnBool P x = 0 ↔ 3 ∣ boolCubeWeight x) ∧
      4 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 3) (ZMod (2 ^ 1)) :=
        esymm (Fin 3) (ZMod (2 ^ 1)) 1 + esymm (Fin 3) (ZMod (2 ^ 1)) 2;
      (∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ 3 ∣ boolCubeWeight x) ∧
      2 ≤ P.totalDegree) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P
    have hrep : ∀ x : Fin 9 → Bool, evalOnBool P x = 0 ↔ 2 * boolCubeWeight x < 9 := by
      intro x
      simp only [P, evalOnBool, map_add, map_sub]
      change evalOnBool (esymm (Fin 9) (ZMod (3 ^ 1)) 5) x -
          evalOnBool (esymm (Fin 9) (ZMod (3 ^ 1)) 6) x +
          evalOnBool (esymm (Fin 9) (ZMod (3 ^ 1)) 9) x = 0 ↔ 2 * boolCubeWeight x < 9
      rw [evalOnBool_esymm, evalOnBool_esymm, evalOnBool_esymm]
      have htab : ∀ w ≤ 9,
          ((w.choose 5 : ZMod (3 ^ 1)) - (w.choose 6 : ZMod (3 ^ 1)) +
            (w.choose 9 : ZMod (3 ^ 1)) = 0 ↔ 2 * w < 9) := by
        decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := prime_pow_le_mul_totalDegree_of_majority_odd_prime (p := 3) (e := 1) (a := 2)
      (by decide) le_rfl P fun x y hx hy => sep_of_zero_iff hrep x y hx (by omega)
    exact ⟨hrep, by omega⟩
  · intro P
    have hrep : ∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ 1 := by
      intro x
      rw [show evalOnBool P x = ((boolCubeWeight x).choose 2 : ZMod (2 ^ 1)) from
        evalOnBool_esymm 3 2 x]
      have htab : ∀ w ≤ 3, ((w.choose 2 : ZMod (2 ^ 1)) = 0 ↔ w ≤ 1) := by decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := two_pow_add_one_le_mul_totalDegree_of_majority (e := 1) (a := 1) le_rfl le_rfl P
      fun x y hx hy => sep_of_zero_iff hrep x y hx (by omega)
    exact ⟨hrep, by omega⟩
  · intro P
    have hrep : ∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ Even (boolCubeWeight x) := by
      intro x
      simp only [P, evalOnBool, map_add, Nat.even_iff]
      change evalOnBool (esymm (Fin 3) (ZMod (3 ^ 1)) 1) x +
          evalOnBool (esymm (Fin 3) (ZMod (3 ^ 1)) 2) x +
          evalOnBool (esymm (Fin 3) (ZMod (3 ^ 1)) 3) x = 0 ↔ boolCubeWeight x % 2 = 0
      rw [evalOnBool_esymm, evalOnBool_esymm, evalOnBool_esymm]
      have htab : ∀ w ≤ 3,
          ((w.choose 1 : ZMod (3 ^ 1)) + (w.choose 2 : ZMod (3 ^ 1)) +
            (w.choose 3 : ZMod (3 ^ 1)) = 0 ↔ w % 2 = 0) := by
        decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := le_mul_totalDegree_of_parity_odd_prime (p := 3) (e := 1) (n := 3)
      (by decide) le_rfl P fun x y hx hy =>
        sep_of_zero_iff hrep x y hx (Nat.not_even_iff_odd.mpr hy)
    exact ⟨hrep, by omega⟩
  · intro P
    have hrep : ∀ x : Fin 4 → Bool, evalOnBool P x = 0 ↔ 3 ∣ boolCubeWeight x := by
      intro x
      simp only [P, evalOnBool, map_add]
      change evalOnBool (esymm (Fin 4) (ZMod (2 ^ 1)) 1) x +
          evalOnBool (esymm (Fin 4) (ZMod (2 ^ 1)) 2) x +
          evalOnBool (esymm (Fin 4) (ZMod (2 ^ 1)) 4) x = 0 ↔ 3 ∣ boolCubeWeight x
      rw [evalOnBool_esymm, evalOnBool_esymm, evalOnBool_esymm]
      have htab : ∀ w ≤ 4,
          ((w.choose 1 : ZMod (2 ^ 1)) + (w.choose 2 : ZMod (2 ^ 1)) +
            (w.choose 4 : ZMod (2 ^ 1)) = 0 ↔ 3 ∣ w) := by
        decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := le_mul_totalDegree_of_mod_three_two_pow (e := 1) (n := 4) le_rfl P
      (sep_of_zero_iff hrep)
    have hndvd : ¬ 3 ∣ 4 := by decide
    rw [ite_eq_right hndvd] at h
    exact ⟨hrep, by omega⟩
  · intro P
    have hrep : ∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ 3 ∣ boolCubeWeight x := by
      intro x
      simp only [P, evalOnBool, map_add]
      change evalOnBool (esymm (Fin 3) (ZMod (2 ^ 1)) 1) x +
          evalOnBool (esymm (Fin 3) (ZMod (2 ^ 1)) 2) x = 0 ↔ 3 ∣ boolCubeWeight x
      rw [evalOnBool_esymm, evalOnBool_esymm]
      have htab : ∀ w ≤ 3,
          ((w.choose 1 : ZMod (2 ^ 1)) + (w.choose 2 : ZMod (2 ^ 1)) = 0 ↔ 3 ∣ w) := by
        decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := le_mul_totalDegree_of_mod_three_two_pow (e := 1) (n := 3) le_rfl P
      (sep_of_zero_iff hrep)
    have hdvd : 3 ∣ 3 := by decide
    rw [ite_eq_left hdvd] at h
    exact ⟨hrep, by omega⟩

theorem threshold_and_general_majority_witnesses :
    (let P : MvPolynomial (Fin 5) (ZMod (3 ^ 1)) := esymm (Fin 5) (ZMod (3 ^ 1)) 3;
      (∀ x : Fin 5 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ 2) ∧
      2 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 4) (ZMod (2 ^ 1)) :=
        esymm (Fin 4) (ZMod (2 ^ 1)) 3 + esymm (Fin 4) (ZMod (2 ^ 1)) 4;
      (∀ x : Fin 4 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x < 3) ∧
      4 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 3) (ZMod (2 ^ 1)) := X 0 * (X 1 + X 2);
      let f : (Fin 3 → Bool) → Bool := fun x => decide (x 0 = true ∧ x 1 != x 2);
      (∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ f x = false) ∧
      3 ≤ (2 ^ 1 - 1 + 2 ^ 0 *
        padicValNat 2 (univ.filter fun x : Fin 3 → Bool => f x = false).card) * P.totalDegree ∧
      2 ≤ P.totalDegree) ∧
    (let P : MvPolynomial (Fin 3) (ZMod (3 ^ 1)) := X 0 + X 1 - X 0 * X 1 + X 2;
      let f : (Fin 3 → Bool) → Bool := fun x => decide (x 0 = true ∨ x 1 = true ∨ x 2 = true);
      let Δ := ∑ x : Fin 3 → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) * (if f x = false then 1 else 0);
      (∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ f x = false) ∧
      3 ≤ (3 ^ 1 - 1 + (3 - 1) * 3 ^ 0 * padicValNat 3 Δ.natAbs) * P.totalDegree ∧
      2 ≤ P.totalDegree) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    have hrep : ∀ x : Fin 5 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x ≤ 2 := by
      intro x
      rw [show evalOnBool P x = ((boolCubeWeight x).choose 3 : ZMod (3 ^ 1)) from
        evalOnBool_esymm 5 3 x]
      have htab : ∀ w ≤ 5, ((w.choose 3 : ZMod (3 ^ 1)) = 0 ↔ w ≤ 2) := by decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := le_mul_totalDegree_of_majority (p := 3) (e := 1) (m := 2) le_rfl (by decide) P
      fun x y hx hy => sep_of_zero_iff hrep x y hx (by omega)
    have hlog : Nat.log 3 4 = 1 := by decide
    rw [hlog] at h
    exact ⟨hrep, by omega⟩
  · intro P
    have hrep : ∀ x : Fin 4 → Bool, evalOnBool P x = 0 ↔ boolCubeWeight x < 3 := by
      intro x
      simp only [P, evalOnBool, map_add]
      change evalOnBool (esymm (Fin 4) (ZMod (2 ^ 1)) 3) x +
          evalOnBool (esymm (Fin 4) (ZMod (2 ^ 1)) 4) x = 0 ↔ boolCubeWeight x < 3
      rw [evalOnBool_esymm, evalOnBool_esymm]
      have htab : ∀ w ≤ 4,
          ((w.choose 3 : ZMod (2 ^ 1)) + (w.choose 4 : ZMod (2 ^ 1)) = 0 ↔ w < 3) := by
        decide
      exact htab (boolCubeWeight x) (boolCubeWeight_le x)
    have h := le_mul_totalDegree_of_threshold (p := 2) (e := 1) (n := 4) (k := 3)
      le_rfl (by decide) (by decide) P fun x y hx hy => sep_of_zero_iff hrep x y hx (by omega)
    have hval : padicValNat 2 (Nat.choose 3 2) = 0 := by
      rw [show Nat.choose 3 2 = 3 by decide, Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [show 4 - 1 = 3 by decide, show 3 - 1 = 2 by decide, hval] at h
    exact ⟨hrep, by omega⟩
  · intro P f
    have hrep : ∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x
      simp only [P, f, evalOnBool, map_mul, map_add, eval_X, boolPoint, decide_eq_false_iff_not]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
    have hfalse : ∃ x : Fin 3 → Bool, f x = false :=
      ⟨fun _ => false, by decide⟩
    have htrue : ∃ x : Fin 3 → Bool, f x = true :=
      ⟨fun i => decide (i = 0 ∨ i = 1), by decide⟩
    have h := le_mul_totalDegree_of_bool_zero_iff_two_pow (e := 1) (n := 3) le_rfl f P
      (weakRep_of_zero_iff hrep) hfalse htrue
    have hcard : (univ.filter fun x : Fin 3 → Bool => f x = false).card = 6 := by decide
    have hval : padicValNat 2 6 = 1 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have hdeg : 2 ≤ P.totalDegree := by
      have h' := h
      rw [hcard, hval] at h'
      omega
    exact ⟨hrep, h, hdeg⟩
  · intro P f Δ
    have hrep : ∀ x : Fin 3 → Bool, evalOnBool P x = 0 ↔ f x = false := by
      intro x
      simp only [P, f, evalOnBool, map_add, map_sub, map_mul, eval_X, boolPoint,
        decide_eq_false_iff_not, not_or]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
    have hΔeq : Δ = 1 := by decide
    have hΔ : Δ ≠ 0 := by rw [hΔeq]; decide
    have h := le_mul_totalDegree_of_bool_zero_iff (p := 3) (e := 1) (n := 3) le_rfl f P
      (weakRep_of_zero_iff hrep) hΔ
    have hval : padicValNat 3 Δ.natAbs = 0 := by
      rw [hΔeq, Int.natAbs_one, Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have hdeg : 2 ≤ P.totalDegree := by
      have h' : 3 ≤ (3 ^ 1 - 1 + (3 - 1) * 3 ^ 0 * padicValNat 3 Δ.natAbs) * P.totalDegree := h
      rw [hval] at h'
      omega
    exact ⟨hrep, h, hdeg⟩

/-- Positive BBR weak-representation witnesses (`P = X 0 + X 1 + X 2` for `MAJ_3` over `ZMod 4`
and `ZMod 9`) and negative checks (failing the stricter zero-set predicate, and non-separating
`X 0` failing weak representation). -/
theorem bbr_weak_rep_majority_witnesses :
    (let P4 : MvPolynomial (Fin 3) (ZMod (2 ^ 2)) := X 0 + X 1 + X 2;
      (∀ x y : Fin 3 → Bool, boolCubeWeight x ≤ 1 → 1 < boolCubeWeight y →
        evalOnBool P4 x ≠ evalOnBool P4 y) ∧
      3 ≤ (3 * 2 ^ (2 - 1) - 1) * P4.totalDegree ∧
      ¬ (∀ x : Fin 3 → Bool, evalOnBool P4 x = 0 ↔ boolCubeWeight x ≤ 1)) ∧
    (let P9 : MvPolynomial (Fin 3) (ZMod (3 ^ 2)) := X 0 + X 1 + X 2;
      (∀ x y : Fin 3 → Bool, 2 * boolCubeWeight x < 3 ^ 1 → 3 ^ 1 ≤ 2 * boolCubeWeight y →
        evalOnBool P9 x ≠ evalOnBool P9 y) ∧
      3 ^ 1 ≤ (3 ^ 2 - 1) * P9.totalDegree ∧
      ¬ (∀ x : Fin 3 → Bool, evalOnBool P9 x = 0 ↔ 2 * boolCubeWeight x < 3 ^ 1)) ∧
    ¬ (∀ x y : Fin 3 → Bool, boolCubeWeight x ≤ 1 → 1 < boolCubeWeight y →
      evalOnBool (X 0 : MvPolynomial (Fin 3) (ZMod (2 ^ 2))) x ≠
        evalOnBool (X 0 : MvPolynomial (Fin 3) (ZMod (2 ^ 2))) y) := by
  have heval_sum : ∀ (m : ℕ) (x : Fin 3 → Bool),
      evalOnBool (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) (ZMod m)) x =
        (boolCubeWeight x : ZMod m) := fun m x => by
    simp only [evalOnBool, map_add, eval_X, boolPoint, boolCubeWeight, card_filter,
      Fin.sum_univ_three, Nat.cast_add]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro P4
    have hrep : ∀ x y : Fin 3 → Bool, boolCubeWeight x ≤ 1 → 1 < boolCubeWeight y →
        evalOnBool P4 x ≠ evalOnBool P4 y := fun x y hx hy => by
      rw [heval_sum 4 x, heval_sum 4 y]
      have htab : ∀ w₁ : ℕ, w₁ ≤ 3 → ∀ w₂ : ℕ, w₂ ≤ 3 → w₁ ≤ 1 → 1 < w₂ →
          (w₁ : ZMod 4) ≠ (w₂ : ZMod 4) := by decide
      exact htab _ (boolCubeWeight_le x) _ (boolCubeWeight_le y) hx hy
    have hbound := two_pow_add_one_le_mul_totalDegree_of_majority (e := 2) (a := 1)
      (by decide) le_rfl P4 hrep
    have hneg : ¬ (∀ x : Fin 3 → Bool, evalOnBool P4 x = 0 ↔ boolCubeWeight x ≤ 1) := by
      intro h0
      have hw : evalOnBool P4 (fun i : Fin 3 => decide (i = 0)) = 0 :=
        (h0 _).mpr (by decide)
      rw [heval_sum 4] at hw
      exact absurd hw (by decide)
    exact ⟨hrep, hbound, hneg⟩
  · intro P9
    have hrep : ∀ x y : Fin 3 → Bool, 2 * boolCubeWeight x < 3 ^ 1 →
        3 ^ 1 ≤ 2 * boolCubeWeight y → evalOnBool P9 x ≠ evalOnBool P9 y := fun x y hx hy => by
      rw [heval_sum 9 x, heval_sum 9 y]
      have htab : ∀ w₁ : ℕ, w₁ ≤ 3 → ∀ w₂ : ℕ, w₂ ≤ 3 → 2 * w₁ < 3 → 3 ≤ 2 * w₂ →
          (w₁ : ZMod 9) ≠ (w₂ : ZMod 9) := by decide
      exact htab _ (boolCubeWeight_le x) _ (boolCubeWeight_le y) hx hy
    have hbound := prime_pow_le_mul_totalDegree_of_majority_odd_prime (p := 3) (e := 2) (a := 1)
      (by decide) (by decide) P9 hrep
    have hneg : ¬ (∀ x : Fin 3 → Bool, evalOnBool P9 x = 0 ↔ 2 * boolCubeWeight x < 3 ^ 1) := by
      intro h0
      have hw : evalOnBool P9 (fun i : Fin 3 => decide (i = 0)) = 0 :=
        (h0 _).mpr (by decide)
      rw [heval_sum 9] at hw
      exact absurd hw (by decide)
    exact ⟨hrep, hbound, hneg⟩
  · intro hrep
    exact hrep (fun i : Fin 3 => decide (i = 0)) (fun _ => true) (by decide) (by decide)
      (by simp [evalOnBool, boolPoint])

end CslibFrontierTests.Foundations.NumberTheory.PrimePowerBooleanAxKatz
