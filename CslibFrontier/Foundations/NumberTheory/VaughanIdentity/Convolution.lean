/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Tactic.Ring

/-!
# Vaughan's Identity and Heath-Brown's Generalized Identity

Foundational step infrastructure (toward downstream consumers and `CslibFrontierResults/`
registration tracked in `#17963`, without claiming primary-source-verified endpoints) for
Dirichlet-convolution decompositions of the von Mangoldt function `Λ` and the Möbius function `μ`
(after [Vaughan1977]; [HeathBrown1982]; [Vaughan1997]; [Davenport2000]; [IwaniecKowalski2004]).

## Main definitions

* `Cslib.NumberTheory.VaughanIdentity.truncLe` and `truncGt`: truncation of arithmetic
  functions to `{n | n ≤ N}` and `{n | N < n}`.
* `Cslib.NumberTheory.VaughanIdentity.vaughanVonMangoldtTypeICoeff`,
  `vaughanMoebiusTypeICoeff`, and `vaughanTypeIICoeff`: the Type I and Type II coefficient
  sequences in Vaughan's identity.

## Main results

* `Cslib.NumberTheory.VaughanIdentity.abs_vaughanVonMangoldtTypeICoeff_le_log`,
  `abs_vaughanMoebiusTypeICoeff_le_card_divisors`, and `abs_vaughanTypeIICoeff_le_card_divisors`:
  pointwise upper bounds on Vaughan's Type I and Type II coefficient sequences.
* `Cslib.NumberTheory.VaughanIdentity.vaughan_vonMangoldt_eq` and `vaughan_moebius_eq`:
  foundational algebraic steps toward `#17963` decomposing `Λ` and `μ` for arbitrary cutoffs
  `U, V : ℕ`.
* `Cslib.NumberTheory.VaughanIdentity.heathBrown_moebius_eq` and `heathBrown_vonMangoldt_eq`:
  foundational algebraic steps toward `#17963` for Heath-Brown's identity of order `K ≥ 1` on
  `n < (z + 1) ^ K`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan
  identity*][HeathBrown1982]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][Vaughan1977]
* [R. C. Vaughan, *The Hardy–Littlewood Method*][Vaughan1997]
-/

public section

namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Truncated arithmetic functions -/

/-- Truncates an arithmetic function `f` to indices `n ≤ N`. -/
def truncLe {R : Type*} [Zero R] (N : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if n ≤ N then f n else 0, by simp⟩

/-- Truncates an arithmetic function `f` to indices `N < n`. -/
def truncGt {R : Type*} [Zero R] (N : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if N < n then f n else 0, by simp⟩

@[simp]
theorem truncLe_apply {R : Type*} [Zero R] (N : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    truncLe N f n = if n ≤ N then f n else 0 := by
  rfl

@[simp]
theorem truncGt_apply {R : Type*} [Zero R] (N : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    truncGt N f n = if N < n then f n else 0 := by
  rfl

theorem truncLe_eq_zero_of_lt {R : Type*} [Zero R] {N : ℕ} (f : ArithmeticFunction R)
    {n : ℕ} (hn : N < n) : truncLe N f n = 0 := by
  simp [not_le.mpr hn]

theorem truncGt_eq_zero_of_le {R : Type*} [Zero R] {N : ℕ} (f : ArithmeticFunction R)
    {n : ℕ} (hn : n ≤ N) : truncGt N f n = 0 := by
  simp [not_lt.mpr hn]

@[simp]
theorem truncLe_add_truncGt {R : Type*} [AddMonoid R] (N : ℕ) (f : ArithmeticFunction R) :
    truncLe N f + truncGt N f = f := by
  ext n
  by_cases hn : n ≤ N
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn]

@[simp]
theorem truncLe_zero {R : Type*} [Zero R] (f : ArithmeticFunction R) :
    truncLe 0 f = 0 := by
  ext n
  cases n <;> simp

@[simp]
theorem truncGt_zero {R : Type*} [Zero R] (f : ArithmeticFunction R) :
    truncGt 0 f = f := by
  ext n
  cases n <;> simp

private theorem mul_eq_zero_of_support_le {R : Type*} [Semiring R] {U V : ℕ}
    {f g : ArithmeticFunction R} (hf : ∀ a, U < a → f a = 0) (hg : ∀ b, V < b → g b = 0)
    {n : ℕ} (hn : U * V < n) : (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul : U * V < x.1 * x.2 := (Nat.mem_divisorsAntidiagonal.mp hx).1 ▸ hn
  have hor : U < x.1 ∨ V < x.2 := by
    by_contra! hle
    exact absurd (Nat.mul_le_mul hle.1 hle.2) (not_le.mpr hmul)
  rcases hor with ha | hb
  · rw [hf x.1 ha, zero_mul]
  · rw [hg x.2 hb, mul_zero]

private theorem mul_truncLe_eq_zero_of_lt {R : Type*} [Semiring R] (U V : ℕ)
    (f g : ArithmeticFunction R) {n : ℕ} (hn : U * V < n) :
    (truncLe U f * truncLe V g) n = 0 :=
  mul_eq_zero_of_support_le (fun _ => truncLe_eq_zero_of_lt f)
    (fun _ => truncLe_eq_zero_of_lt g) hn

/-! ### Vaughan Type I and Type II coefficient sequences -/

/-- The Type I coefficient sequence `-(Λ_{≤U} * μ_{≤V})` in Vaughan's identity for `Λ`. -/
noncomputable def vaughanVonMangoldtTypeICoeff (U V : ℕ) : ArithmeticFunction ℝ :=
  -(truncLe U Λ * truncLe V (μ : ArithmeticFunction ℝ))

/-- The Type I coefficient sequence `-(μ_{≤U} * μ_{≤V})` in Vaughan's identity for `μ`. -/
def vaughanMoebiusTypeICoeff {R : Type*} [Ring R] (U V : ℕ) : ArithmeticFunction R :=
  -(truncLe U (μ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R))

/-- The shared Type II coefficient sequence `ζ * μ_{>V}` in Vaughan's identities. -/
def vaughanTypeIICoeff {R : Type*} [Ring R] (V : ℕ) : ArithmeticFunction R :=
  (ζ : ArithmeticFunction R) * truncGt V (μ : ArithmeticFunction R)

theorem vaughanVonMangoldtTypeICoeff_apply (U V n : ℕ) :
    vaughanVonMangoldtTypeICoeff U V n =
      -(truncLe U Λ * truncLe V (μ : ArithmeticFunction ℝ)) n := by
  rfl

theorem vaughanMoebiusTypeICoeff_apply {R : Type*} [Ring R] (U V n : ℕ) :
    vaughanMoebiusTypeICoeff (R := R) U V n =
      -(truncLe U (μ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R)) n := by
  rfl

theorem vaughanTypeIICoeff_apply {R : Type*} [Ring R] (V k : ℕ) :
    vaughanTypeIICoeff (R := R) V k =
      ((ζ : ArithmeticFunction R) * truncGt V (μ : ArithmeticFunction R)) k := by
  rfl

theorem vaughanVonMangoldtTypeICoeff_eq_zero_of_lt {U V n : ℕ} (hn : U * V < n) :
    vaughanVonMangoldtTypeICoeff U V n = 0 := by
  rw [vaughanVonMangoldtTypeICoeff_apply, mul_truncLe_eq_zero_of_lt U V _ _ hn, neg_zero]

theorem vaughanMoebiusTypeICoeff_eq_zero_of_lt {R : Type*} [Ring R] {U V n : ℕ}
    (hn : U * V < n) : vaughanMoebiusTypeICoeff (R := R) U V n = 0 := by
  rw [vaughanMoebiusTypeICoeff_apply, mul_truncLe_eq_zero_of_lt U V _ _ hn, neg_zero]

theorem vaughanTypeIICoeff_eq_one_sub {R : Type*} [Ring R] (V : ℕ) :
    vaughanTypeIICoeff (R := R) V =
      (1 : ArithmeticFunction R) -
        (ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R) := by
  unfold vaughanTypeIICoeff
  have hsplit : (ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R) +
      (ζ : ArithmeticFunction R) * truncGt V (μ : ArithmeticFunction R) = 1 := by
    rw [← mul_add, truncLe_add_truncGt, coe_zeta_mul_coe_moebius]
  exact eq_sub_of_add_eq' hsplit

theorem vaughanTypeIICoeff_eq_zero_of_le {R : Type*} [Ring R] {V k : ℕ}
    (hk : k ≤ V) : vaughanTypeIICoeff (R := R) V k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [vaughanTypeIICoeff_apply, coe_zeta_mul_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    exact truncGt_eq_zero_of_le _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
      (Nat.dvd_of_mem_divisors hd)).trans hk)

theorem vaughanTypeIICoeff_apply_of_ne_one {R : Type*} [Ring R] (V : ℕ) {k : ℕ}
    (hk : k ≠ 1) :
    vaughanTypeIICoeff (R := R) V k = -∑ d ∈ k.divisors with d ≤ V, (μ d : R) := by
  rw [vaughanTypeIICoeff_eq_one_sub, sub_apply, one_apply_ne hk, zero_sub, coe_zeta_mul_apply,
    Finset.sum_filter]
  simp [truncLe_apply]

/-- Pointwise upper bound `|vaughanVonMangoldtTypeICoeff U V n| ≤ Real.log n`. -/
theorem abs_vaughanVonMangoldtTypeICoeff_le_log (U V n : ℕ) :
    |vaughanVonMangoldtTypeICoeff U V n| ≤ Real.log n := by
  rw [vaughanVonMangoldtTypeICoeff_apply, abs_neg, ArithmeticFunction.mul_apply]
  calc |∑ x ∈ n.divisorsAntidiagonal,
          truncLe U Λ x.1 * truncLe V (μ : ArithmeticFunction ℝ) x.2|
      ≤ ∑ x ∈ n.divisorsAntidiagonal,
          |truncLe U Λ x.1 * truncLe V (μ : ArithmeticFunction ℝ) x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, truncLe_apply, truncLe_apply]
        have h1 : |(if x.1 ≤ U then Λ x.1 else 0)| ≤ Λ x.1 := by
          split_ifs
          · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
          · simpa only [abs_zero] using vonMangoldt_nonneg
        have h2 : |(if x.2 ≤ V then (μ x.2 : ℝ) else 0)| ≤ 1 := by
          split_ifs
          · rw [← Int.cast_abs]; exact_mod_cast (abs_moebius_le_one (n := x.2))
          · norm_num
        exact (mul_le_mul h1 h2 (abs_nonneg _) vonMangoldt_nonneg).trans_eq (mul_one _)
    _ = ∑ d ∈ n.divisors, Λ d := Nat.sum_divisorsAntidiagonal (fun d _ => Λ d)
    _ = Real.log n := vonMangoldt_sum

/-- Pointwise upper bound `|vaughanMoebiusTypeICoeff (R := ℝ) U V n| ≤ n.divisors.card`. -/
theorem abs_vaughanMoebiusTypeICoeff_le_card_divisors (U V n : ℕ) :
    |vaughanMoebiusTypeICoeff (R := ℝ) U V n| ≤ (n.divisors.card : ℝ) := by
  rw [vaughanMoebiusTypeICoeff_apply, abs_neg, ArithmeticFunction.mul_apply]
  calc |∑ x ∈ n.divisorsAntidiagonal,
          truncLe U (μ : ArithmeticFunction ℝ) x.1 *
            truncLe V (μ : ArithmeticFunction ℝ) x.2|
      ≤ ∑ x ∈ n.divisorsAntidiagonal,
          |truncLe U (μ : ArithmeticFunction ℝ) x.1 *
            truncLe V (μ : ArithmeticFunction ℝ) x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, truncLe_apply, truncLe_apply]
        have hμ : ∀ k M : ℕ, |(if k ≤ M then (μ k : ℝ) else 0)| ≤ 1 := fun k M => by
          split_ifs
          · rw [← Int.cast_abs]; exact_mod_cast (abs_moebius_le_one (n := k))
          · norm_num
        exact (mul_le_mul (hμ x.1 U) (hμ x.2 V) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = (n.divisors.card : ℝ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul,
          mul_one]

/-- Pointwise upper bound `|vaughanTypeIICoeff (R := ℝ) V k| ≤ k.divisors.card`. -/
theorem abs_vaughanTypeIICoeff_le_card_divisors (V k : ℕ) :
    |vaughanTypeIICoeff (R := ℝ) V k| ≤ (k.divisors.card : ℝ) := by
  rw [vaughanTypeIICoeff_apply, coe_zeta_mul_apply]
  calc |∑ d ∈ k.divisors, truncGt V (μ : ArithmeticFunction ℝ) d|
      ≤ ∑ d ∈ k.divisors, |truncGt V (μ : ArithmeticFunction ℝ) d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [truncGt_apply]
        split_ifs
        · rw [intCoe_apply, ← Int.cast_abs]; exact_mod_cast (abs_moebius_le_one (n := d))
        · norm_num
    _ = (k.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Vaughan's algebraic identities for `Λ` and `μ` -/

private theorem vaughan_decomp_of_mul_zeta {R : Type*} [CommRing R] (U V : ℕ)
    (f fζ : ArithmeticFunction R) (hfζ : f * (ζ : ArithmeticFunction R) = fζ) :
    f =
      truncLe U f +
        -(truncLe U f * truncLe V (μ : ArithmeticFunction R)) * (ζ : ArithmeticFunction R) +
        truncLe V (μ : ArithmeticFunction R) * fζ +
        truncGt U f * vaughanTypeIICoeff V := by
  have hL : truncGt U f = f - truncLe U f := eq_sub_of_add_eq' (truncLe_add_truncGt U f)
  have hR : vaughanTypeIICoeff (R := R) V =
      1 - (ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R) :=
    vaughanTypeIICoeff_eq_one_sub V
  rw [hL, hR]
  have hprod : (f - truncLe U f) *
        (1 - (ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R)) =
      f - truncLe U f - truncLe V (μ : ArithmeticFunction R) * fζ +
        (truncLe U f * truncLe V (μ : ArithmeticFunction R)) * (ζ : ArithmeticFunction R) := by
    calc (f - truncLe U f) *
          (1 - (ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R))
        = f - truncLe U f -
            (f * (ζ : ArithmeticFunction R)) * truncLe V (μ : ArithmeticFunction R) +
            truncLe U f *
              ((ζ : ArithmeticFunction R) * truncLe V (μ : ArithmeticFunction R)) := by ring
      _ = f - truncLe U f - truncLe V (μ : ArithmeticFunction R) * fζ +
            (truncLe U f * truncLe V (μ : ArithmeticFunction R)) *
              (ζ : ArithmeticFunction R) := by
          rw [hfζ]
          ring
  rw [hprod]
  ring

/-- Foundational algebraic step toward `#17963`: Vaughan's identity for the von Mangoldt function
`Λ` in `ArithmeticFunction ℝ` (after [Vaughan1977]; [Davenport2000]; [IwaniecKowalski2004]). -/
theorem vaughan_vonMangoldt_eq (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      truncLe U Λ +
        vaughanVonMangoldtTypeICoeff U V * (ζ : ArithmeticFunction ℝ) +
        truncLe V (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log +
        truncGt U Λ * vaughanTypeIICoeff V := by
  unfold vaughanVonMangoldtTypeICoeff
  exact vaughan_decomp_of_mul_zeta U V Λ ArithmeticFunction.log vonMangoldt_mul_zeta

theorem vaughan_vonMangoldt_apply (U V n : ℕ) :
    Λ n =
      truncLe U Λ n +
        (vaughanVonMangoldtTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) n +
        (truncLe V (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n +
        (truncGt U Λ * vaughanTypeIICoeff (R := ℝ) V) n := by
  simpa only [add_apply] using congrArg (fun F : ArithmeticFunction ℝ => F n)
    (vaughan_vonMangoldt_eq U V)

/-- Foundational algebraic step toward `#17963`: Vaughan-type identity for the Möbius function `μ`
over any commutative ring `R` (after [IwaniecKowalski2004]). -/
theorem vaughan_moebius_eq {R : Type*} [CommRing R] (U V : ℕ) :
    (μ : ArithmeticFunction R) =
      truncLe U (μ : ArithmeticFunction R) +
        truncLe V (μ : ArithmeticFunction R) +
        vaughanMoebiusTypeICoeff U V * (ζ : ArithmeticFunction R) +
        truncGt U (μ : ArithmeticFunction R) * vaughanTypeIICoeff V := by
  unfold vaughanMoebiusTypeICoeff
  refine (vaughan_decomp_of_mul_zeta U V (μ : ArithmeticFunction R) 1
    coe_moebius_mul_coe_zeta).trans ?_
  rw [mul_one]
  ring

theorem vaughan_moebius_apply {R : Type*} [CommRing R] (U V n : ℕ) :
    (μ n : R) =
      truncLe U (μ : ArithmeticFunction R) n +
        truncLe V (μ : ArithmeticFunction R) n +
        (vaughanMoebiusTypeICoeff (R := R) U V * (ζ : ArithmeticFunction R)) n +
        (truncGt U (μ : ArithmeticFunction R) * vaughanTypeIICoeff (R := R) V) n := by
  simpa only [add_apply, intCoe_apply] using congrArg (fun F : ArithmeticFunction R => F n)
    (vaughan_moebius_eq (R := R) U V)

/-! ### Heath-Brown's generalized identity -/

private theorem vaughanTypeIICoeff_pow_eq_zero_of_lt {R : Type*} [Ring R] {z K : ℕ}
    (hK : 1 ≤ K) {n : ℕ} (hn : n < (z + 1) ^ K) :
    ((vaughanTypeIICoeff (R := R) z) ^ K) n = 0 := by
  induction K, hK using Nat.le_induction generalizing n with
  | base =>
      rw [pow_one]
      exact vaughanTypeIICoeff_eq_zero_of_le (Nat.lt_succ_iff.mp (by simpa using hn))
  | succ K _ ih =>
      rw [pow_succ, ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hmem := Nat.mem_divisorsAntidiagonal.mp hx
      have hmul : x.1 * x.2 < (z + 1) ^ K * (z + 1) := by
        rw [hmem.1, ← pow_succ]
        exact hn
      have hor : x.1 < (z + 1) ^ K ∨ x.2 < z + 1 := by
        by_contra! hle
        exact absurd (Nat.mul_le_mul hle.1 hle.2) (not_le.mpr hmul)
      rcases hor with ha | hb
      · rw [ih ha, zero_mul]
      · rw [vaughanTypeIICoeff_eq_zero_of_le (Nat.lt_succ_iff.mp hb), mul_zero]

private theorem one_sub_one_sub_pow {A : Type*} [CommRing A] (x : A) (K : ℕ) :
    1 - (1 - x) ^ K =
      ∑ k ∈ Finset.Icc 1 K, ((-1 : ℤ) ^ (k - 1) * (K.choose k : ℤ)) • x ^ k := by
  have hbin : (1 - x) ^ K =
      ∑ k ∈ Finset.range (K + 1), ((-1 : ℤ) ^ k * (K.choose k : ℤ)) • x ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, zsmul_eq_mul]
    push_cast
    ring
  rw [hbin, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, one_smul]
  rw [add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ => k + 1)
    (fun k hk => Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun k _ => ?_)
  rw [Nat.add_sub_cancel, ← neg_zsmul]
  congr 1
  rw [pow_succ]
  ring

private theorem mul_vaughanTypeIICoeff_pow_eq_zero {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) {z K : ℕ} (hK : 1 ≤ K) {n : ℕ} (hn : n < (z + 1) ^ K) :
    (f * (vaughanTypeIICoeff (R := R) z) ^ K) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmem := Nat.mem_divisorsAntidiagonal.mp hx
  have hx2_le : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2) ⟨x.1, by rw [mul_comm, hmem.1]⟩
  rw [vaughanTypeIICoeff_pow_eq_zero_of_lt hK (lt_of_le_of_lt hx2_le hn), mul_zero]

/-- Foundational algebraic step toward `#17963`: Heath-Brown's generalized identity for the
Möbius function `μ` (after [HeathBrown1982]; [IwaniecKowalski2004]): for any `K ≥ 1` and
`n < (z + 1) ^ K`, `μ(n)` is an alternating combination of `(ζ ^ (k - 1) * μ_{≤z} ^ k)(n)` for
`1 ≤ k ≤ K`. -/
theorem heathBrown_moebius_eq {R : Type*} [CommRing R] (z : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {n : ℕ} (hn : n < (z + 1) ^ K) :
    (μ n : R) =
      ∑ k ∈ Finset.Icc 1 K, (-1 : R) ^ (k - 1) * (K.choose k : R) *
        ((ζ : ArithmeticFunction R) ^ (k - 1) * (truncLe z (μ : ArithmeticFunction R)) ^ k) n := by
  let M : ArithmeticFunction R := truncLe z (μ : ArithmeticFunction R)
  have hvan : ((μ : ArithmeticFunction R) * (1 - (1 - (ζ : ArithmeticFunction R) * M) ^ K)) n =
      (μ n : R) := by
    rw [mul_sub, mul_one, sub_apply, ← vaughanTypeIICoeff_eq_one_sub,
      mul_vaughanTypeIICoeff_pow_eq_zero _ hK hn, sub_zero, intCoe_apply]
  rw [← hvan, one_sub_one_sub_pow, Finset.mul_sum]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hmul : (μ : ArithmeticFunction R) * ((ζ : ArithmeticFunction R) * M) ^ k =
      (ζ : ArithmeticFunction R) ^ (k - 1) * M ^ k := by
    rw [mul_pow]
    conv_lhs =>
      enter [2, 1]
      rw [← Nat.sub_add_cancel hk1, pow_succ]
    calc (μ : ArithmeticFunction R) * ((ζ : ArithmeticFunction R) ^ (k - 1) *
            (ζ : ArithmeticFunction R) * M ^ k)
        = ((μ : ArithmeticFunction R) * (ζ : ArithmeticFunction R)) *
            (ζ : ArithmeticFunction R) ^ (k - 1) * M ^ k := by ring
      _ = (ζ : ArithmeticFunction R) ^ (k - 1) * M ^ k := by
          rw [coe_moebius_mul_coe_zeta, one_mul]
  rw [mul_smul_comm, hmul]
  change (((-1 : ℤ) ^ (k - 1) * (K.choose k : ℤ)) •
      ((ζ : ArithmeticFunction R) ^ (k - 1) * M ^ k) n) = _
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- Foundational algebraic step toward `#17963`: Heath-Brown's generalized identity for the von
Mangoldt function `Λ` (after [HeathBrown1982]; [IwaniecKowalski2004]): for any `K ≥ 1` and
`n < (z + 1) ^ K`, `Λ(n)` is an alternating combination of `(log * ζ ^ (k - 1) * μ_{≤z} ^ k)(n)`
for `1 ≤ k ≤ K`. -/
theorem heathBrown_vonMangoldt_eq (z : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {n : ℕ} (hn : n < (z + 1) ^ K) :
    Λ n =
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k - 1) * (K.choose k : ℝ) *
        (ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ (k - 1) *
          (truncLe z (μ : ArithmeticFunction ℝ)) ^ k) n := by
  let M : ArithmeticFunction ℝ := truncLe z (μ : ArithmeticFunction ℝ)
  have hconv : Λ n = ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.log x.1 * (μ x.2 : ℝ) := by
    rw [← log_mul_moebius_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    simp
  rw [hconv]
  have hsub : ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.log x.1 * (μ x.2 : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.log x.1 *
        ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k - 1) * (K.choose k : ℝ) *
          ((ζ : ArithmeticFunction ℝ) ^ (k - 1) * M ^ k) x.2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmem := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2_lt : x.2 < (z + 1) ^ K :=
      lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2) ⟨x.1, by rw [mul_comm, hmem.1]⟩)
        hn
    rw [heathBrown_moebius_eq z hK hx2_lt]
  rw [hsub]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoeff : ∀ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.log x.1 *
        ((-1 : ℝ) ^ (k - 1) * (K.choose k : ℝ) *
          ((ζ : ArithmeticFunction ℝ) ^ (k - 1) * M ^ k) x.2) =
      (-1 : ℝ) ^ (k - 1) * (K.choose k : ℝ) *
        (ArithmeticFunction.log x.1 * ((ζ : ArithmeticFunction ℝ) ^ (k - 1) * M ^ k) x.2) := by
    intro x _; ring
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, ← ArithmeticFunction.mul_apply,
    ← mul_assoc ArithmeticFunction.log, mul_assoc]

end Cslib.NumberTheory.VaughanIdentity
