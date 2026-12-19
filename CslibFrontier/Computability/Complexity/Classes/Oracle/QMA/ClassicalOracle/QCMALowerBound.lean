/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.OracleTask
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.SamplerReduction
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.SamplingBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superpolynomial Classical-Witness Lower Bound for Spectral Forrelation (Section 14)

This module instantiates the parameter hierarchy of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026], Section 14,
combining:

* the coherent `U`-only cumulative sampler reduction (`SamplerReduction.lean`, Theorem 6.2 /
  `thm:formal-removal-of-S`),
* the Strong-Yes concentration lemma (`StrongYes.lean`, Lemma 7.3 / `lem:strong-instance`), and
* the Layer-A bosonic second-quantization sampling upper bound (`SamplingBound.lean`, Theorem 9.1 /
  `thm:big-upper-bound-thm`),

to prove that every polynomial-time uniform unitary-oracle verifier family `V` using classical
witnesses fails to decide the Spectral Forrelation promise problem on infinitely many lengths `n`.

## Main results

* `Cslib.Complexity.ClassicalOracleQMA.exists_forrelation_defeating_qcma`: for every
  `V : UniformUnitaryOracleVerifierFamily`, background classical oracle `A₀`, and bound `B`, there
  exists `n > B` (`1 ≤ n`) and a promise-satisfying pair `(S, U)` at length `n` on which `V` fails
  either `2/3`-completeness or `1/3`-soundness over all classical witnesses
  ([BostanciHaferkampNirkheZhandry2026], Theorem 14.1 / `thm:qcma-lower-bound`).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 14
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Filter Cslib.BitString Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Quantum.CompressedOracle.SecondQuantization
open scoped BigOperators

/-! ### Elementary polynomial upper bounds on Layer-A degree and radius parameters -/

section ParamBounds

private theorem nat_add_one_le_two_pow (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
  have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  exact_mod_cast h

private def innerRadPoly (T E : ℕ) : ℕ :=
  2 * (1 + 32 * ((4 * (E + 2 * T + 5) + 6) * T * 32 + 1) * (E + 2 * T + 4) +
    2 * (E + 2 * T + 4)) + 1

private def outerRadPoly (T E rHi : ℕ) : ℕ :=
  2 * rHi + 2 + 2 * (32 * ((4 * (E + T + 7) + 6) * 32 + 1) * (E + T + 6) + 2 * (E + T + 6))

private theorem two_pow_mul_add_one_mul_two_pow_le (a T E : ℕ) :
    (2 : ℝ) ^ a * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + T + a) := by
  calc (2 : ℝ) ^ a * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E
      ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ T * (2 : ℝ) ^ E := by
        gcongr
        exact nat_add_one_le_two_pow T
    _ = (2 : ℝ) ^ (E + T + a) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

private theorem sandwichInnerRad_le_poly (T E : ℕ) :
    max 1 (sandwichInnerRad T ((2 : ℝ) ^ E)⁻¹) ≤ innerRadPoly T E := by
  rw [sandwichInnerRad_eq]
  have h1 : 16 * (T + 1 : ℝ) / (((2 : ℝ) ^ E)⁻¹ / (2 * (T + 1 : ℝ))) ≤
      (2 : ℝ) ^ (E + 2 * T + 5) := by
    have heq : 16 * (T + 1 : ℝ) / (((2 : ℝ) ^ E)⁻¹ / (2 * (T + 1 : ℝ))) =
        (2 : ℝ) ^ 5 * ((T + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E := by
      push_cast
      field_simp
      ring
    rw [heq]
    calc (2 : ℝ) ^ 5 * ((T + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E
        ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ T * (2 : ℝ) ^ T * (2 : ℝ) ^ E := by
          gcongr <;> exact nat_add_one_le_two_pow T
      _ = (2 : ℝ) ^ (E + 2 * T + 5) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
  have h2 : 8 * (2 : ℝ) ^ T / (((2 : ℝ) ^ E)⁻¹ / (2 * (T + 1 : ℝ))) ≤
      (2 : ℝ) ^ (E + 2 * T + 4) := by
    have heq : 8 * (2 : ℝ) ^ T / (((2 : ℝ) ^ E)⁻¹ / (2 * (T + 1 : ℝ))) =
        (2 : ℝ) ^ 4 * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (E + T) := by
      rw [pow_add]
      push_cast
      field_simp
      ring
    rw [heq]
    exact (two_pow_mul_add_one_mul_two_pow_le 4 T (E + T)).trans_eq (by congr 1; omega)
  have ha := aKrausDeg_le_of_le_two_pow (m := T) (r := 0) (M₁ := E + 2 * T + 5)
    (M₂ := E + 2 * T + 4) (by positivity) (by omega) (by omega) h1 h2
  have hmax : max 1 ((4 * (E + 2 * T + 5) + 6) * T * 32) ≤
      (4 * (E + 2 * T + 5) + 6) * T * 32 + 1 := max_le (by omega) (by omega)
  have hmul : 32 * max 1 ((4 * (E + 2 * T + 5) + 6) * T * 32) * (E + 2 * T + 4) ≤
      32 * ((4 * (E + 2 * T + 5) + 6) * T * 32 + 1) * (E + 2 * T + 4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmax)
  unfold innerRadPoly
  exact max_le (by omega) (by omega)

private theorem sandwichOuterRad_le_poly (T E : ℕ) {r rHi : ℕ} (hr : r ≤ rHi) :
    sandwichOuterRad T r ((2 : ℝ) ^ E)⁻¹ ≤ outerRadPoly T E rHi := by
  rw [sandwichOuterRad_eq]
  have h1 : 16 * ((1 : ℕ) + 1 : ℝ) / (((2 : ℝ) ^ E)⁻¹ / (4 * (T + 1 : ℝ))) ≤
      (2 : ℝ) ^ (E + T + 7) := by
    have heq : 16 * ((1 : ℕ) + 1 : ℝ) / (((2 : ℝ) ^ E)⁻¹ / (4 * (T + 1 : ℝ))) =
        (2 : ℝ) ^ 7 * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E := by
      push_cast
      field_simp
      ring
    rw [heq]
    exact two_pow_mul_add_one_mul_two_pow_le 7 T E
  have h2 : 8 * (2 : ℝ) ^ 1 / (((2 : ℝ) ^ E)⁻¹ / (4 * (T + 1 : ℝ))) ≤
      (2 : ℝ) ^ (E + T + 6) := by
    have heq : 8 * (2 : ℝ) ^ 1 / (((2 : ℝ) ^ E)⁻¹ / (4 * (T + 1 : ℝ))) =
        (2 : ℝ) ^ 6 * ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E := by
      push_cast
      field_simp
      ring
    rw [heq]
    exact two_pow_mul_add_one_mul_two_pow_le 6 T E
  have ha := aKrausDeg_le_of_le_two_pow (m := 1) (r := r) (M₁ := E + T + 7)
    (M₂ := E + T + 6) (by positivity) (by omega) (by omega) h1 h2
  have hmax : max 1 ((4 * (E + T + 7) + 6) * 1 * 32) ≤ (4 * (E + T + 7) + 6) * 32 + 1 :=
    max_le (by omega) (by omega)
  have hmul : 32 * max 1 ((4 * (E + T + 7) + 6) * 1 * 32) * (E + T + 6) ≤
      32 * ((4 * (E + T + 7) + 6) * 32 + 1) * (E + T + 6) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hmax)
  unfold outerRadPoly
  omega

private theorem choose_add_sub_one_le_pow {T o : ℕ} (hT : 1 ≤ T) :
    (Nat.choose (T + o) (T - 1) : ℝ) ≤ ((T + o : ℕ) : ℝ) ^ (o + 1) := by
  have hsymm : Nat.choose (T + o) (T - 1) = Nat.choose (T + o) (o + 1) := by
    rw [← Nat.choose_symm (by omega : T - 1 ≤ T + o)]
    congr 1; omega
  rw [hsymm]
  exact_mod_cast Nat.choose_le_pow (T + o) (o + 1)

private theorem sqrt_two_pow_mul_two (m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
  have hsq : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  rw [← hsq, Real.sqrt_sq (by positivity)]

private theorem qecStepRate_concrete_le (k R : ℕ) :
    qecStepRate (1 / 10) R (2 ^ (16 * k)) ≤ ((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := by
  have hsqrtℓ : Real.sqrt (((2 ^ (16 * k) : ℕ) : ℝ)) = (2 : ℝ) ^ (8 * k) := by
    simpa [show 2 * (8 * k) = 16 * k by omega] using sqrt_two_pow_mul_two (8 * k)
  have hinner :
      (1 / 10 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (((2 ^ (16 * k) : ℕ) : ℝ)) ≤
        (((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 4 := by
    rw [hsqrtℓ, div_pow, ← pow_mul, show 2 * k * 4 = 8 * k by omega]
    have hnn : (0 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (8 * k) := by positivity
    linarith [show (1 / 10 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (8 * k) =
        (1 / 10 : ℝ) * (((R + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (8 * k)) by ring]
  have h1 : Real.sqrt ((1 / 10 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4 /
        Real.sqrt (((2 ^ (16 * k) : ℕ) : ℝ))) ≤
      (((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 := by
    calc Real.sqrt ((1 / 10 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4 /
            Real.sqrt (((2 ^ (16 * k) : ℕ) : ℝ)))
        ≤ Real.sqrt ((((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 4) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (((((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2) ^ 2) := by ring_nf
      _ = (((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 := Real.sqrt_sq (by positivity)
  calc qecStepRate (1 / 10) R (2 ^ (16 * k))
      ≤ Real.sqrt ((((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := Real.sqrt_sq (by positivity)

private theorem strongWeight_not_isStrongYes_le_half {k v : ℕ} (hk : 1 ≤ k)
    (hv : 100 * v ≤ 2 ^ (16 * k)) :
    ∑ s : Sym (BitString (160 * k)) (2 ^ (16 * k)), ∑ u : BitString (160 * k) → Bool,
      (by classical exact
        if ¬IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) (160 * k) (2 ^ (16 * k)) s u
        else (0 : ℝ)) ≤ (1 / 2 : ℝ) := by
  have h500 : 500 ≤ 2 ^ (16 * k) := by
    calc 500 ≤ 2 ^ 16 := by norm_num
      _ ≤ 2 ^ (16 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (strongWeight_not_isStrongYes_concrete_le h500 hv).trans ?_
  have hpow6 : (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 6 / (2 : ℝ) ^ (160 * k) ≤ 1 / 4 := by
    have heq : (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 6 / (2 : ℝ) ^ (160 * k) =
        ((2 : ℝ) ^ (64 * k))⁻¹ := by
      push_cast
      rw [← pow_mul, show 16 * k * 6 = 96 * k by omega,
        show 160 * k = 96 * k + 64 * k by omega, pow_add]
      field_simp
    rw [heq, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 / 4 : ℝ))⁻¹ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (64 * k) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 64 * k)
  have hexp_term :
      2 * (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 2 *
        Real.exp (-((2 : ℝ) ^ (160 * k) / (2000000 * (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 2))) ≤
      1 / 4 := by
    set X : ℝ := (2 : ℝ) ^ (160 * k) / (2000000 * (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 2)
    have hXpos : 0 < X := by positivity
    have hexp_inv : Real.exp (-X) ≤ X⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hXpos (by linarith [Real.add_one_le_exp X])
    have hXeq : X = (2 : ℝ) ^ (128 * k) / 2000000 := by
      simp only [X]; push_cast
      rw [← pow_mul, show 16 * k * 2 = 32 * k by omega,
        show 160 * k = 32 * k + 128 * k by omega, pow_add]
      field_simp
    calc 2 * (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 2 * Real.exp (-X)
        ≤ 2 * (((2 ^ (16 * k) : ℕ) : ℝ)) ^ 2 * X⁻¹ := by gcongr
      _ = 4000000 / (2 : ℝ) ^ (96 * k) := by
          rw [hXeq]; push_cast
          rw [← pow_mul, show 16 * k * 2 = 32 * k by omega,
            show 128 * k = 32 * k + 96 * k by omega, pow_add]
          field_simp; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h24 : (4000000 : ℝ) * 4 ≤ (2 : ℝ) ^ 24 := by norm_num
          have h96 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (96 * k) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 24 ≤ 96 * k)
          linarith
  linarith

end ParamBounds

/-! ### Asymptotic contradiction and Theorem 14.1 -/

section AsymptoticContradiction

private theorem exists_stage_k (V : UniformUnitaryOracleVerifierFamily) (B : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ B < 160 * k ∧
      let n := 160 * k
      let T := (V.description n).instructions.countP UnitaryOracleGateCode.isQuery
      let q := (V.description n).witnessLength
      let o := q + 1
      let v := 4 * o
      let Ttot := v * T + 1
      let E := k * v + (n + 2) * Ttot
      let rHi := innerRadPoly Ttot E
      let RHi := outerRadPoly Ttot E rHi
      100 * v + rHi + (RHi + 1) +
        1728 * T ^ 2 * v * (rHi + 1) ^ 3 +
        24 * (36 * T ^ 2) ^ 4 * (32 * (Ttot + o) * (RHi + 1)) ^ 2 < 2 ^ k := by
  obtain ⟨c, d, hpoly⟩ := V.exists_poly_bound
  let p : ℕ → ℕ := fun k => c * (160 * k + 1) ^ d
  let oP : ℕ → ℕ := fun k => p k + 1
  let vP : ℕ → ℕ := fun k => 4 * oP k
  let TtotP : ℕ → ℕ := fun k => vP k * p k + 1
  let EP : ℕ → ℕ := fun k => k * vP k + (160 * k + 2) * TtotP k
  let rHiP : ℕ → ℕ := fun k => innerRadPoly (TtotP k) (EP k)
  let RHiP : ℕ → ℕ := fun k => outerRadPoly (TtotP k) (EP k) (rHiP k)
  let g : ℕ → ℕ := fun k =>
    100 * vP k + rHiP k + (RHiP k + 1) +
      1728 * p k ^ 2 * vP k * (rHiP k + 1) ^ 3 +
      24 * (36 * p k ^ 2) ^ 4 * (32 * (TtotP k + oP k) * (RHiP k + 1)) ^ 2
  have hg : Cslib.PolynomiallyBounded g := by
    dsimp only [g, RHiP, rHiP, outerRadPoly, innerRadPoly, EP, TtotP, vP, oP, p]
    fun_prop
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hg.eventually_lt_two_pow
  let k := max (max 1 (B + 1)) K₀
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 (B + 1)) (le_max_left _ K₀)
  have hkB : B < 160 * k := by
    have : B + 1 ≤ k := le_trans (le_max_right 1 (B + 1)) (le_max_left _ K₀)
    omega
  refine ⟨k, hk1, hkB, ?_⟩
  have hgk : g k < 2 ^ k := hK₀ k (le_max_right _ K₀)
  have hbd := hpoly (160 * k)
  set T := (V.description (160 * k)).instructions.countP UnitaryOracleGateCode.isQuery
  set q := (V.description (160 * k)).witnessLength
  have hT : T ≤ p k := List.countP_le_length.trans (by dsimp only [p]; omega)
  have hq : q ≤ p k := by dsimp only [p]; omega
  have ho : q + 1 ≤ oP k := Nat.add_le_add_right hq 1
  have hv : 4 * (q + 1) ≤ vP k := Nat.mul_le_mul_left 4 ho
  have hTtot : 4 * (q + 1) * T + 1 ≤ TtotP k := Nat.add_le_add_right (Nat.mul_le_mul hv hT) 1
  have hE : k * (4 * (q + 1)) + (160 * k + 2) * (4 * (q + 1) * T + 1) ≤ EP k :=
    Nat.add_le_add (Nat.mul_le_mul_left k hv) (Nat.mul_le_mul_left _ hTtot)
  have hr : innerRadPoly (4 * (q + 1) * T + 1)
      (k * (4 * (q + 1)) + (160 * k + 2) * (4 * (q + 1) * T + 1)) ≤ rHiP k := by
    dsimp only [rHiP, innerRadPoly]; gcongr
  have hR : outerRadPoly (4 * (q + 1) * T + 1)
      (k * (4 * (q + 1)) + (160 * k + 2) * (4 * (q + 1) * T + 1))
      (innerRadPoly (4 * (q + 1) * T + 1)
        (k * (4 * (q + 1)) + (160 * k + 2) * (4 * (q + 1) * T + 1))) ≤ RHiP k := by
    dsimp only [RHiP, outerRadPoly]; gcongr
  refine lt_of_le_of_lt ?_ hgk
  dsimp only [g]
  gcongr

private theorem twelve_mul_two_pow_le {o v : ℕ} (ho : 1 ≤ o) (hov : o ≤ v) :
    (12 : ℝ) * (2 : ℝ) ^ o ≤ (24 : ℝ) ^ v := by
  calc (12 : ℝ) * (2 : ℝ) ^ o ≤ (12 : ℝ) ^ v * (2 : ℝ) ^ v :=
        mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
          (pow_le_pow_right₀ (by norm_num) hov) (by positivity) (by positivity)
    _ = (24 : ℝ) ^ v := by rw [← mul_pow]; norm_num

private theorem sampler_termA_lt {k T q r : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hA_nat : 1728 * T ^ 2 * (4 * (q + 1)) * (r + 1) ^ 3 < 2 ^ k) :
    let n : ℕ := 160 * k
    let ℓ : ℕ := 2 ^ (16 * k)
    let o : ℕ := q + 1
    let v : ℕ := 4 * o
    4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
      Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v <
      (((2 : ℝ) ^ o)⁻¹ * ((36 * (T : ℝ) ^ 2)⁻¹) ^ v) / 3 := by
  intro n ℓ o v
  have hsqrt_ratio :
      Real.sqrt (ℓ : ℝ) / Real.sqrt (Real.sqrt ((2 : ℝ) ^ n)) = ((2 : ℝ) ^ (32 * k))⁻¹ := by
    have h1 : Real.sqrt (ℓ : ℝ) = (2 : ℝ) ^ (8 * k) := by
      simpa [ℓ, show 2 * (8 * k) = 16 * k by omega] using sqrt_two_pow_mul_two (8 * k)
    have h2 : Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ (80 * k) := by
      simpa [n, show 2 * (80 * k) = 160 * k by omega] using sqrt_two_pow_mul_two (80 * k)
    have h3 : Real.sqrt ((2 : ℝ) ^ (80 * k)) = (2 : ℝ) ^ (40 * k) := by
      simpa [show 2 * (40 * k) = 80 * k by omega] using sqrt_two_pow_mul_two (40 * k)
    rw [h1, h2, h3, show 40 * k = 8 * k + 32 * k by omega, pow_add]
    field_simp
  have hA_r : 1728 * (T : ℝ) ^ 2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 < (2 : ℝ) ^ k := by
    exact_mod_cast hA_nat
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (32 * k) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 32 * k)
  have hbase :
      24 * (36 * (T : ℝ) ^ 2) *
        (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by positivity)]
    linarith
  have hpow_lt :
      (24 * (36 * (T : ℝ) ^ 2) *
        (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k))) ^ v < 1 := by
    calc _ < 1 ^ v := pow_lt_pow_left₀ hbase (by positivity) (by dsimp only [v, o]; omega)
      _ = 1 := one_pow v
  have hprod :
      (12 * (2 : ℝ) ^ o) * ((36 * (T : ℝ) ^ 2) *
        (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k))) ^ v < 1 := by
    calc _ ≤ (24 : ℝ) ^ v * ((36 * (T : ℝ) ^ 2) *
            (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k))) ^ v := by
          gcongr
          exact twelve_mul_two_pow_le (by dsimp only [o]; omega) (by dsimp only [o, v]; omega)
      _ = (24 * (36 * (T : ℝ) ^ 2) *
            (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k))) ^ v := by
          rw [← mul_pow, ← mul_assoc]
      _ < 1 := hpow_lt
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v := by positivity
  rw [mul_div_assoc, hsqrt_ratio, ← div_eq_mul_inv, lt_div_iff₀ (by norm_num), inv_pow, ← mul_inv,
    ← one_div, lt_div_iff₀ hpos_rhs]
  calc 4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k)) ^ v * 3 *
        ((2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v)
      = (12 * (2 : ℝ) ^ o) * ((36 * (T : ℝ) ^ 2) *
          (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (32 * k))) ^ v := by
        rw [mul_pow (36 * (T : ℝ) ^ 2)]
        ring
    _ < 1 := hprod

private theorem sampler_termIota_lt {k T q : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hI_nat : 864 * T ^ 2 < 2 ^ k) :
    let o := q + 1
    let v := 4 * o
    4 * (((2 : ℝ) ^ (k * v))⁻¹) ^ 2 < (((2 : ℝ) ^ o)⁻¹ * ((36 * (T : ℝ) ^ 2)⁻¹) ^ v) / 3 := by
  intro o v
  have hI_r : 864 * (T : ℝ) ^ 2 < (2 : ℝ) ^ k := by exact_mod_cast hI_nat
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 2 * k)
  have hbase : 24 * (36 * (T : ℝ) ^ 2) / (2 : ℝ) ^ (2 * k) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hpow_lt : (24 * (36 * (T : ℝ) ^ 2) / (2 : ℝ) ^ (2 * k)) ^ v < 1 := by
    calc _ < 1 ^ v := pow_lt_pow_left₀ hbase (by positivity) (by dsimp only [v, o]; omega)
      _ = 1 := one_pow v
  have hiota_sq : (((2 : ℝ) ^ (k * v))⁻¹) ^ 2 = (((2 : ℝ) ^ (2 * k))⁻¹) ^ v := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v := by positivity
  rw [hiota_sq, lt_div_iff₀ (by norm_num)]
  conv_rhs => rw [inv_pow, ← mul_inv, ← one_div]
  rw [lt_div_iff₀ hpos_rhs]
  calc 4 * (((2 : ℝ) ^ (2 * k))⁻¹) ^ v * 3 * ((2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v)
      = (12 * (2 : ℝ) ^ o) * ((36 * (T : ℝ) ^ 2) / (2 : ℝ) ^ (2 * k)) ^ v := by
        rw [div_pow, inv_pow]; ring
    _ ≤ (24 : ℝ) ^ v * ((36 * (T : ℝ) ^ 2) / (2 : ℝ) ^ (2 * k)) ^ v := by
        gcongr; exact twelve_mul_two_pow_le (by dsimp only [o]; omega) (by dsimp only [o, v]; omega)
    _ = (24 * (36 * (T : ℝ) ^ 2) / (2 : ℝ) ^ (2 * k)) ^ v := by
        rw [← mul_pow]; congr 1; ring
    _ < 1 := hpow_lt

private theorem sampler_termB_lt {k T q R : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hB_nat : 24 * (36 * T ^ 2) ^ 4 * (32 * ((4 * (q + 1) * T + 1) + (q + 1)) * (R + 1)) ^ 2 <
      2 ^ k) :
    let ℓ := 2 ^ (16 * k)
    let o := q + 1
    let v := 4 * o
    let Ttot := v * T + 1
    4 * ((Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
      (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)) ^ 2 <
      (((2 : ℝ) ^ o)⁻¹ * ((36 * (T : ℝ) ^ 2)⁻¹) ^ v) / 3 := by
  intro ℓ o v Ttot
  set M : ℝ := 32 * ((Ttot + o : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ)
  have hTtot_ge : 1 ≤ Ttot := by dsimp only [Ttot]; omega
  have hB_le :
      (Nat.choose (Ttot + o) (Ttot - 1) : ℝ) * (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1) ≤
        (M / (2 : ℝ) ^ (2 * k)) ^ (o + 1) := by
    calc (Nat.choose (Ttot + o) (Ttot - 1) : ℝ) * (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)
        ≤ ((Ttot + o : ℕ) : ℝ) ^ (o + 1) *
            (32 * (((R + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k))) ^ (o + 1) :=
          mul_le_mul (choose_add_sub_one_le_pow hTtot_ge)
            (pow_le_pow_left₀ (mul_nonneg (by norm_num) (qecStepRate_nonneg _ _ _))
              (mul_le_mul_of_nonneg_left (qecStepRate_concrete_le k R) (by norm_num)) _)
            (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg _ _ _)) _) (by positivity)
      _ = (M / (2 : ℝ) ^ (2 * k)) ^ (o + 1) := by
          rw [← mul_pow]
          congr 1
          dsimp only [M]
          ring
  have hB_r : 24 * (36 * (T : ℝ) ^ 2) ^ 4 * M ^ 2 < (2 : ℝ) ^ k := by
    dsimp only [M, Ttot, v, o]
    exact_mod_cast hB_nat
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * k) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 4 * k)
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTge : (1 : ℝ) ≤ (36 * (T : ℝ) ^ 2) ^ 4 := one_le_pow₀ (by nlinarith)
  have hfac1 : 2 * (36 * (T : ℝ) ^ 2) ^ 4 * M ^ 2 / (2 : ℝ) ^ (4 * k) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg M]
  have hfac2 : 12 * M ^ 2 / (2 : ℝ) ^ (4 * k) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg M]
  have hpow_o : (2 * (36 * (T : ℝ) ^ 2) ^ 4 * M ^ 2 / (2 : ℝ) ^ (4 * k)) ^ o < 1 := by
    calc _ < 1 ^ o := pow_lt_pow_left₀ hfac1 (by positivity) (by dsimp only [o]; omega)
      _ = 1 := one_pow o
  have hB_sq :
      4 * ((Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
        (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)) ^ 2 ≤
      4 * ((M / (2 : ℝ) ^ (2 * k)) ^ (o + 1)) ^ 2 := by
    gcongr
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by norm_num)
      (qecStepRate_nonneg _ _ _)) _)
  refine lt_of_le_of_lt hB_sq ?_
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v := by positivity
  rw [lt_div_iff₀ (by norm_num), inv_pow, ← mul_inv, ← one_div, lt_div_iff₀ hpos_rhs]
  have hexp4 : ((2 : ℝ) ^ (2 * k)) ^ 2 = (2 : ℝ) ^ (4 * k) := by
    rw [← pow_mul]
    congr 1
    omega
  have hv_eq : (36 * (T : ℝ) ^ 2) ^ v = ((36 * (T : ℝ) ^ 2) ^ 4) ^ o := by
    rw [show v = 4 * o from rfl, pow_mul]
  have hMpow : ((M / (2 : ℝ) ^ (2 * k)) ^ (o + 1)) ^ 2 =
      (M ^ 2 / (2 : ℝ) ^ (4 * k)) * (M ^ 2 / (2 : ℝ) ^ (4 * k)) ^ o := by
    rw [← pow_mul, mul_comm (o + 1) 2, pow_mul, div_pow, hexp4, pow_succ']
  calc 4 * ((M / (2 : ℝ) ^ (2 * k)) ^ (o + 1)) ^ 2 * 3 *
          ((2 : ℝ) ^ o * (36 * (T : ℝ) ^ 2) ^ v)
      = (12 * M ^ 2 / (2 : ℝ) ^ (4 * k)) *
          (2 * (36 * (T : ℝ) ^ 2) ^ 4 * M ^ 2 / (2 : ℝ) ^ (4 * k)) ^ o := by
        rw [hv_eq, hMpow]
        generalize (36 * (T : ℝ) ^ 2) ^ 4 = A
        generalize M ^ 2 = B
        generalize (2 : ℝ) ^ (4 * k) = D
        rw [div_pow, div_pow, mul_pow, mul_pow]
        ring
    _ < 1 * 1 := mul_lt_mul'' hfac2 hpow_o (by positivity) (by positivity)
    _ = 1 := one_mul 1

private theorem sampler_bounds_contradiction {k T q r R : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hdom :
      let o := q + 1
      let v := 4 * o
      let Ttot := v * T + 1
      100 * v + r + (R + 1) +
        1728 * T ^ 2 * v * (r + 1) ^ 3 +
        24 * (36 * T ^ 2) ^ 4 * (32 * (Ttot + o) * (R + 1)) ^ 2 < 2 ^ k) :
    let n : ℕ := 160 * k
    let ℓ : ℕ := 2 ^ (16 * k)
    let o : ℕ := q + 1
    let v : ℕ := 4 * o
    let Ttot : ℕ := v * T + 1
    let ι : ℝ := ((2 : ℝ) ^ (k * v))⁻¹
    4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
          Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v +
      2 * (ι + (Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
        (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)) ^ 2 <
      (1 / 2 : ℝ) * (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v) := by
  dsimp only at hdom
  intro n ℓ o v Ttot ι
  have hLHS_eq : (1 / 2 : ℝ) * (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v) =
      ((2 : ℝ) ^ o)⁻¹ * ((36 * (T : ℝ) ^ 2)⁻¹) ^ v := by
    simp only [o, pow_succ, one_div]; ring
  rw [hLHS_eq]
  have hA := sampler_termA_lt (T := T) (q := q) (r := r) hk hT (by omega)
  have hI_nat : 864 * T ^ 2 < 2 ^ k := by
    have h1 : 1 ≤ 4 * (q + 1) * (r + 1) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    have h2 : 864 * T ^ 2 ≤ 1728 * T ^ 2 * (4 * (q + 1)) * (r + 1) ^ 3 := by
      calc 864 * T ^ 2 ≤ 1728 * T ^ 2 := by omega
        _ = 1728 * T ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ 1728 * T ^ 2 * (4 * (q + 1) * (r + 1) ^ 3) := Nat.mul_le_mul_left _ h1
        _ = 1728 * T ^ 2 * (4 * (q + 1)) * (r + 1) ^ 3 := by ring
    omega
  have hI := sampler_termIota_lt (q := q) hk hT hI_nat
  have hB := sampler_termB_lt (q := q) (R := R) hk hT (by omega)
  have hsq_add :
      2 * (ι + (Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
        (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)) ^ 2 ≤
      4 * ι ^ 2 +
        4 * ((Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
          (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1)) ^ 2 := by
    nlinarith [sq_nonneg (ι - (Nat.choose (Ttot + o) (Ttot - 1) : ℝ) *
      (32 * qecStepRate (1 / 10) R ℓ) ^ (o + 1))]
  linarith

private theorem acceptProb_plantSU_ket_eq_norm_sq_runSU (V : UniformUnitaryOracleVerifierFamily)
    (A₀ : Set (List Bool)) {n : ℕ} (x : List Bool) (hxlen : x.length = n)
    (S U : BitString n → Bool)
    (w : Fin (V.description x.length).witnessLength → Bool) :
    V.acceptProb (languageUnitaryOracle (plantSU A₀ n S U)) x (ket w) =
      ‖(liftAccProj n (V.description n).width).toEuclideanLin
        (runSU (compileCircuit A₀ n (V.description n).width (V.description n).instructions) S U
          (liftVec n (ket (glue (V.witnessQubits n)
            (fun i => w (i.cast (congrArg (fun k => (V.description k).witnessLength) hxlen.symm)))
            (inputState (V.description n).width x)))))‖ ^ 2 := by
  subst hxlen
  have h1 := acceptProb_plantSU_eq_norm_sq_runSU V A₀ x.length x S U (ket w)
  simpa [UniformUnitaryOracleVerifierFamily.initialState, embedState_ket] using h1

private theorem expected_sampler_lower_bound {k : ℕ} (hk1 : 1 ≤ k)
    (V : UniformUnitaryOracleVerifierFamily) (A₀ : Set (List Bool))
    (hT1 : 1 ≤ (V.description (160 * k)).instructions.countP UnitaryOracleGateCode.isQuery)
    (hvℓ : 100 * (4 * ((V.description (160 * k)).witnessLength + 1)) ≤ 2 ^ (16 * k))
    (hAll : ∀ S U : BitString (160 * k) → Bool,
      (IsAtLeastForrelated (59 / 100) S U ∨ IsAtMostForrelated (57 / 100) S U) →
      (IsAtLeastForrelated (59 / 100) S U →
        ∃ w : Fin (V.description (List.replicate (160 * k) true).length).witnessLength → Bool,
          2 / 3 ≤ V.acceptProb (languageUnitaryOracle (plantSU A₀ (160 * k) S U))
            (List.replicate (160 * k) true) (ket w)) ∧
      (IsAtMostForrelated (57 / 100) S U →
        ∀ w : Fin (V.description (List.replicate (160 * k) true).length).witnessLength → Bool,
          V.acceptProb (languageUnitaryOracle (plantSU A₀ (160 * k) S U))
            (List.replicate (160 * k) true) (ket w) ≤ 1 / 3)) :
    let n := 160 * k
    let T := (V.description n).instructions.countP UnitaryOracleGateCode.isQuery
    let q := (V.description n).witnessLength
    let m := (V.description n).width
    let v := 4 * (q + 1)
    let ℓ := 2 ^ (16 * k)
    let Ttot := v * T + 1
    let C := compileCircuit A₀ n m (V.description n).instructions
    let hTq : C.queries = T :=
      compileCircuit_queries_eq A₀ n m _ (V.wellFormed n).instructions
    let initZ : (Fin q → Bool) → Fin m → Bool :=
      fun w => glue (V.witnessQubits n) w (inputState m (List.replicate n true))
    (1 / 2 : ℝ) * (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v) ≤
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight (1 / 10) n ℓ s u *
          ‖(succProjAt s cumGuesses).toEuclideanLin
            (runQueryAlg Ttot (fun t => cumStepU C hTq hT1 initZ t * flipControlPhase)
              (classicalPhaseOracle u) (cumInitState n m q T v))‖ ^ 2 := by
  classical
  intro n T q m v ℓ Ttot C hTq initZ
  have hxlen : (List.replicate n true).length = n := List.length_replicate
  have hwlen : (V.description (List.replicate n true).length).witnessLength = q :=
    congrArg (fun k => (V.description k).witnessLength) hxlen
  have hgood (s : Sym (BitString n) ℓ) (u : BitString n → Bool)
      (hs : IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u)) :
      ((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v ≤
        ‖(succProjAt s cumGuesses).toEuclideanLin
          (runQueryAlg Ttot (fun t => cumStepU C hTq hT1 initZ t * flipControlPhase)
            (classicalPhaseOracle u) (cumInitState n m q T v))‖ ^ 2 := by
    apply cumulative_sampler_lower_bound C hTq hT1 initZ s u
    · obtain ⟨w₀, hw₀⟩ := (hAll (symIndicator s) (strongUSet u) (Or.inl hs.1)).1 hs.1
      refine ⟨fun i => w₀ (i.cast hwlen.symm), ?_⟩
      rwa [← acceptProb_plantSU_ket_eq_norm_sq_runSU V A₀ (List.replicate n true) hxlen]
    · intro Δ hsub hcard w
      have hnoΔ := (hAll Δ (strongUSet u) (Or.inr (hs.2 Δ hsub hcard))).2 (hs.2 Δ hsub hcard)
        (fun i => w (i.cast hwlen))
      have hrew := acceptProb_plantSU_ket_eq_norm_sq_runSU V A₀ (List.replicate n true) hxlen
        Δ (strongUSet u) (fun i => w (i.cast hwlen))
      have hcast_id : (fun i : Fin q => w ((i.cast hwlen.symm).cast hwlen)) = w := by
        funext i; congr 1
      rw [hcast_id] at hrew
      rwa [← hrew]
  have hbad := strongWeight_not_isStrongYes_le_half hk1 hvℓ
  have hgood_wt :
      (1 / 2 : ℝ) ≤ ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        if IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) n ℓ s u else 0 := by
    have hsplit :
        (∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
          if IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
            strongWeight (1 / 10) n ℓ s u else 0) +
        (∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
          if ¬IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
            strongWeight (1 / 10) n ℓ s u else 0) = 1 := by
      conv_rhs => rw [← sum_strongWeight (1 / 10) n ℓ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u)
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
      · rw [ite_eq_right h, ite_eq_left h, zero_add]
    linarith
  calc (1 / 2 : ℝ) * (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v)
      ≤ (∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
          if IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
            strongWeight (1 / 10) n ℓ s u else 0) *
          (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v) :=
        mul_le_mul_of_nonneg_right hgood_wt (by positivity)
    _ = ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
          (if IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
            strongWeight (1 / 10) n ℓ s u * (((2 : ℝ) ^ q)⁻¹ * (1 / (36 * (T : ℝ) ^ 2)) ^ v)
          else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ => ?_
        split_ifs with hs
        · exact mul_le_mul_of_nonneg_left (hgood s u hs) (strongWeight_nonneg (by norm_num) ..)
        · exact mul_nonneg (strongWeight_nonneg (by norm_num) ..) (sq_nonneg _)

/-- **Theorem 14.1 (`thm:qcma-lower-bound` / `QCMA` Lower Bound)**: for every polynomial-time
uniform unitary-oracle verifier family `V`, background oracle `A₀`, and bound `B`, there exists a
length `n > B` (`1 ≤ n`) and a promise-satisfying pair `(S, U)` at length `n` that defeats `V` on
all classical witnesses ([BostanciHaferkampNirkheZhandry2026], Theorem 14.1). -/
theorem exists_forrelation_defeating_qcma (V : UniformUnitaryOracleVerifierFamily)
    (A₀ : Set (List Bool)) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 1 ≤ n ∧
      ∃ S U : BitString n → Bool,
        (IsAtLeastForrelated (59 / 100) S U ∨ IsAtMostForrelated (57 / 100) S U) ∧
        ¬((IsAtLeastForrelated (59 / 100) S U →
            ∃ w : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
              2 / 3 ≤ V.acceptProb (languageUnitaryOracle (plantSU A₀ n S U))
                (List.replicate n true) (ket w)) ∧
          (IsAtMostForrelated (57 / 100) S U →
            ∀ w : Fin (V.description (List.replicate n true).length).witnessLength → Bool,
              V.acceptProb (languageUnitaryOracle (plantSU A₀ n S U))
                (List.replicate n true) (ket w) ≤ 1 / 3)) := by
  obtain ⟨k, hk1, hkB, hdom⟩ := exists_stage_k V B
  set n := 160 * k
  set x : List Bool := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  set T := (V.description n).instructions.countP UnitaryOracleGateCode.isQuery
  refine ⟨n, hkB, by omega, ?_⟩
  by_cases hT0 : T = 0
  · by_cases hacc : ∃ w : Fin (V.description x.length).witnessLength → Bool,
        (2 / 3 : ℝ) ≤ V.acceptProb
          (languageUnitaryOracle (plantSU A₀ n (fun _ => true) (fun _ => true))) x (ket w)
    · obtain ⟨w, hw⟩ := hacc
      refine ⟨fun _ => false, fun _ => false, Or.inr (isAtMostForrelated_false (by norm_num) _),
        fun ⟨_, hno⟩ => ?_⟩
      have hind := acceptProb_plantSU_indep_of_queryCount_zero V A₀ n x
        (by rw [hxlen]; exact hT0)
        (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => false) (ket w)
      have hle := hno (isAtMostForrelated_false (by norm_num) _) w
      linarith
    · refine ⟨fun _ => true, fun _ => true, Or.inl (isAtLeastForrelated_true (by norm_num)),
        fun ⟨hyes, _⟩ => hacc (hyes (isAtLeastForrelated_true (by norm_num)))⟩
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    by_contra hAll
    push Not at hAll
    set q := (V.description n).witnessLength
    set m := (V.description n).width
    set o := q + 1
    set v := 4 * o
    set ℓ := 2 ^ (16 * k)
    set Ttot := v * T + 1
    set E := k * v + (n + 2) * Ttot
    set ι : ℝ := ((2 : ℝ) ^ (k * v))⁻¹
    set ε : ℝ := ι / (2 : ℝ) ^ ((n + 2) * Ttot)
    have hε_eq : ε = ((2 : ℝ) ^ E)⁻¹ := by
      simp only [ε, ι, E, pow_add]
      field_simp
    set r := max 1 (sandwichInnerRad Ttot ε)
    set R := sandwichOuterRad Ttot r ε
    have hr_le : r ≤ innerRadPoly Ttot E := by
      rw [show r = max 1 (sandwichInnerRad Ttot ((2 : ℝ) ^ E)⁻¹) by rw [← hε_eq]]
      exact sandwichInnerRad_le_poly Ttot E
    have hR_le : R ≤ outerRadPoly Ttot E (innerRadPoly Ttot E) := by
      rw [show R = sandwichOuterRad Ttot r ((2 : ℝ) ^ E)⁻¹ by rw [← hε_eq]]
      exact sandwichOuterRad_le_poly Ttot E hr_le
    have hdom_rR :
        100 * v + r + (R + 1) +
          1728 * T ^ 2 * v * (r + 1) ^ 3 +
          24 * (36 * T ^ 2) ^ 4 * (32 * (Ttot + o) * (R + 1)) ^ 2 < 2 ^ k := by
      refine lt_of_le_of_lt ?_ hdom
      gcongr
    let C := compileCircuit A₀ n m (V.description n).instructions
    have hTq : C.queries = T :=
      compileCircuit_queries_eq A₀ n m _ (V.wellFormed n).instructions
    let initZ : (Fin q → Bool) → Fin m → Bool :=
      fun w => glue (V.witnessQubits n) w (inputState m x)
    have hvℓ : 100 * v ≤ ℓ := (show 100 * v ≤ 2 ^ k by omega).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 16 * k))
    have hLB := expected_sampler_lower_bound hk1 V A₀ hT1 hvℓ hAll
    have hrℓ : r ≤ ℓ := (show r ≤ 2 ^ k by omega).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 16 * k))
    have hℓN : 4 * ℓ ≤ 2 ^ n := by
      have h4 : 4 * 2 ^ (16 * k) = 2 ^ (16 * k + 2) := by
        rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
      rw [show ℓ = 2 ^ (16 * k) from rfl, h4]
      exact Nat.pow_le_pow_right (by norm_num) (by omega : 16 * k + 2 ≤ 160 * k)
    have hsmall : (1 / 10 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2 := by
      have hsqrtℓ : Real.sqrt (ℓ : ℝ) = (2 : ℝ) ^ (8 * k) := by
        simpa [ℓ, show 2 * (8 * k) = 16 * k by omega] using sqrt_two_pow_mul_two (8 * k)
      have hRlt : ((R + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
        exact_mod_cast (show R + 1 ≤ 2 ^ k by omega).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 2 * k))
      rw [hsqrtℓ, div_le_iff₀ (by positivity)]
      have hpow4 : ((R + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (8 * k) := by
        calc ((R + 1 : ℕ) : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (2 * k)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hRlt 4
          _ = (2 : ℝ) ^ (8 * k) := by
              rw [← pow_mul]
              congr 1
              omega
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (8 * k) := by positivity
      linarith
    have hUB := expected_sample_distinct_prob_le (n := n) (ℓ := ℓ) (v := v) (T := Ttot)
      (r := r) (R := R) (o := o) (by omega) (le_max_left 1 _) hrℓ hℓN (by omega) le_rfl
      (κ := 1 / 10) (ι := ι) (by norm_num) (by norm_num) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hsmall (le_max_right 1 _) le_rfl
      (fun t => cumStepU C hTq hT1 initZ t * flipControlPhase)
      (fun t => normBound_mul_flipControlPhase (normBound_cumStepU C hTq hT1 initZ t))
      (cumInitState n m q T v) cumGuesses
    rw [norm_cumInitState n m q T v hT1, one_pow, mul_one] at hUB
    have hcontra := sampler_bounds_contradiction hk1 hT1 hdom_rR
    dsimp only at hLB hcontra
    linarith

/-- Non-vacuity check: `qecStepRate` is strictly below `1 / 2` at `k = 1`, `R = 0`. -/
private example : qecStepRate (1 / 10) 0 (2 ^ 16) ≤ 1 / 4 :=
  (qecStepRate_concrete_le 1 0).trans (by norm_num)

end AsymptoticContradiction

end Cslib.Complexity.ClassicalOracleQMA
