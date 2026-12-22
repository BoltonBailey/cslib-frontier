/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.PhaseDecoder
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Foundations.Data.ZMod.Totient
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Reindex

/-!
# Decoding the outcomes of Kitaev's circuit

Kitaev's circuit for order finding (`Cslib.Quantum.measureProb_kitaevCodes`) runs `t` Hadamard
tests at once. Its outcome law is a uniform mixture over `s : ZMod r` of product laws: test `j`
outputs `false` with probability `(1 + Re (z_j ω^{s e_j})) / 2`, where `ω = exp (2π i / r)`, `e_j`
is the exponent of the test and `z_j` is `i` for sine tests and `1` for cosine tests.

Here the tests are laid out by an equivalence `σ : (Fin m × Bool) × Fin K ≃ Fin t`: test
`σ ((ℓ, b), k)` is the `k`-th repetition of the cosine test (`b = false`) or the sine test
(`b = true`) at level `ℓ`, with exponent `2^ℓ`. For each `s`, these are the tests that
`Cslib.Quantum.phaseDecode_far_le` decodes with `θ = s / r`. Keeping only the `s` coprime to `r`
gives `Cslib.Quantum.totient_mul_le_measureProb_phaseDecode`: with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`, the decoded phase is within `2^-(m + 2)` of `s / r` on
the circle for some `s < r` coprime to `r`.

**Scope.** This is the last probabilistic part of step 4c of the Shor plan (issue 20506). The
theorem takes the outcome law as a hypothesis in the form `Cslib.Quantum.measureProb_kitaevCodes`
gives it. Recovering `r` from the phase by continued fractions is a separate step.

## Main results

* `Cslib.Quantum.totient_mul_le_measureProb_phaseDecode`: the decoded phase is close to `s / r`
  for some `s` coprime to `r` with probability at least `φ(r) / r · (1 - 4 m exp (-K / 800))`.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.Probability.PMF

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The value `Re (z ω^{s 2^ℓ})` of a cosine (`b = false`) or sine (`b = true`) test at level
`ℓ`. -/
private noncomputable def testValue (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) (b : Bool) : ℝ :=
  ((if b then Complex.I else 1) * ZMod.stdAddChar (s * ((2 ^ ℓ : ℕ) : ZMod r))).re

private theorem abs_testValue_le (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) (b : Bool) :
    |testValue r s ℓ b| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  cases b <;> simp

private theorem stdAddChar_mul_pow (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) :
    ZMod.stdAddChar (s * ((2 ^ ℓ : ℕ) : ZMod r)) =
      Complex.exp ((2 * π * (2 ^ ℓ * ((s.val : ℝ) / r)) : ℝ) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := r) ((s.val * 2 ^ ℓ : ℕ) : ℤ)
  rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  push_cast
  ring

private theorem testValue_false (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) :
    testValue r s ℓ false = cos (2 * π * (2 ^ ℓ * ((s.val : ℝ) / r))) := by
  simp only [testValue, stdAddChar_mul_pow, Bool.false_eq_true, ite_false, one_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem testValue_true (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) :
    testValue r s ℓ true = -sin (2 * π * (2 ^ ℓ * ((s.val : ℝ) / r))) := by
  simp only [testValue, stdAddChar_mul_pow, ite_true, Complex.I_mul_re,
    Complex.exp_ofReal_mul_I_im]

/-- The law of the cosine (`i.2 = false`) or sine (`i.2 = true`) test at level `i.1`, given
`s`. -/
private noncomputable def levelLaw {m : ℕ} (r : ℕ) [NeZero r] (s : ZMod r) (i : Fin m × Bool) :
    PMF Bool :=
  coin ⟨(1 - testValue r s i.1 i.2) / 2, by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_testValue_le r s i.1 i.2)
    constructor <;> linarith⟩

private theorem levelLaw_toReal {m : ℕ} (r : ℕ) [NeZero r] (s : ZMod r) (i : Fin m × Bool)
    (b : Bool) :
    (levelLaw r s i b).toReal = (1 + (if b then -1 else 1) * testValue r s i.1 i.2) / 2 := by
  rw [levelLaw, coin_apply_toReal]
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- The laws of all tests laid out by `σ`, given `s`. -/
private noncomputable def testsLaw {m K t : ℕ} (r : ℕ) [NeZero r]
    (σ : (Fin m × Bool) × Fin K ≃ Fin t) (s : ZMod r) (j : Fin t) : PMF Bool :=
  levelLaw r s (σ.symm j).1

/-- Given `s` coprime to `r`, the tests decode to a phase close to some `s' / r` with `s'`
coprime to `r` with probability at least `1 - 4 m exp (-K / 800)`. -/
private theorem one_sub_le_testsLaw_good {m K t r : ℕ} [NeZero r] (hm : 0 < m)
    (σ : (Fin m × Bool) × Fin K ≃ Fin t) (s : ZMod r) (hs : Nat.Coprime s.val r) :
    1 - 4 * m * exp (-(K : ℝ) / 800) ≤ ((pi (testsLaw r σ s)).toOuterMeasure
      {c | ∃ s' < r, Nat.Coprime s' r ∧
        ‖phaseDecode (fun i k => c (σ (i, k))) - s' / r‖ₒ ≤ 1 / 2 ^ (m + 2)}).toReal := by
  have hmap : (pi (testsLaw r σ s)).map (fun c i k => c (σ (i, k))) =
      pi fun i => pi fun _ : Fin K => levelLaw r s i := by
    have h1 := pi_map_piCongrLeft_symm (testsLaw r σ s) σ
    have h2 := pi_map_curry (fun x : (Fin m × Bool) × Fin K => testsLaw r σ s (σ x))
    rw [← h1, PMF.map_comp] at h2
    rw [show (fun (c : Fin t → Bool) (i : Fin m × Bool) (k : Fin K) => c (σ (i, k))) =
      Function.curry ∘ (Equiv.piCongrLeft (fun _ => Bool) σ).symm from rfl]
    simpa only [testsLaw, Equiv.symm_apply_apply] using h2
  have hfar := phaseDecode_far_le (K := K) hm ((s.val : ℝ) / r) (levelLaw r s)
    (fun ℓ => by
      simp only [levelLaw_toReal, testValue_false, Bool.false_eq_true, ite_false]
      ring)
    (fun ℓ => by
      simp only [levelLaw_toReal, testValue_true, Bool.false_eq_true, ite_false]
      ring)
  rw [← hmap, PMF.toOuterMeasure_map_apply] at hfar
  have hcompl := toOuterMeasure_toReal_add_compl (pi (testsLaw r σ s))
    ((fun c i k => c (σ (i, k))) ⁻¹' {ω | 1 / 2 ^ (m + 2) < ‖phaseDecode ω - s.val / r‖ₒ})
  have hsub : ((fun (c : Fin t → Bool) i k => c (σ (i, k))) ⁻¹'
      {ω | 1 / 2 ^ (m + 2) < ‖phaseDecode ω - s.val / r‖ₒ})ᶜ ⊆
        {c : Fin t → Bool | ∃ s' < r, Nat.Coprime s' r ∧
          ‖phaseDecode (fun i k => c (σ (i, k))) - s' / r‖ₒ ≤ 1 / 2 ^ (m + 2)} :=
    fun c hc => ⟨s.val, ZMod.val_lt s, hs, not_lt.1 hc⟩
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (pi (testsLaw r σ s)).toOuterMeasure) hsub)
  linarith

/-- **Decoding Kitaev's circuit.** Suppose the outcome law of a state `ψ` on its first `t` qubits
is that of Kitaev's circuit with the tests laid out by `σ`: test `σ ((ℓ, b), k)` has exponent
`2^ℓ` and is a sine test iff `b`. Then with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`, the phase decoded from the outcomes is within
`2^-(m + 2)` of `s / r` on the circle for some `s < r` coprime to `r`. -/
theorem totient_mul_le_measureProb_phaseDecode {W m K t r : ℕ} [NeZero r] (hm : 0 < m)
    (σ : (Fin m × Bool) × Fin K ≃ Fin t) (ψ : EuclideanSpace ℂ (Fin W → Bool))
    (hψ : ∀ c : Fin t → Bool,
      measureProb ψ (univ.filter fun X => ∀ j : Fin t, readBit X j = c j) =
        (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ ℓ : Fin m, ∏ b : Bool, ∏ k : Fin K,
          (1 + (((if c (σ ((ℓ, b), k)) then -1 else 1) * (if b then Complex.I else 1)) *
            ZMod.stdAddChar (s * ((2 ^ (ℓ : ℕ) : ℕ) : ZMod r))).re) / 2) :
    (Nat.totient r / r : ℝ) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
      measureProb ψ (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
        ‖phaseDecode (fun i k => readBit X (σ (i, k))) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2)) := by
  classical
  set P : (Fin t → Bool) → Prop := fun c => ∃ s < r, Nat.Coprime s r ∧
    ‖phaseDecode (fun i k => c (σ (i, k))) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2)
  set δ := 4 * m * exp (-(K : ℝ) / 800)
  -- Each outcome's probability is a mixture of product laws.
  have hset (c : Fin t → Bool) :
      (univ.filter fun X : Fin W → Bool => (fun j : Fin t => readBit X j) = c) =
        univ.filter fun X => ∀ j : Fin t, readBit X j = c j := by
    ext X
    simp [funext_iff]
  have hsgn (b : Bool) (w : ℂ) :
      ((if b then -1 else 1) * w).re = (if b then -1 else 1) * w.re := by
    cases b <;> simp
  have hterm (s : ZMod r) (c : Fin t → Bool) : ∏ ℓ : Fin m, ∏ b : Bool, ∏ k : Fin K,
      (1 + (((if c (σ ((ℓ, b), k)) then -1 else 1) * (if b then Complex.I else 1)) *
        ZMod.stdAddChar (s * ((2 ^ (ℓ : ℕ) : ℕ) : ZMod r))).re) / 2 =
      (pi (testsLaw r σ s) c).toReal := by
    rw [pi_apply, ENNReal.toReal_prod, ← σ.prod_comp, Fintype.prod_prod_type,
      Fintype.prod_prod_type]
    refine prod_congr rfl fun ℓ _ => prod_congr rfl fun b _ => prod_congr rfl fun k _ => ?_
    simp only [testsLaw, Equiv.symm_apply_apply]
    rw [levelLaw_toReal, testValue, mul_assoc, hsgn]
  have hmix : measureProb ψ (univ.filter fun X => P fun j => readBit X j) =
      (r : ℝ)⁻¹ * ∑ s : ZMod r, ((pi (testsLaw r σ s)).toOuterMeasure {c | P c}).toReal := by
    calc _ = ∑ c : Fin t → Bool,
          if P c then (r : ℝ)⁻¹ * ∑ s : ZMod r, (pi (testsLaw r σ s) c).toReal else 0 := by
          refine (measureProb_filter_comp ψ (fun X (j : Fin t) => readBit X j) P).trans ?_
          simp only [hset, hψ, hterm]
      _ = (r : ℝ)⁻¹ * ∑ s : ZMod r, ∑ c : Fin t → Bool,
          if P c then (pi (testsLaw r σ s) c).toReal else 0 := by
          simp_rw [mul_sum, mul_ite, mul_zero]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
      _ = _ := by
          simp only [toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
          exact congrArg _ (sum_congr rfl fun s _ => sum_congr rfl fun c _ => by congr)
  -- Keep the `s` coprime to `r`: each contributes at least `1 - δ`.
  have hsum : (Nat.totient r : ℝ) * (1 - δ) ≤
      ∑ s : ZMod r, ((pi (testsLaw r σ s)).toOuterMeasure {c | P c}).toReal := by
    calc (Nat.totient r : ℝ) * (1 - δ)
        = ∑ s : ZMod r, if Nat.Coprime s.val r then 1 - δ else 0 := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
            Cslib.ForMathlib.ZMod.card_filter_coprime_val]
      _ ≤ _ := sum_le_sum fun s _ => by
          split_ifs with hs
          · exact one_sub_le_testsLaw_good hm σ s hs
          · exact ENNReal.toReal_nonneg
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  rw [hmix, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hr.le)

end Cslib.Quantum
