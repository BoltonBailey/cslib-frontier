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
import CslibFrontier.Probability.Product.Split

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

For discrete logarithms, two blocks of tests run against the same register, the second with
exponents `a 2^ℓ`. Given `s`, the second block is the first block given `s a`, so both decode at
once with probability at least `φ(r) / r · (1 - 8 m exp (-K / 800))`
(`Cslib.Quantum.totient_mul_le_measureProb_phaseDecode₂`).

**Scope.** This is the last probabilistic part of step 4c of the Shor plan (issue 20506). The
theorems take the outcome law as a hypothesis in the form `Cslib.Quantum.measureProb_kitaevCodes`
gives it. Recovering `r` from the phase by continued fractions is a separate step.

## Main results

* `Cslib.Quantum.totient_mul_le_measureProb_phaseDecode`: the decoded phase is close to `s / r`
  for some `s` coprime to `r` with probability at least `φ(r) / r · (1 - 4 m exp (-K / 800))`.
* `Cslib.Quantum.totient_mul_le_measureProb_phaseDecode₂`: the same for two blocks of tests,
  whose phases are `s / r` and `s a / r`.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.Probability.PMF

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The value `Re (z ω^{s e})` of a cosine (`b = false`) or sine (`b = true`) test with
exponent `e`. -/
private noncomputable def testValue (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (e : ℕ) : ℝ :=
  ((if b then Complex.I else 1) * ZMod.stdAddChar (s * (e : ZMod r))).re

private theorem abs_testValue_le (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (e : ℕ) :
    |testValue r s b e| ≤ 1 := by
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
    testValue r s false (2 ^ ℓ) = cos (2 * π * (2 ^ ℓ * ((s.val : ℝ) / r))) := by
  simp only [testValue, stdAddChar_mul_pow, Bool.false_eq_true, ite_false, one_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem testValue_true (r : ℕ) [NeZero r] (s : ZMod r) (ℓ : ℕ) :
    testValue r s true (2 ^ ℓ) = -sin (2 * π * (2 ^ ℓ * ((s.val : ℝ) / r))) := by
  simp only [testValue, stdAddChar_mul_pow, ite_true, Complex.I_mul_re,
    Complex.exp_ofReal_mul_I_im]

/-- The value of a test with exponent `a e` given `s` is that with exponent `e` given `s a`. -/
private theorem testValue_mul (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (a e : ℕ) :
    testValue r s b (a * e) = testValue r (s * a) b e := by
  simp only [testValue, Nat.cast_mul, mul_assoc]

/-- The law of a cosine (`b = false`) or sine (`b = true`) test with exponent `e`, given `s`:
outcome `false` with probability `(1 + Re (z ω^{s e})) / 2`. -/
private noncomputable def testLaw (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (e : ℕ) : PMF Bool :=
  coin ⟨(1 - testValue r s b e) / 2, by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_testValue_le r s b e)
    constructor <;> linarith⟩

/-- A test with exponent `a e` given `s` is the test with exponent `e` given `s a`. -/
private theorem testLaw_mul (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (a e : ℕ) :
    testLaw r s b (a * e) = testLaw r (s * a) b e := by
  simp only [testLaw, testValue_mul]

private theorem testLaw_toReal (r : ℕ) [NeZero r] (s : ZMod r) (b : Bool) (e : ℕ) (c : Bool) :
    (testLaw r s b e c).toReal = (1 + (if c then -1 else 1) * testValue r s b e) / 2 := by
  rw [testLaw, coin_apply_toReal]
  cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- The product of the test laws at an outcome `c` is the product in Kitaev's outcome law. -/
private theorem pi_testLaw_toReal {t r : ℕ} [NeZero r] (s : ZMod r) (mask : Fin t → Bool)
    (e : Fin t → ℕ) (c : Fin t → Bool) :
    (pi (fun j => testLaw r s (mask j) (e j)) c).toReal =
      ∏ j, (1 + (((if c j then -1 else 1) * (if mask j then Complex.I else 1)) *
        ZMod.stdAddChar (s * (e j : ZMod r))).re) / 2 := by
  rw [pi_apply, ENNReal.toReal_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [testLaw_toReal, testValue, mul_assoc]
  cases c j <;> cases mask j <;> simp

/-- **One block of tests decodes well.** If the tests `τ ((ℓ, b), k)`, for an injective `τ`, are
the `k`-th repetitions of the cosine (`b = false`) or sine (`b = true`) test with exponent `2^ℓ`
given `s`, their decoded phase is farther than `2^-(m + 2)` from `s / r` with probability at most
`4 m exp (-K / 800)`. -/
private theorem far_le {m K t r : ℕ} [NeZero r] (hm : 0 < m) (law : Fin t → PMF Bool)
    {τ : (Fin m × Bool) × Fin K → Fin t} (hτ : Function.Injective τ) (s : ZMod r)
    (hlaw : ∀ x, law (τ x) = testLaw r s x.1.2 (2 ^ (x.1.1 : ℕ))) :
    ((pi law).toOuterMeasure {c | 1 / 2 ^ (m + 2) <
      ‖phaseDecode (fun i k => c (τ (i, k))) - (s.val : ℝ) / r‖ₒ}).toReal ≤
        4 * m * exp (-(K : ℝ) / 800) := by
  have hmap : (pi law).map (fun c i k => c (τ (i, k))) =
      pi fun i => pi fun _ : Fin K => testLaw r s i.2 (2 ^ (i.1 : ℕ)) := by
    calc (pi law).map (fun c i k => c (τ (i, k)))
        = ((pi law).map fun c x => c (τ x)).map Function.curry := by
          rw [PMF.map_comp]
          rfl
      _ = _ := by rw [pi_map_comp_injective law hτ, pi_map_curry]; simp only [hlaw]
  have hfar := phaseDecode_far_le (K := K) hm ((s.val : ℝ) / r)
    (fun i => testLaw r s i.2 (2 ^ (i.1 : ℕ)))
    (fun ℓ => by
      simp only [testLaw_toReal, testValue_false, Bool.false_eq_true, ite_false]
      ring)
    (fun ℓ => by
      simp only [testLaw_toReal, testValue_true, Bool.false_eq_true, ite_false]
      ring)
  rwa [← hmap, PMF.toOuterMeasure_map_apply] at hfar

/-- **Mixtures.** If the outcome law of the first `t` qubits of `ψ` is the uniform mixture over
`s : ZMod r` of the laws `law s`, and an event has probability at least `1 - δ` under `law s` for
every `s` coprime to `r`, its probability is at least `φ(r) / r · (1 - δ)`. -/
private theorem totient_mul_le_measureProb_of_mixture {W t r : ℕ} [NeZero r]
    (law : ZMod r → PMF (Fin t → Bool)) (ψ : EuclideanSpace ℂ (Fin W → Bool))
    (hψ : ∀ c : Fin t → Bool,
      measureProb ψ (univ.filter fun X => ∀ j : Fin t, readBit X j = c j) =
        (r : ℝ)⁻¹ * ∑ s : ZMod r, (law s c).toReal)
    (P : (Fin t → Bool) → Prop) [DecidablePred P] {δ : ℝ}
    (hgood : ∀ s : ZMod r, Nat.Coprime s.val r →
      1 - δ ≤ ((law s).toOuterMeasure {c | P c}).toReal) :
    (Nat.totient r / r : ℝ) * (1 - δ) ≤
      measureProb ψ (univ.filter fun X => P fun j => readBit X j) := by
  have hset (c : Fin t → Bool) :
      (univ.filter fun X : Fin W → Bool => (fun j : Fin t => readBit X j) = c) =
        univ.filter fun X => ∀ j : Fin t, readBit X j = c j := by
    ext X
    simp [funext_iff]
  have hmix : measureProb ψ (univ.filter fun X => P fun j => readBit X j) =
      (r : ℝ)⁻¹ * ∑ s : ZMod r, ((law s).toOuterMeasure {c | P c}).toReal := by
    calc _ = ∑ c : Fin t → Bool,
          if P c then (r : ℝ)⁻¹ * ∑ s : ZMod r, (law s c).toReal else 0 := by
          refine (measureProb_filter_comp ψ (fun X (j : Fin t) => readBit X j) P).trans ?_
          simp only [hset, hψ]
      _ = (r : ℝ)⁻¹ * ∑ s : ZMod r, ∑ c : Fin t → Bool,
          if P c then (law s c).toReal else 0 := by
          simp_rw [mul_sum, mul_ite, mul_zero]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
      _ = _ := by
          simp only [toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
          exact congrArg _ (sum_congr rfl fun s _ => sum_congr rfl fun c _ => by congr)
  have hsum : (Nat.totient r : ℝ) * (1 - δ) ≤
      ∑ s : ZMod r, ((law s).toOuterMeasure {c | P c}).toReal := by
    calc (Nat.totient r : ℝ) * (1 - δ)
        = ∑ s : ZMod r, if Nat.Coprime s.val r then 1 - δ else 0 := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
            Cslib.ForMathlib.ZMod.card_filter_coprime_val]
      _ ≤ _ := sum_le_sum fun s _ => by
          split_ifs with hs
          · exact hgood s hs
          · exact ENNReal.toReal_nonneg
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  rw [hmix, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hr.le)

/-- An event containing the complements of two events of probability at most `δ₁` and `δ₂` has
probability at least `1 - (δ₁ + δ₂)`. -/
private theorem one_sub_add_le_of_compl {α : Type*} (p : PMF α) {A B C : Set α} {δ₁ δ₂ : ℝ}
    (hA : (p.toOuterMeasure A).toReal ≤ δ₁) (hB : (p.toOuterMeasure B).toReal ≤ δ₂)
    (hC : (A ∪ B)ᶜ ⊆ C) : 1 - (δ₁ + δ₂) ≤ (p.toOuterMeasure C).toReal := by
  have hU := ENNReal.toReal_mono (by simp [toOuterMeasure_ne_top])
    (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) A B)
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at hU
  have hcompl := toOuterMeasure_toReal_add_compl p (A ∪ B)
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := p.toOuterMeasure) hC)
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
  set law : ZMod r → Fin t → PMF Bool :=
    fun s j => testLaw r s (σ.symm j).1.2 (2 ^ ((σ.symm j).1.1 : ℕ))
  refine totient_mul_le_measureProb_of_mixture (fun s => pi (law s)) ψ (fun c => ?_)
    (fun c => ∃ s < r, Nat.Coprime s r ∧
      ‖phaseDecode (fun i k => c (σ (i, k))) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2)) fun s hs => ?_
  · rw [hψ c]
    congr 2
    refine funext fun s => ?_
    rw [pi_testLaw_toReal, ← σ.prod_comp, Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
  · have hfar := far_le hm (law s) σ.injective s fun x => by simp only [law, Equiv.symm_apply_apply]
    have hcompl := toOuterMeasure_toReal_add_compl (pi (law s))
      {c | 1 / 2 ^ (m + 2) < ‖phaseDecode (fun i k => c (σ (i, k))) - s.val / r‖ₒ}
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (pi (law s)).toOuterMeasure)
        (show {c | 1 / 2 ^ (m + 2) < ‖phaseDecode (fun i k => c (σ (i, k))) - s.val / r‖ₒ}ᶜ ⊆
          {c : Fin t → Bool | ∃ s' < r, Nat.Coprime s' r ∧
            ‖phaseDecode (fun i k => c (σ (i, k))) - s' / r‖ₒ ≤ 1 / 2 ^ (m + 2)} from
          fun c hc => ⟨s.val, ZMod.val_lt s, hs, not_lt.1 hc⟩))
    linarith

/-- **Decoding two blocks of Kitaev tests.** Suppose the outcome law of a state `ψ` on its first
`t` qubits is that of Kitaev's circuit whose tests are laid out by `σ` in two blocks: test
`σ (β, ((i, b), k))` is a sine test iff `b`, with exponent `2^i` in the block `β = false` and
`a 2^i` in the block `β = true`. Then with probability at least
`φ(r) / r · (1 - 8 m exp (-K / 800))`, for some `s < r` coprime to `r`, the phase decoded from the
first block is within `2^-(m + 2)` of `s / r` and the phase decoded from the second block is
within `2^-(m + 2)` of `(s a mod r) / r` on the circle. -/
theorem totient_mul_le_measureProb_phaseDecode₂ {W m K t r : ℕ} [NeZero r] (hm : 0 < m)
    (a : ℕ) (σ : Bool × ((Fin m × Bool) × Fin K) ≃ Fin t) (e : Fin t → ℕ) (mask : Fin t → Bool)
    (he : ∀ i b k, e (σ (false, ((i, b), k))) = 2 ^ (i : ℕ))
    (he' : ∀ i b k, e (σ (true, ((i, b), k))) = a * 2 ^ (i : ℕ))
    (hmask : ∀ β i b k, mask (σ (β, ((i, b), k))) = b) (ψ : EuclideanSpace ℂ (Fin W → Bool))
    (hψ : ∀ c : Fin t → Bool,
      measureProb ψ (univ.filter fun X => ∀ j : Fin t, readBit X j = c j) =
        (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ j, (1 + (((if c j then -1 else 1) *
          (if mask j then Complex.I else 1)) * ZMod.stdAddChar (s * (e j : ZMod r))).re) / 2) :
    (Nat.totient r / r : ℝ) * (1 - 8 * m * exp (-(K : ℝ) / 800)) ≤
      measureProb ψ (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
        ‖phaseDecode (fun i k => readBit X (σ (false, (i, k)))) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2) ∧
        ‖phaseDecode (fun i k => readBit X (σ (true, (i, k)))) - (s * a % r : ℕ) / r‖ₒ ≤
          1 / 2 ^ (m + 2)) := by
  classical
  replace he : ∀ x : (Fin m × Bool) × Fin K, e (σ (false, x)) = 2 ^ (x.1.1 : ℕ) :=
    fun ⟨⟨i, b⟩, k⟩ => he i b k
  replace he' : ∀ x : (Fin m × Bool) × Fin K, e (σ (true, x)) = a * 2 ^ (x.1.1 : ℕ) :=
    fun ⟨⟨i, b⟩, k⟩ => he' i b k
  replace hmask : ∀ β (x : (Fin m × Bool) × Fin K), mask (σ (β, x)) = x.1.2 :=
    fun β ⟨⟨i, b⟩, k⟩ => hmask β i b k
  set law : ZMod r → Fin t → PMF Bool := fun s j => testLaw r s (mask j) (e j)
  have hδ : 8 * m * exp (-(K : ℝ) / 800) =
      4 * m * exp (-(K : ℝ) / 800) + 4 * m * exp (-(K : ℝ) / 800) := by ring
  refine totient_mul_le_measureProb_of_mixture (fun s => pi (law s)) ψ
    (fun c => by rw [hψ c, ← funext fun s => pi_testLaw_toReal s mask e c])
    (fun c => ∃ s < r, Nat.Coprime s r ∧
      ‖phaseDecode (fun i k => c (σ (false, (i, k)))) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2) ∧
      ‖phaseDecode (fun i k => c (σ (true, (i, k)))) - (s * a % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (m + 2))
    fun s hs => ?_
  have h1 := far_le hm (law s) (σ.injective.comp (Prod.mk_right_injective false)) s
    fun x => by simp only [law, Function.comp_apply, he, hmask]
  have h2 := far_le hm (law s) (σ.injective.comp (Prod.mk_right_injective true)) (s * (a : ZMod r))
    fun x => by simp only [law, Function.comp_apply, he', hmask, testLaw_mul]
  rw [hδ]
  refine one_sub_add_le_of_compl _ h1 h2 fun c hc => ?_
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    not_lt] at hc
  have hv : (s * (a : ZMod r)).val = s.val * a % r := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  refine ⟨s.val, ZMod.val_lt s, hs, hc.1, ?_⟩
  simpa only [Function.comp_apply, hv] using hc.2

end Cslib.Quantum
