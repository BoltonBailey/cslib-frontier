/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingAdvantageCheck
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Advantage bounds for one-dependent masked traces

`Cslib.Probability.abs_measureReal_pi_gaussianMixture_residual_sub_le` bounds the advantage of
every test on `N` masked traces when the traces are **independent** given the secret. This file
treats records that are only **one-dependent**: record `j` may read the randomness of the block
before it, so consecutive records are dependent while records two apart are independent.

**Setting.** There are `q` records and `q + 1` blocks of randomness. Under secret `s` block `i`
has value `w i` with weight `p s i (w i)`, independently across blocks, and record `j` (of `d`
samples) is `L s j (w j) (w (j + 1))` plus Gaussian noise of variance `v ≥ σsq > 0` in every
sample (`Cslib.Probability.chainTraceLaw`). Every record stays within `R` (Euclidean norm) of its
mean `m s j`, and the means of two secrets are within `ε` of each other in every record.

**The bound** (`Cslib.Probability.abs_measureReal_chainTraceLaw_sub_le`). Let `ρ = R² / σsq`. For
any `θ ≥ 0` and `κ` with `cosh ρ + θ sinh ρ ≤ κ` and `(1 + 2 θ) sinh ρ ≤ θ κ`, every test (any set)
on all `q` records jointly has advantage at most
`√(exp (q (κ - 1)) - 1) + √(exp (q ε² / σsq) - 1) / 2`.
With `θ = sinh ρ / (cosh ρ - 3 sinh ρ)` (for `tanh ρ < 1 / 3`) the conditions hold with
`κ = cosh ρ + sinh² ρ / (cosh ρ - 3 sinh ρ)`, so `κ - 1 ≈ 3 ρ² / 2` for small `ρ`. For
independent records, `residualCost R 0 σsq ≈ ρ²` in
`√(exp (q · residualCost R ε σsq) - 1) / 2`; for small advantages the one-dependent bound is about
`2 √(3 / 2) ≈ 2.45` times larger, so the same advantage needs about `6` times fewer records.

**Why not pair the records.** Grouping records `(2 i, 2 i + 1)` makes the even pairs mutually
independent and the odd pairs mutually independent, but a test sees all records jointly, and the
triangle inequality over the two subsequences does not bound such a test. Conditioning on every
other block does make the remaining pairs independent, but it fixes the state carried across the
block boundary, whose law generally depends on the secret.

**The proof.** Compare each record law with the Gaussian `φ_m` at its own mean, which is a product
over the records. Against `φ_m` the χ² cross moment of a mixture needs no lower bound on the
mixture density (`Cslib.Probability.integral_mixDensity_mul_div`):
`∫ P² / φ_m = E exp (∑ j, t j)` over two independent copies of all blocks, where
`t j = ⟨L j - m j, L̃ j - m j⟩ / v` depends only on blocks `j` and `j + 1` of both copies,
`|t j| ≤ ρ`, and `E t j = 0`. The chord of `exp` gives `exp (t j) ≤ cosh ρ + t j sinh ρ / ρ`,
and the expectation of a product of such factors along a chain is at most `κ ^ q`
(`Cslib.Probability.sum_prod_chain_le`): conditioning on the shared block, the factor's average
drifts by at most `sinh ρ` and the rest of the chain by at most `θ κ ^ k`, a two-term linear
recursion whose growth rate `κ` dominates. Then `κ ^ q ≤ exp (q (κ - 1))`, total variation is at
most half the square root of χ² (`Cslib.Privacy.abs_measureReal_sub_le_of_lintegral_sq_le`), and
the two Gaussians `φ_m`, `φ_{m'}` differ by at most `√(exp (q ε² / σsq) - 1) / 2`.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.chainTraceLaw`: the law of `q` one-dependent records.
* `Cslib.Probability.chainAdvantageOk`: a kernel-decidable check of the bound on rational inputs.

## Main results

* `Cslib.Probability.sum_prod_chain_le`: products along a chain of independent blocks.
* `Cslib.Probability.sum_sum_mul_exp_chain_le`: the χ² cross moment of one-dependent records
  against the Gaussian at their mean.
* `Cslib.Probability.abs_measureReal_chainTraceLaw_sub_le`: the advantage bound.
* `Cslib.Probability.abs_measureReal_chainTraceLaw_sub_le_of_chainAdvantageOk`: its
  kernel-checked form.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

/-! ### Products along a chain -/

section Chain

variable {B : Type*} [Fintype B]

/-- The weight of a chain continued from the value `x₀` of block `0`. -/
private noncomputable def chainWeight {q : ℕ} (wt : Fin (q + 1) → B → ℝ)
    (f : Fin q → B → B → ℝ) (x₀ : B) : ℝ :=
  ∑ y : Fin q → B, (∏ i, wt i.succ (y i)) *
    ∏ j, f j ((Fin.cons x₀ y : Fin (q + 1) → B) j.castSucc)
      ((Fin.cons x₀ y : Fin (q + 1) → B) j.succ)

/-- A chain sum splits at its first block. -/
private theorem sum_prod_chain_eq {q : ℕ} (wt : Fin (q + 1) → B → ℝ) (f : Fin q → B → B → ℝ) :
    ∑ x : Fin (q + 1) → B, (∏ i, wt i (x i)) * ∏ j, f j (x j.castSucc) (x j.succ) =
      ∑ x₀, wt 0 x₀ * chainWeight wt f x₀ := by
  rw [← (Fin.consEquiv fun _ => B).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [chainWeight, mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The weight of a chain continued from `x₀`, through its second block. -/
private theorem chainWeight_succ {q : ℕ} (wt : Fin (q + 2) → B → ℝ)
    (f : Fin (q + 1) → B → B → ℝ) (x₀ : B) :
    chainWeight wt f x₀ =
      ∑ y₀, wt 1 y₀ * f 0 x₀ y₀ * chainWeight (fun i => wt i.succ) (fun j => f j.succ) y₀ := by
  rw [chainWeight, ← (Fin.consEquiv fun _ => B).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [chainWeight, mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, ← Fin.succ_castSucc]
  ring

/-- A weighted average of values within `U` of zero is within `U` of zero. -/
private theorem abs_sum_mul_le_of_abs_le {wt : B → ℝ} (hwt : ∀ b, 0 ≤ wt b) (hwt1 : ∑ b, wt b = 1)
    {u : B → ℝ} {U : ℝ} (hu : ∀ b, |u b| ≤ U) : |∑ b, wt b * u b| ≤ U := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |wt b * u b| ≤ ∑ b, wt b * U := sum_le_sum fun b _ => by
        rw [abs_mul, abs_of_nonneg (hwt b)]
        exact mul_le_mul_of_nonneg_left (hu b) (hwt b)
    _ = U := by rw [← sum_mul, hwt1, one_mul]

/-- The invariant of `sum_prod_chain_le`: the chain's total weight is at most `κ ^ q` in absolute
value, and its weight continued from any first value is within `θ κ ^ q` of the total. -/
private theorem chainWeight_le {a s κ θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hκ : a + s * θ ≤ κ)
    (hκθ : s * (1 + 2 * θ) ≤ θ * κ) :
    ∀ (q : ℕ) (wt : Fin (q + 1) → B → ℝ) (f : Fin q → B → B → ℝ), (∀ i b, 0 ≤ wt i b) →
      (∀ i, ∑ b, wt i b = 1) → (∀ j b b', |f j b b' - a| ≤ s) →
      (∀ j, ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * f j b b' = a) →
      |∑ x, wt 0 x * chainWeight wt f x| ≤ κ ^ q ∧
        ∀ x, |chainWeight wt f x - ∑ x, wt 0 x * chainWeight wt f x| ≤ θ * κ ^ q
  | 0, wt, f, _, hwt1, _, _ => by
    have h (x : B) : chainWeight wt f x = 1 := by simp [chainWeight]
    simp only [h, mul_one, hwt1, pow_zero, sub_self, abs_zero, abs_one]
    exact ⟨le_rfl, fun _ => hθ⟩
  | q + 1, wt, f, hwt, hwt1, hfa, hmean => by
    obtain ⟨hT, hH⟩ := chainWeight_le ha hθ hκ hκθ q (fun i => wt i.succ) (fun j => f j.succ)
      (fun i => hwt _) (fun i => hwt1 _) (fun j => hfa _)
      (fun j => by simpa only [Fin.succ_castSucc] using hmean j.succ)
    simp only [Fin.succ_zero_eq_one] at hT hH
    set H' := chainWeight (fun i => wt i.succ) (fun j => f j.succ)
    set T' := ∑ x, wt 1 x * H' x
    obtain ⟨b₀, -⟩ : (univ : Finset B).Nonempty :=
      Finset.ne_empty_iff_nonempty.1 fun h => by simpa [h] using hwt1 0
    have hs : 0 ≤ s := (abs_nonneg _).trans (hfa 0 b₀ b₀)
    have hκq : 0 ≤ κ ^ q := (abs_nonneg _).trans hT
    -- the drift `F x - a` of the first factor and the remainder `G x`
    set e : B → ℝ := fun y => H' y - T'
    set G : B → ℝ := fun x => ∑ y, wt 1 y * ((f 0 x y - a) * e y)
    have hG (x : B) : |G x| ≤ s * (θ * κ ^ q) := abs_sum_mul_le_of_abs_le (hwt 1) (hwt1 1)
      fun y => (abs_mul _ _).trans_le (mul_le_mul (hfa 0 x y) (hH y) (abs_nonneg _) hs)
    have hF (x : B) : |∑ y, wt 1 y * (f 0 x y - a)| ≤ s :=
      abs_sum_mul_le_of_abs_le (hwt 1) (hwt1 1) fun y => hfa 0 x y
    have hHx (x : B) : chainWeight wt f x =
        T' * (∑ y, wt 1 y * (f 0 x y - a)) + T' * a + G x := by
      have hTa : T' * a = ∑ y, a * (wt 1 y * H' y) := (mul_comm T' a).trans (mul_sum _ _ _)
      rw [chainWeight_succ, hTa]
      simp only [G, mul_sum, ← sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [e]
        ring
    have hmean0 : ∑ x, wt 0 x * ∑ y, wt 1 y * (f 0 x y - a) = 0 := by
      have h := hmean 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h
      simp only [mul_sub, sum_sub_distrib, mul_sum, ← sum_mul, hwt1, ← mul_assoc, h,
        one_mul, sub_self]
    have hTx : ∑ x, wt 0 x * chainWeight wt f x = T' * a + ∑ x, wt 0 x * G x := by
      simp only [hHx, mul_add, sum_add_distrib, ← sum_mul, hwt1, one_mul,
        mul_left_comm (wt 0 _) T', ← mul_sum, hmean0, mul_zero, zero_add]
    have hGG := abs_sum_mul_le_of_abs_le (hwt 0) (hwt1 0) hG
    refine ⟨?_, fun x => ?_⟩
    · rw [hTx, pow_succ]
      calc |T' * a + ∑ x, wt 0 x * G x| ≤ κ ^ q * a + s * (θ * κ ^ q) :=
            (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (by
              rw [abs_of_nonneg ha]
              exact mul_le_mul_of_nonneg_right hT ha)) hGG)
        _ = κ ^ q * (a + s * θ) := by ring
        _ ≤ κ ^ q * κ := mul_le_mul_of_nonneg_left hκ hκq
    · rw [hTx, hHx, pow_succ]
      have h1 : |T' * ∑ y, wt 1 y * (f 0 x y - a)| ≤ κ ^ q * s :=
        (abs_mul _ _).trans_le (mul_le_mul hT (hF x) (abs_nonneg _) hκq)
      calc |T' * ∑ y, wt 1 y * (f 0 x y - a) + T' * a + G x - (T' * a + ∑ x, wt 0 x * G x)|
          = |T' * ∑ y, wt 1 y * (f 0 x y - a) + (G x - ∑ x, wt 0 x * G x)| := by
            congr 1
            ring
        _ ≤ |T' * ∑ y, wt 1 y * (f 0 x y - a)| + (|G x| + |∑ x, wt 0 x * G x|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ ≤ κ ^ q * s + (s * (θ * κ ^ q) + s * (θ * κ ^ q)) :=
            add_le_add h1 (add_le_add (hG x) hGG)
        _ = κ ^ q * (s * (1 + 2 * θ)) := by ring
        _ ≤ κ ^ q * (θ * κ) := mul_le_mul_of_nonneg_left hκθ hκq
        _ = θ * (κ ^ q * κ) := by ring

/-- **Products along a chain of independent blocks.** Blocks `0, …, q` take independent values
`x i` with weights `wt i`, and factor `j` depends on blocks `j` and `j + 1`. If every factor is
within `s` of `a ≥ 0` and averages exactly `a` over its two blocks, then for any
`θ ≥ 0` and `κ` with `a + θ s ≤ κ` and `(1 + 2 θ) s ≤ θ κ`, the average of the product of the
`q` factors is at most `κ ^ q`. With `a = 1`, `s = 0` and independent factors this is `1`; the
dependence through shared blocks costs the growth rate `κ ≈ a + s² / (a - 2 s)`. -/
theorem sum_prod_chain_le {q : ℕ} {wt : Fin (q + 1) → B → ℝ} {f : Fin q → B → B → ℝ}
    {a s κ θ : ℝ} (hwt : ∀ i b, 0 ≤ wt i b) (hwt1 : ∀ i, ∑ b, wt i b = 1)
    (hfa : ∀ j b b', |f j b b' - a| ≤ s)
    (hmean : ∀ j, ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * f j b b' = a) (ha : 0 ≤ a)
    (hθ : 0 ≤ θ) (hκ : a + s * θ ≤ κ) (hκθ : s * (1 + 2 * θ) ≤ θ * κ) :
    ∑ x : Fin (q + 1) → B, (∏ i, wt i (x i)) * ∏ j, f j (x j.castSucc) (x j.succ) ≤ κ ^ q := by
  rw [sum_prod_chain_eq]
  exact (le_abs_self _).trans (chainWeight_le ha hθ hκ hκθ q wt f hwt hwt1 hfa hmean).1

end Chain

/-! ### One-dependent records -/

section Records

variable {W : Type*} [Fintype W] {q d : ℕ}

/-- **The law of `q` one-dependent records.** Block `i` of `q + 1` takes the value `w i` with
weight `p i (w i)`, independently across blocks, and sample `k` of record `j` is
`L j (w j) (w (j + 1)) k` plus independent Gaussian noise of variance `v`. -/
@[expose] noncomputable def chainTraceLaw (p : Fin (q + 1) → W → ℝ) (L : Fin q → W → W → Fin d → ℝ)
    (v : ℝ≥0) : Measure (Fin q × Fin d → ℝ) :=
  ∑ w : Fin (q + 1) → W, ENNReal.ofReal (∏ i, p i (w i)) •
    Measure.pi fun x : Fin q × Fin d => gaussianReal (L x.1 (w x.1.castSucc) (w x.1.succ) x.2) v

/-- The law of one-dependent records has the mixture density over all blocks. -/
theorem chainTraceLaw_eq_withDensity {p : Fin (q + 1) → W → ℝ} (hp : ∀ i w, 0 ≤ p i w)
    (L : Fin q → W → W → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    chainTraceLaw p L v = volume.withDensity fun y => ENNReal.ofReal (mixDensity
      (fun w : Fin (q + 1) → W => ∏ i, p i (w i))
      (fun w x => L x.1 (w x.1.castSucc) (w x.1.succ) x.2) v y) := by
  ext A hA
  simp only [chainTraceLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    pi_gaussianReal_eq_withDensity _ hv, withDensity_apply _ hA, smul_eq_mul]
  have hm (w : Fin (q + 1) → W) := (measurable_gaussProd
    (fun x : Fin q × Fin d => L x.1 (w x.1.castSucc) (w x.1.succ) x.2) v).ennreal_ofReal
  rw [Finset.sum_congr rfl fun w _ => (lintegral_const_mul _ (hm w)).symm,
    ← lintegral_finsetSum _ fun w _ => (hm w).const_mul _]
  refine lintegral_congr fun y => ?_
  rw [mixDensity, ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg
    (prod_nonneg fun i _ => hp i _) (gaussProd_nonneg _ _ _)]
  exact Finset.sum_congr rfl fun w _ => (ENNReal.ofReal_mul (prod_nonneg fun i _ => hp i _)).symm

/-- **Distance of a Gaussian mixture from one Gaussian.** A finite Gaussian mixture (weights `P`,
centres `C`, noise variance `v ≠ 0`) whose cross moment against the Gaussian `φ_c`,
`E exp (⟨C - c, C' - c⟩ / v)` over independent centres, is at most `exp D` differs from `φ_c` by
at most `√(exp D - 1) / 2` on every set. -/
private theorem abs_measureReal_withDensity_mixDensity_sub_le {T ι : Type*} [Fintype T]
    [Fintype ι] {P : T → ℝ} (hP : ∀ w, 0 ≤ P w) (hP1 : ∑ w, P w = 1) (C : T → ι → ℝ)
    (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {D : ℝ}
    (hD : ∑ w, ∑ w', P w * P w' * exp ((∑ k, (C w k - c k) * (C w' k - c k)) / v) ≤ exp D)
    (A : Set (ι → ℝ)) :
    |(volume.withDensity fun y => ENNReal.ofReal (mixDensity P C v y)).real A -
        (Measure.pi fun k => gaussianReal (c k) v).real A| ≤ √(exp D - 1) / 2 := by
  have hφ (y : ι → ℝ) := gaussProd_pos c hv y
  have hmix (y : ι → ℝ) := mixDensity_nonneg hP C v y
  have : IsProbabilityMeasure
      (volume.withDensity fun y => ENNReal.ofReal (mixDensity P C v y)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_mixDensity P C v) (ae_of_all _ hmix),
      integral_mixDensity hP1 C hv, ENNReal.ofReal_one]⟩
  have hg : Measurable fun y => ENNReal.ofReal (mixDensity P C v y / gaussProd c v y) :=
    ((measurable_mixDensity P C v).div (measurable_gaussProd c v)).ennreal_ofReal
  refine Cslib.Privacy.abs_measureReal_sub_le_of_lintegral_sq_le
    (f := fun y => ENNReal.ofReal (mixDensity P C v y / gaussProd c v y)) ?_ ?_ A
  · rw [pi_gaussianReal_eq_withDensity c hv, ← withDensity_mul _
      (measurable_gaussProd c v).ennreal_ofReal hg]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hφ y).le, mul_div_cancel₀ _ (hφ y).ne']
  · rw [pi_gaussianReal_eq_withDensity c hv, lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussProd c v).ennreal_ofReal (hg.pow_const 2)]
    have e (y : ι → ℝ) : ENNReal.ofReal (gaussProd c v y) *
        ENNReal.ofReal (mixDensity P C v y / gaussProd c v y) ^ 2 =
          ENNReal.ofReal (mixDensity P C v y * mixDensity P C v y / gaussProd c v y) := by
      rw [← ENNReal.ofReal_pow (div_nonneg (hmix y) (hφ y).le), ← ENNReal.ofReal_mul (hφ y).le]
      congr 1
      field_simp [(hφ y).ne']
    simp only [Pi.mul_apply, e]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mixDensity_mul_div P P C C c hv)
      (ae_of_all _ fun y => div_nonneg (mul_nonneg (hmix y) (hmix y)) (hφ y).le),
      integral_mixDensity_mul_div P P C C c hv]
    exact ENNReal.ofReal_le_ofReal hD

/-- The chord of `exp` on `[-ρ, ρ]`: `exp t ≤ cosh ρ + t sinh ρ / ρ` for `|t| ≤ ρ`. -/
private theorem exp_le_cosh_add_mul {t ρ : ℝ} (ht : |t| ≤ ρ) :
    exp t ≤ cosh ρ + t * (sinh ρ / ρ) := by
  rcases ((abs_nonneg t).trans ht).eq_or_lt with h0 | h0
  · have : t = 0 := abs_nonpos_iff.1 (h0 ▸ ht)
    simp [this, ← h0]
  have h := two_mul_exp_le ht
  rw [cosh_eq, sinh_eq]
  rw [← mul_le_mul_iff_of_pos_left (by linarith : 0 < 2 * ρ)]
  have : 2 * ρ * ((exp ρ + exp (-ρ)) / 2 + t * ((exp ρ - exp (-ρ)) / 2 / ρ)) =
      (ρ + t) * exp ρ + (ρ - t) * exp (-ρ) := by field_simp; ring
  rw [this]
  exact h

/-- **The cross moment of one-dependent records against the Gaussian at their mean.** Over two
independent copies of all blocks, `E exp (⟨L - m, L̃ - m⟩ / v) ≤ κ ^ q` when every record is within
`R` of its mean `m j` and `κ`, `θ` satisfy the chain conditions at `ρ = R² / σsq`. -/
theorem sum_sum_mul_exp_chain_le {p : Fin (q + 1) → W → ℝ} (hp : ∀ i w, 0 ≤ p i w)
    (hp1 : ∀ i, ∑ w, p i w = 1) {L : Fin q → W → W → Fin d → ℝ} {m : Fin q → Fin d → ℝ}
    (hm : ∀ j k, ∑ a, ∑ b, p j.castSucc a * p j.succ b * L j a b k = m j k) {R σsq κ θ : ℝ}
    {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v) (hR : ∀ j a b, ∑ k, (L j a b k - m j k) ^ 2 ≤ R ^ 2)
    (hθ : 0 ≤ θ) (hκ : cosh (R ^ 2 / σsq) + sinh (R ^ 2 / σsq) * θ ≤ κ)
    (hκθ : sinh (R ^ 2 / σsq) * (1 + 2 * θ) ≤ θ * κ) :
    ∑ w : Fin (q + 1) → W, ∑ w' : Fin (q + 1) → W, (∏ i, p i (w i)) * (∏ i, p i (w' i)) *
      exp ((∑ x : Fin q × Fin d, (L x.1 (w x.1.castSucc) (w x.1.succ) x.2 - m x.1 x.2) *
        (L x.1 (w' x.1.castSucc) (w' x.1.succ) x.2 - m x.1 x.2)) / v) ≤ κ ^ q := by
  have hv0 : (0 : ℝ) < v := hσ.trans_le hv
  set ρ := R ^ 2 / σsq
  have hρ : 0 ≤ ρ := by positivity
  -- the two copies as one chain of pairs
  set wt : Fin (q + 1) → W × W → ℝ := fun i b => p i b.1 * p i b.2
  set t : Fin q → W × W → W × W → ℝ := fun j b b' =>
    (∑ k, (L j b.1 b'.1 k - m j k) * (L j b.2 b'.2 k - m j k)) / v
  set f : Fin q → W × W → W × W → ℝ := fun j b b' => cosh ρ + t j b b' * (sinh ρ / ρ)
  have ht (j : Fin q) (b b' : W × W) : |t j b b'| ≤ ρ := by
    simp only [t, abs_div, abs_of_pos hv0]
    have hR0 : 0 ≤ |R| := abs_nonneg R
    have h := abs_sum_mul_le hR0 hR0 (by simpa only [sq_abs] using hR j b.1 b'.1)
      (by simpa only [sq_abs] using hR j b.2 b'.2)
    rw [← sq, sq_abs] at h
    exact (div_le_div_of_nonneg_right h hv0.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg R) hσ hv)
  have hexp (j : Fin q) (b b' : W × W) : exp (t j b b') ≤ f j b b' :=
    exp_le_cosh_add_mul (ht j b b')
  have hsinh : 0 ≤ sinh ρ := sinh_nonneg_iff.2 hρ
  have hfa (j : Fin q) (b b' : W × W) : |f j b b' - cosh ρ| ≤ sinh ρ := by
    simp only [f, add_sub_cancel_left, abs_mul]
    rcases hρ.eq_or_lt with h0 | h0
    · simp [← h0]
    rw [abs_of_nonneg (div_nonneg hsinh hρ)]
    calc |t j b b'| * (sinh ρ / ρ) ≤ ρ * (sinh ρ / ρ) :=
          mul_le_mul_of_nonneg_right (ht j b b') (div_nonneg hsinh hρ)
      _ = sinh ρ := mul_div_cancel₀ _ h0.ne'
  have hwt1 (i : Fin (q + 1)) : ∑ b, wt i b = 1 := by
    simp only [wt, Fintype.sum_prod_type, ← mul_sum, hp1, mul_one]
  -- every `t j` averages to zero over its two blocks
  have hcentre (j : Fin q) (k : Fin d) :
      ∑ a, ∑ b, p j.castSucc a * p j.succ b * (L j a b k - m j k) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hm, ← sum_mul, ← mul_sum, hp1, mul_one, one_mul,
      sub_self]
  have hmean (j : Fin q) :
      ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * f j b b' = cosh ρ := by
    -- regroup the four blocks as (first copy, second copy) and average each copy separately
    have h0 : ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * t j b b' = 0 := by
      have e : ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * t j b b' =
          ∑ c : W × W, ∑ c' : W × W, (p j.castSucc c.1 * p j.succ c.2) *
            (p j.castSucc c'.1 * p j.succ c'.2) *
            ((∑ k, (L j c.1 c.2 k - m j k) * (L j c'.1 c'.2 k - m j k)) / v) := by
        simp only [wt, t, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun b₂ _ => by ring
      rw [e, sum_sum_mul_inner]
      have hc (k : Fin d) : ∑ c : W × W, p j.castSucc c.1 * p j.succ c.2 *
          (L j c.1 c.2 k - m j k) = 0 := by
        rw [Fintype.sum_prod_type]
        exact hcentre j k
      simp only [hc, zero_mul, sum_const_zero, zero_div]
    have h1 : ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * cosh ρ = cosh ρ := by
      simp only [← sum_mul, ← mul_sum, hwt1, mul_one, one_mul]
    have h2 : ∑ b, ∑ b', wt j.castSucc b * wt j.succ b' * (t j b b' * (sinh ρ / ρ)) = 0 := by
      simp only [← mul_assoc, ← sum_mul, h0, zero_mul]
    simp only [f, mul_add, sum_add_distrib, h1, h2, add_zero]
  -- the two copies of the blocks as one chain of pairs
  set e := Equiv.arrowProdEquivProdArrow (Fin (q + 1)) (fun _ => W) (fun _ => W)
  have hsplit : ∑ w : Fin (q + 1) → W, ∑ w' : Fin (q + 1) → W, (∏ i, p i (w i)) *
      (∏ i, p i (w' i)) *
      exp ((∑ x : Fin q × Fin d, (L x.1 (w x.1.castSucc) (w x.1.succ) x.2 - m x.1 x.2) *
        (L x.1 (w' x.1.castSucc) (w' x.1.succ) x.2 - m x.1 x.2)) / v) =
      ∑ x : Fin (q + 1) → W × W, (∏ i, wt i (x i)) *
        ∏ j, exp (t j (x j.castSucc) (x j.succ)) := by
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, wt, t, Equiv.arrowProdEquivProdArrow_apply, Fintype.sum_prod_type, sum_div,
      exp_sum, prod_mul_distrib]
  rw [hsplit]
  calc ∑ x : Fin (q + 1) → W × W, (∏ i, wt i (x i)) * ∏ j, exp (t j (x j.castSucc) (x j.succ))
      ≤ ∑ x : Fin (q + 1) → W × W, (∏ i, wt i (x i)) * ∏ j, f j (x j.castSucc) (x j.succ) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => hexp j _ _)
          (prod_nonneg fun i _ => mul_nonneg (hp _ _) (hp _ _))
    _ ≤ κ ^ q := sum_prod_chain_le (fun i b => mul_nonneg (hp _ _) (hp _ _)) hwt1 hfa hmean
        (cosh_pos ρ).le hθ hκ hκθ

/-- **Advantage of one-dependent masked records.** Under secret `s`, block `i` of `q + 1` takes
the value `w i` with weight `p s i (w i)`, independently across blocks, and record `j` is
`L s j (w j) (w (j + 1))` plus Gaussian noise of variance `v ≥ σsq > 0` in every sample
(`chainTraceLaw`), so consecutive records may share a block. If record `j` has mean `m s j`, stays
within `R` of it, and the means of two secrets are within `ε` of each other, then for `θ ≥ 0` and
`κ` with `cosh ρ + θ sinh ρ ≤ κ` and `(1 + 2 θ) sinh ρ ≤ θ κ`, `ρ = R² / σsq`, every test (any
set) on all `q` records jointly has advantage at most
`√(exp (q (κ - 1)) - 1) + √(exp (q ε² / σsq) - 1) / 2`. -/
theorem abs_measureReal_chainTraceLaw_sub_le {S : Type*} (p : S → Fin (q + 1) → W → ℝ)
    (hp : ∀ s i w, 0 ≤ p s i w) (hp1 : ∀ s i, ∑ w, p s i w = 1)
    (L : S → Fin q → W → W → Fin d → ℝ) {m : S → Fin q → Fin d → ℝ}
    (hm : ∀ s j k, ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * L s j a b k = m s j k)
    {R ε σsq κ θ : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ s j a b, ∑ k, (L s j a b k - m s j k) ^ 2 ≤ R ^ 2)
    (hε : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ ε ^ 2) (hθ : 0 ≤ θ)
    (hκ : cosh (R ^ 2 / σsq) + sinh (R ^ 2 / σsq) * θ ≤ κ)
    (hκθ : sinh (R ^ 2 / σsq) * (1 + 2 * θ) ≤ θ * κ) (s s' : S)
    (A : Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p s) (L s) v).real A - (chainTraceLaw (p s') (L s') v).real A| ≤
      √(exp (q * (κ - 1)) - 1) + √(exp (q * ε ^ 2 / σsq) - 1) / 2 := by
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (hσ.trans_le hv)).ne'
  have hvr : (0 : ℝ) < v := hσ.trans_le hv
  have hρ : 0 ≤ R ^ 2 / σsq := by positivity
  have hs0 : 0 ≤ sinh (R ^ 2 / σsq) := sinh_nonneg_iff.2 hρ
  have hκ0 : 0 ≤ κ := le_trans (add_nonneg (cosh_pos _).le (mul_nonneg hs0 hθ)) hκ
  -- each record law against the Gaussian at its own mean
  have h1 (s : S) : |(chainTraceLaw (p s) (L s) v).real A -
      (Measure.pi fun x : Fin q × Fin d => gaussianReal (m s x.1 x.2) v).real A| ≤
        √(exp (q * (κ - 1)) - 1) / 2 := by
    have hP1 : ∑ w : Fin (q + 1) → W, ∏ i, p s i (w i) = 1 := by
      rw [← Fintype.prod_sum]
      simp only [hp1, prod_const_one]
    have hD := (sum_sum_mul_exp_chain_le (hp s) (hp1 s) (hm s) hσ hv (hR s) hθ hκ hκθ).trans
      (show κ ^ q ≤ exp (q * (κ - 1)) by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ hκ0 (by linarith [add_one_le_exp (κ - 1)]) q)
    have h := abs_measureReal_withDensity_mixDensity_sub_le (T := Fin (q + 1) → W)
      (P := fun w => ∏ i, p s i (w i)) (fun w => prod_nonneg fun i _ => hp s i (w i)) hP1
      (fun w (x : Fin q × Fin d) => L s x.1 (w x.1.castSucc) (w x.1.succ) x.2)
      (fun x : Fin q × Fin d => m s x.1 x.2) hv0 hD A
    rw [chainTraceLaw_eq_withDensity (hp s) (L s) hv0]
    exact h
  -- the Gaussians at the two means
  have h2 : |(Measure.pi fun x : Fin q × Fin d => gaussianReal (m s x.1 x.2) v).real A -
      (Measure.pi fun x : Fin q × Fin d => gaussianReal (m s' x.1 x.2) v).real A| ≤
        √(exp (q * ε ^ 2 / σsq) - 1) / 2 := by
    have h := abs_measureReal_withDensity_mixDensity_sub_le (T := Unit) (P := fun _ => 1)
      (fun _ => zero_le_one) (by simp) (fun _ (x : Fin q × Fin d) => m s x.1 x.2)
      (fun x : Fin q × Fin d => m s' x.1 x.2) hv0
      (D := q * ε ^ 2 / σsq) ?_ A
    · have e : (volume.withDensity fun y => ENNReal.ofReal (mixDensity (fun _ : Unit => (1 : ℝ))
          (fun _ (x : Fin q × Fin d) => m s x.1 x.2) v y)) =
            Measure.pi fun x : Fin q × Fin d => gaussianReal (m s x.1 x.2) v := by
        rw [pi_gaussianReal_eq_withDensity _ hv0]
        simp only [mixDensity, Finset.univ_unique, Finset.sum_singleton, one_mul]
      rwa [e] at h
    · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, one_mul]
      simp only [← sq]
      refine exp_le_exp.2 ?_
      rw [Fintype.sum_prod_type]
      calc (∑ j, ∑ k, (m s j k - m s' j k) ^ 2) / v ≤ (q * ε ^ 2) / v :=
            div_le_div_of_nonneg_right ((sum_le_sum fun j _ => hε s s' j).trans_eq
              (by simp)) hvr.le
        _ ≤ q * ε ^ 2 / σsq := div_le_div_of_nonneg_left (by positivity) hσ hv
  have h3 := h1 s
  have h4 := h1 s'
  rw [abs_le] at h2 h3 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end Records

/-! ### Kernel-checked bounds -/

/-- A rational upper bound on `sinh y`: `(E - 1 / E) / 2` with `E = Real.expUpper D r y`. -/
@[expose] def sinhUpper (D r : ℕ) (y : ℚ) : ℚ :=
  (Real.expUpper D r y - (Real.expUpper D r y)⁻¹) / 2

/-- `sinhUpper` bounds `sinh y` from above for a positive grid scale and `y < 2 ^ r`. -/
theorem sinh_le_sinhUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {y : ℚ} (hy : y < 2 ^ r) :
    sinh y ≤ sinhUpper D r y := by
  have h := exp_le_expUpper hD r hy
  have hinv : ((Real.expUpper D r y : ℚ) : ℝ)⁻¹ ≤ exp (-(y : ℝ)) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) h
  rw [sinh_eq, sinhUpper]
  push_cast
  linarith

/-- **The one-dependent advantage check.** It accepts when `0 < D`, `0 < σsq`, `0 ≤ θ`, `0 ≤ t₁`,
`0 ≤ t₂`, the arguments of `Real.expUpper` are below `2 ^ r`, the chain conditions
`coshUpper ρ + θ sinhUpper ρ ≤ κ` and `(1 + 2 θ) sinhUpper ρ ≤ θ κ` hold at `ρ = R² / σsq`, and
`expUpper (q (κ - 1)) - 1 ≤ t₁²` and `expUpper (q ε² / σsq) - 1 ≤ 4 t₂²`. -/
@[expose] def chainAdvantageOk (D r : ℕ) (R ε σsq κ θ : ℚ) (q : ℕ) (t₁ t₂ : ℚ) : Bool :=
  decide (0 < D) && decide (0 < σsq) && decide (0 ≤ θ) && decide (0 ≤ t₁) && decide (0 ≤ t₂) &&
    decide (R ^ 2 / σsq < 2 ^ r) &&
    decide (coshUpper D r (R ^ 2 / σsq) + sinhUpper D r (R ^ 2 / σsq) * θ ≤ κ) &&
    decide (sinhUpper D r (R ^ 2 / σsq) * (1 + 2 * θ) ≤ θ * κ) &&
    decide (q * (κ - 1) < 2 ^ r) && decide (Real.expUpper D r (q * (κ - 1)) - 1 ≤ t₁ ^ 2) &&
    decide (q * ε ^ 2 / σsq < 2 ^ r) &&
    decide (Real.expUpper D r (q * ε ^ 2 / σsq) - 1 ≤ 4 * t₂ ^ 2)

/-- **Kernel-checked advantage of one-dependent records.** In the setting of
`abs_measureReal_chainTraceLaw_sub_le` with rational `R`, `ε`, `σsq`, if
`chainAdvantageOk D r R ε σsq κ θ q t₁ t₂` holds, every test (any set) on the `q` records has
advantage at most `t₁ + t₂`. -/
theorem abs_measureReal_chainTraceLaw_sub_le_of_chainAdvantageOk {S W : Type*} [Fintype W]
    {q d : ℕ} (p : S → Fin (q + 1) → W → ℝ) (hp : ∀ s i w, 0 ≤ p s i w)
    (hp1 : ∀ s i, ∑ w, p s i w = 1) (L : S → Fin q → W → W → Fin d → ℝ)
    {m : S → Fin q → Fin d → ℝ}
    (hm : ∀ s j k, ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * L s j a b k = m s j k)
    {R ε σsq κ θ t₁ t₂ : ℚ} {D r : ℕ} (hok : chainAdvantageOk D r R ε σsq κ θ q t₁ t₂ = true)
    {v : ℝ≥0} (hv : (σsq : ℝ) ≤ v) (hR : ∀ s j a b, ∑ k, (L s j a b k - m s j k) ^ 2 ≤ (R : ℝ) ^ 2)
    (hε : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ (ε : ℝ) ^ 2) (s s' : S)
    (A : Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p s) (L s) v).real A - (chainTraceLaw (p s') (L s') v).real A| ≤ t₁ + t₂ := by
  simp only [chainAdvantageOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hσ⟩, hθ⟩, ht₁⟩, ht₂⟩, hρ⟩, hc⟩, hs⟩, hq₁⟩, hf₁⟩, hq₂⟩, hf₂⟩ := hok
  have hρ0 : 0 ≤ R ^ 2 / σsq := by positivity
  have hcosh := cosh_le_coshUpper hD r hρ (by linarith)
  have hsinh := sinh_le_sinhUpper hD r hρ
  have hσr : (0 : ℝ) < σsq := by exact_mod_cast hσ
  have hθr : (0 : ℝ) ≤ θ := by exact_mod_cast hθ
  have hcr : (coshUpper D r (R ^ 2 / σsq) : ℝ) + sinhUpper D r (R ^ 2 / σsq) * θ ≤ κ := by
    exact_mod_cast hc
  have hsr : (sinhUpper D r (R ^ 2 / σsq) : ℝ) * (1 + 2 * θ) ≤ θ * κ := by exact_mod_cast hs
  push_cast at hcosh hsinh
  have h := abs_measureReal_chainTraceLaw_sub_le p hp hp1 L hm (R := R) (ε := ε) (κ := κ)
    (θ := θ) hσr hv hR hε hθr
    (by nlinarith [mul_le_mul_of_nonneg_right hsinh hθr])
    (by nlinarith [mul_le_mul_of_nonneg_right hsinh (by linarith : (0 : ℝ) ≤ 1 + 2 * θ)])
    s s' A
  refine h.trans (add_le_add ?_ ?_)
  · have he := exp_le_expUpper hD r hq₁
    have hf : ((Real.expUpper D r (q * (κ - 1)) : ℚ) : ℝ) - 1 ≤ (t₁ : ℝ) ^ 2 := by
      exact_mod_cast hf₁
    push_cast at he
    calc √(exp (q * (κ - 1)) - 1) ≤ √((t₁ : ℝ) ^ 2) := sqrt_le_sqrt (by linarith)
      _ = t₁ := sqrt_sq (by exact_mod_cast ht₁)
  · have he := exp_le_expUpper hD r hq₂
    have hf : ((Real.expUpper D r (q * ε ^ 2 / σsq) : ℚ) : ℝ) - 1 ≤ 4 * (t₂ : ℝ) ^ 2 := by
      exact_mod_cast hf₂
    push_cast at he
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc √(exp (q * ε ^ 2 / σsq) - 1) ≤ √((2 * t₂ : ℝ) ^ 2) := sqrt_le_sqrt (by linarith)
      _ = t₂ * 2 := by
          have : (0 : ℝ) ≤ t₂ := by exact_mod_cast ht₂
          rw [sqrt_sq (by linarith)]
          ring

/-! ### A synthetic one-dependent leak -/

/-- A toy record: the masked secret `xor s a` left by the previous block and the fresh mask `b`
of the current block, leaked as the sum of their bits (one sample). Its mean is `1` under both
secrets, but consecutive records share a mask, so the record sequence depends on `s`. -/
private noncomputable def toyLeak {q : ℕ} (s : Bool) (_ : Fin q) (a b : Bool) (_ : Fin 1) : ℝ :=
  (if xor s a then 1 else 0) + if b then 1 else 0

/-- The toy leak's mean under uniform masks is `1`. -/
private theorem toyLeak_mean {q : ℕ} (s : Bool) (j : Fin q) (k : Fin 1) :
    ∑ a, ∑ b, (1 / 2 : ℝ) * (1 / 2) * toyLeak s j a b k = 1 := by
  cases s <;> simp [toyLeak] <;> norm_num

/-- The toy leak stays within `1` of its mean. -/
private theorem toyLeak_dev {q : ℕ} (s : Bool) (j : Fin q) (a b : Bool) :
    ∑ k, (toyLeak s j a b k - 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by
  cases s <;> cases a <;> cases b <;> simp [toyLeak]

/-- The check for `10⁶` records of the toy leak at noise variance `10⁴`
(`R = 1`, `ε = 0`, `κ = 1 + 2 · 10⁻⁸`, `θ = 1.1 · 10⁻⁴`). -/
private theorem toy_chainAdvantageOk :
    chainAdvantageOk (2 ^ 64) 30 1 0 10000 (1 + 1 / 50000000) (11 / 100000) 1000000 (3 / 20)
      (1 / 1000) = true := by
  decide +kernel

/-- `10⁶` toy records at noise variance `10⁴`: every test on all of them jointly has advantage at
most `0.151`, though consecutive records share a mask. -/
private example (A : Set (Fin 1000000 × Fin 1 → ℝ)) :
    |(chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (toyLeak false) 10000).real A -
        (chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (toyLeak true) 10000).real A| ≤
      3 / 20 + 1 / 1000 := by
  have h := abs_measureReal_chainTraceLaw_sub_le_of_chainAdvantageOk
    (fun _ _ _ => (1 / 2 : ℝ)) (fun _ _ _ => by norm_num) (fun _ _ => by simp)
    toyLeak (m := fun _ _ _ => 1) (fun s j k => toyLeak_mean s j k) (R := 1) (ε := 0)
    (σsq := 10000) (κ := 1 + 1 / 50000000) (θ := 11 / 100000) (t₁ := 3 / 20) (t₂ := 1 / 1000)
    toy_chainAdvantageOk (v := 10000)
    (by norm_num) (fun s j a b => by simpa using toyLeak_dev s j a b) (fun _ _ _ => by simp)
    false true A
  simpa using h

/-- The check is not vacuous: at noise variance `1` it rejects the same leak. -/
private example :
    chainAdvantageOk (2 ^ 64) 30 1 0 1 (1 + 1 / 50000000) (11 / 100000) 1000000 (3 / 20)
      (1 / 1000) = false := by
  decide +kernel


end Cslib.Probability
