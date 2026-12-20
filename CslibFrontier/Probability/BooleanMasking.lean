/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Probability.Divergence.HellingerDensity

/-!
# Two-share Boolean masking of one bit under noisy leakage

A secret bit `x` is split into two shares `(r, x ⊕ r)` with a uniform mask `r`, drawn afresh for
every trace. Each share leaks through its own noisy channel, and the two leakages are independent
given the shares: share 1 with value `b` has leakage density `f b`, share 2 with value `b` has
density `g b`. The leakage of one trace under secret `x` then has the density
`p_x (y, z) = (f 0 y · g x z + f 1 y · g (¬x) z) / 2` (`Cslib.Probability.xorMaskDensity`).

**Noise amplification.** The difference and the sum of the two densities factor,
`p₀ - p₁ = (f₀ - f₁)(g₀ - g₁) / 2` and `p₀ + p₁ = (f₀ + f₁)(g₀ + g₁) / 2`, so the triangular
discrimination `∫ (p₀ - p₁)² / (p₀ + p₁)` is half the product of those of the shares. Since
`(√p - √q)² ≤ (p - q)² / (p + q) ≤ 2 (√p - √q)²` pointwise, the Hellinger affinities
`B = ∫ √p √q` satisfy, for any leakage densities,
`1 - B_masked ≤ 4 (1 - B₁) (1 - B₂)` (`Cslib.Probability.one_sub_integral_sqrt_xorMaskDensity_le`).
The single-share terms `1 - Bᵢ` are of the order of the share's signal-to-noise ratio, and the
masked term of the order of their product.

**Gaussian traces.** A trace is `d` samples. In trace `j`, sample `k` is
`ℓ₁ j r k + ℓ₂ j (x ⊕ r) k` plus Gaussian noise of variance `v ≥ σ² > 0`, independent across
samples and traces: both shares contribute to the same samples, as when they are processed in
parallel. The law of the trace is the mixture over the mask, `gaussianMixture μ _ v` of
`Probability/ShiftMixture` with `μ` uniform on `Bool`. Splitting the noise as `v = v/2 + v/2`
writes the trace as the sum of two independent noisy shares; a sum is a measurable function of the
pair, so the pair's bound applies. If the leakage of share `i` changes by at most `|aᵢ|` in
Euclidean norm when the share flips, every measurable test on `N` traces has advantage at most
`√(N a₁² a₂² / (2 σ⁴))` (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_xorMask_sub_le`),
so advantage `δ` needs `2 δ² σ⁴ ≤ N a₁² a₂²` traces
(`Cslib.Probability.two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub`).
Without masking the bound is `√(N a² / (4 σ²))` (`Probability/Distinguishing`): with
`s = a² / σ²` per share, the proved lower bound on the trace count grows from order `1/s` to
order `1/s²`. Shares leaking in
disjoint samples are the special case where `ℓ₁` and `ℓ₂` have disjoint supports.

**What the model excludes.** Every sample is a sum of a function of share 1 and a function of
share 2. Leakage of terms that depend on both shares jointly (glitches, transitions between share
registers, coupling) is not covered: this is the independence condition of
[DucFaustStandaert2015], §2.1 c., p. 405, which names glitches and transition-based leakage as
its usual violations. Only a bit is encoded here (no field-size factor); bytes, gadgets and
composition are later steps of milestone 5 of #10769.

**Comparison** (not used in the proofs). For two shares and `m` measurements with leak-free
refreshing, [DucFaustStandaert2015], Theorem 2, Eq. (8), p. 410, bounds the key-recovery
success by `1 - (1 - (|F| √(t/2))²)^m` when each share's mutual information is at most `t`; for
small `m t` this is about `m |F|² t / 2`, linear in `m`, so the trace count it implies is of order
`1/t` rather than `1/t²`. Their circuit theorems come from [DucDziembowskiFaust2014], whose
footnote 4, p. 438, notes that they give no meaningful bound for `d = 2, 3, 4` shares.

## Main definitions

* `Cslib.Probability.xorMaskDensity`: the leakage density of a masked bit.

## Main results

* `Cslib.Probability.one_sub_integral_sqrt_xorMaskDensity_le`: noise amplification for the
  Hellinger affinity, any leakage densities.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_xorMask_sub_le`: the advantage bound for
  `N` masked Gaussian traces.
* `Cslib.Probability.two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub`: the
  trace count.

## References

* [A. Duc, S. Faust, F.-X. Standaert, *Making Masking Security Proofs Concrete (Or How to Evaluate
  the Security of Any Leaking Device)*][DucFaustStandaert2015], EUROCRYPT 2015.
* [A. Duc, S. Dziembowski, S. Faust, *Unifying Leakage Models: From Probing Attacks to Noisy
  Leakage*][DucDziembowskiFaust2014], EUROCRYPT 2014.
* For the Hellinger affinity and Le Cam's inequality, see `Probability/Divergence/HellingerDensity`
  ([Tsybakov2009], §2.4).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Two pointwise inequalities -/

/-- Pointwise triangular-discrimination sandwich for `p, q ≥ 0`:
`p + q - 2 √p √q ≤ (p - q)² / (p + q) ≤ 2 (p + q - 2 √p √q)`
(since `p + q - 2 √p √q = (√p - √q)²`). -/
private theorem tri_sandwich {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + q - 2 * (√p * √q) ≤ (p - q) ^ 2 / (p + q) ∧
      (p - q) ^ 2 / (p + q) ≤ 2 * (p + q - 2 * (√p * √q)) := by
  have hsub : p + q - 2 * (√p * √q) = (√p - √q) ^ 2 := by
    linear_combination -(Real.sq_sqrt hp) - Real.sq_sqrt hq
  rw [hsub]
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by linarith, by linarith⟩
    simp
  · have hadd : (√p + √q) ^ 2 = p + q + 2 * (√p * √q) := by
      linear_combination Real.sq_sqrt hp + Real.sq_sqrt hq
    have h1 : (p - q) ^ 2 = (√p - √q) ^ 2 * (√p + √q) ^ 2 := by
      linear_combination (p - q + (√p - √q) * (√p + √q)) * (Real.sq_sqrt hq - Real.sq_sqrt hp)
    rw [le_div_iff₀ h, div_le_iff₀ h, h1]
    have hmul : 0 ≤ √p * √q := by positivity
    refine ⟨mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _), ?_⟩
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (√p - √q)]) (sq_nonneg _)

/-! ### The abstract statement -/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y}
  [SFinite ρ₁] [SFinite ρ₂] {f : Bool → X → ℝ} {g : Bool → Y → ℝ}

/-- **The leakage density of a masked bit.** Share 1 with value `b` leaks with density `f b`,
share 2 with value `b` with density `g b`, independently. Under secret `x` with a uniform mask
`r`, the shares are `(r, x ⊕ r)`, so the leakage pair `(y, z)` has density
`(f false y · g x z + f true y · g (!x) z) / 2`. -/
@[expose] noncomputable def xorMaskDensity (f : Bool → X → ℝ) (g : Bool → Y → ℝ) (x : Bool)
    (z : X × Y) : ℝ :=
  (f false z.1 * g x z.2 + f true z.1 * g (!x) z.2) / 2

omit [MeasurableSpace X] [MeasurableSpace Y] [SFinite ρ₁] [SFinite ρ₂] in
private theorem xorMaskDensity_nonneg (hf0 : ∀ b, 0 ≤ f b) (hg0 : ∀ b, 0 ≤ g b) (x : Bool) :
    0 ≤ xorMaskDensity f g x := fun _ =>
  div_nonneg (add_nonneg (mul_nonneg (hf0 _ _) (hg0 _ _)) (mul_nonneg (hf0 _ _) (hg0 _ _)))
    two_pos.le

omit [SFinite ρ₁] [SFinite ρ₂] in
private theorem integrable_xorMaskDensity (hf : ∀ b, Integrable (f b) ρ₁)
    (hg : ∀ b, Integrable (g b) ρ₂) (x : Bool) :
    Integrable (xorMaskDensity f g x) (ρ₁.prod ρ₂) :=
  (((hf false).mul_prod (hg x)).add ((hf true).mul_prod (hg (!x)))).div_const 2

/-- The masked density has integral `1` when the share densities do. -/
private theorem integral_xorMaskDensity (hf : ∀ b, Integrable (f b) ρ₁)
    (hg : ∀ b, Integrable (g b) ρ₂)
    (hf1 : ∀ b, ∫ y, f b y ∂ρ₁ = 1) (hg1 : ∀ b, ∫ z, g b z ∂ρ₂ = 1) (x : Bool) :
    ∫ z, xorMaskDensity f g x z ∂(ρ₁.prod ρ₂) = 1 := by
  unfold xorMaskDensity
  rw [integral_div, integral_add ((hf false).mul_prod (hg x)) ((hf true).mul_prod (hg (!x))),
    integral_prod_mul, integral_prod_mul, hf1, hf1, hg1, hg1]
  norm_num

/-- The triangular-discrimination integrand `(f₀ - f₁)² / (f₀ + f₁)` of a pair of densities. -/
private noncomputable def tri {Z : Type*} (h : Bool → Z → ℝ) (y : Z) : ℝ :=
  (h false y - h true y) ^ 2 / (h false y + h true y)

/-- `∫ (f₀ - f₁)² / (f₀ + f₁) ≤ 4 (1 - ∫ √f₀ √f₁)`, and the integrand is nonnegative and
integrable. -/
private theorem integral_tri_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {h : Bool → Z → ℝ} (h0 : ∀ b, 0 ≤ h b) (hi : ∀ b, Integrable (h b) ρ)
    (h1 : ∀ b, ∫ y, h b y ∂ρ = 1) :
    Integrable (tri h) ρ ∧ 0 ≤ ∫ y, tri h y ∂ρ ∧
      ∫ y, tri h y ∂ρ ≤ 4 * (1 - ∫ y, √(h false y) * √(h true y) ∂ρ) := by
  have hB := integrable_sqrt_mul_sqrt (h0 false) (h0 true) (hi false) (hi true)
  have hS : Integrable (fun y => 2 * (h false y + h true y - 2 * (√(h false y) * √(h true y))))
      ρ := (((hi false).add (hi true)).sub (hB.const_mul 2)).const_mul 2
  have hpt0 (y : Z) : 0 ≤ tri h y :=
    div_nonneg (sq_nonneg _) (add_nonneg (h0 false y) (h0 true y))
  have hm : AEMeasurable (tri h) ρ := by
    have := (hi false).1.aemeasurable
    have := (hi true).1.aemeasurable
    unfold tri
    fun_prop
  have hT : Integrable (tri h) ρ := hS.mono' hm.aestronglyMeasurable <| ae_of_all _ fun y =>
    (Real.norm_of_nonneg (hpt0 y)).trans_le (tri_sandwich (h0 false y) (h0 true y)).2
  refine ⟨hT, integral_nonneg hpt0,
    (integral_mono hT hS fun y => (tri_sandwich (h0 false y) (h0 true y)).2).trans_eq ?_⟩
  rw [integral_const_mul, integral_sub (f := fun y => h false y + h true y)
      ((hi false).add (hi true)) (hB.const_mul 2),
    integral_add (hi false) (hi true), integral_const_mul, h1, h1]
  ring

/-- **Noise amplification by 2-share masking**, for any leakage densities. Let the leakage of
share 1 have density `f b` with respect to `ρ₁` when the share is `b`, that of share 2 density
`g b` with respect to `ρ₂`, the two independent given the shares, and the mask uniform. The
Hellinger affinity of the two masked leakage laws (secret `0` and secret `1`) is close to `1`:
`1 - B_masked ≤ 4 (1 - B₁) (1 - B₂)`, where `Bᵢ` are the affinities of the share leakages. -/
theorem one_sub_integral_sqrt_xorMaskDensity_le (hf0 : ∀ b, 0 ≤ f b) (hg0 : ∀ b, 0 ≤ g b)
    (hf : ∀ b, Integrable (f b) ρ₁) (hg : ∀ b, Integrable (g b) ρ₂)
    (hf1 : ∀ b, ∫ y, f b y ∂ρ₁ = 1) (hg1 : ∀ b, ∫ z, g b z ∂ρ₂ = 1) :
    1 - ∫ z, √(xorMaskDensity f g false z) * √(xorMaskDensity f g true z) ∂(ρ₁.prod ρ₂) ≤
      4 * (1 - ∫ y, √(f false y) * √(f true y) ∂ρ₁) *
        (1 - ∫ z, √(g false z) * √(g true z) ∂ρ₂) := by
  obtain ⟨hTf, hTf0, hIf⟩ := integral_tri_le hf0 hf hf1
  obtain ⟨hTg, hTg0, hIg⟩ := integral_tri_le hg0 hg hg1
  have hp0 := xorMaskDensity_nonneg hf0 hg0
  have hpi := integrable_xorMaskDensity (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf hg
  have hB := integrable_sqrt_mul_sqrt (hp0 false) (hp0 true) (hpi false) (hpi true)
  set p := xorMaskDensity f g with hp
  have hR : Integrable (fun z : X × Y => (p false z + p true z) / 2 - tri f z.1 * tri g z.2 / 4)
      (ρ₁.prod ρ₂) :=
    (((hpi false).add (hpi true)).div_const 2).sub ((hTf.mul_prod hTg).div_const 4)
  -- pointwise: `√p₀ √p₁ ≥ (p₀ + p₁) / 2 - tri f · tri g / 4`
  have hpt (z : X × Y) :
      (p false z + p true z) / 2 - tri f z.1 * tri g z.2 / 4 ≤ √(p false z) * √(p true z) := by
    have hsq := (tri_sandwich (hp0 false z) (hp0 true z)).1
    have hd : p false z - p true z =
        (f false z.1 - f true z.1) * (g false z.2 - g true z.2) / 2 := by
      simp only [hp, xorMaskDensity, Bool.not_false, Bool.not_true]
      ring
    have hs : p false z + p true z =
        (f false z.1 + f true z.1) * (g false z.2 + g true z.2) / 2 := by
      simp only [hp, xorMaskDensity, Bool.not_false, Bool.not_true]
      ring
    have key : (p false z - p true z) ^ 2 / (p false z + p true z) =
        tri f z.1 * tri g z.2 / 2 := by
      rw [hd, hs, tri, tri, div_mul_div_comm]
      generalize (f false z.1 + f true z.1) * (g false z.2 + g true z.2) = D
      ring
    linarith
  have hmain := integral_mono hR hB hpt
  rw [integral_sub (f := fun z => (p false z + p true z) / 2)
      (((hpi false).add (hpi true)).div_const 2) ((hTf.mul_prod hTg).div_const 4),
    integral_div, integral_add (hpi false) (hpi true), integral_div, integral_prod_mul,
    integral_xorMaskDensity hf hg hf1 hg1, integral_xorMaskDensity hf hg hf1 hg1] at hmain
  have hmul : (∫ y, tri f y ∂ρ₁) * (∫ z, tri g z ∂ρ₂) ≤
      (4 * (1 - ∫ y, √(f false y) * √(f true y) ∂ρ₁)) *
        (4 * (1 - ∫ z, √(g false z) * √(g true z) ∂ρ₂)) := by
    gcongr
    linarith
  linarith

/-! ### Gaussian traces -/

variable {d N : ℕ}

/-- A measure on `Bool` assigning real mass `1 / 2` to each singleton assigns `ℝ≥0∞`-mass `2⁻¹` to
each singleton and is a probability measure. -/
private theorem measure_singleton_of_real_eq_half {μ : Measure Bool}
    (hμ : ∀ r, μ.real {r} = 1 / 2) :
    (∀ r, μ {r} = 2⁻¹) ∧ IsProbabilityMeasure μ := by
  have hval (r : Bool) : μ {r} = 2⁻¹ := by
    have hne : μ {r} ≠ ∞ := fun h => by simpa [measureReal_def, h] using hμ r
    rw [← ofReal_measureReal hne, hμ, one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  refine ⟨hval, ⟨?_⟩⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp [hval, ENNReal.mul_inv_cancel]

/-- **The masked trace as a sum of two noisy shares.** With the noise split as `w + w`, the law of
one masked Gaussian trace is the image under `(y, z) ↦ y + z` of the law with the masked density of
two Gaussian share leakages of variance `w`. -/
private theorem gaussianMixture_xorMask_eq_map (μ : Measure Bool) (hμ : ∀ r, μ.real {r} = 1 / 2)
    (ℓ₁ ℓ₂ : Bool → Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (x : Bool) :
    gaussianMixture μ (fun r => ℓ₁ r + ℓ₂ (xor x r)) (w + w) =
      ((volume.prod volume).withDensity fun z => ENNReal.ofReal
        (xorMaskDensity (fun b => gaussProd (ℓ₁ b) w) (fun b => gaussProd (ℓ₂ b) w) x z)).map
        (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2) := by
  let q (b c : Bool) (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal (gaussProd (ℓ₁ b) w z.1) * ENNReal.ofReal (gaussProd (ℓ₂ c) w z.2)
  have hpair (b c : Bool) : Measure.pi (fun k => gaussianReal (ℓ₁ b k + ℓ₂ c k) (w + w)) =
      ((volume.prod volume).withDensity (q b c)).map (fun z => z.1 + z.2) := by
    rw [← map_add_prod_pi_gaussianReal, pi_gaussianReal_eq_withDensity _ hw,
      pi_gaussianReal_eq_withDensity _ hw, prod_withDensity (by fun_prop) (by fun_prop)]
  have hadd : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2 := by fun_prop
  rw [gaussianMixture_eq_sum, Fintype.sum_bool]
  simp only [Pi.add_apply, (measure_singleton_of_real_eq_half hμ).1, hpair, Bool.xor_true,
    Bool.xor_false, ← Measure.map_smul _ hadd.aemeasurable,
    ← withDensity_smul' _ _ (by simp : (2⁻¹ : ℝ≥0∞) ≠ ∞)]
  rw [add_comm, ← Measure.map_add _ _ hadd,
    ← withDensity_add_left (f := 2⁻¹ • q false x) (by unfold q; fun_prop)]
  congr 2 with z
  have g0 (c : Fin d → ℝ) (y : Fin d → ℝ) := gaussProd_nonneg c w y
  simp only [xorMaskDensity, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (mul_nonneg (g0 _ _) (g0 _ _)) (mul_nonneg (g0 _ _) (g0 _ _)),
    ENNReal.ofReal_mul (g0 _ _), ENNReal.ofReal_mul (g0 _ _),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_add]

/-- The affinity of two Gaussian share leakages of variance `w ≥ σsq / 2` whose means differ by at
most `|a|`: `0 ≤ 1 - B ≤ a² / (4 σsq)`. -/
private theorem one_sub_integral_sqrt_gaussProd_le {c₀ c₁ : Fin d → ℝ} {a σsq : ℝ} {w : ℝ≥0}
    (hσ : 0 < σsq) (hw2 : σsq ≤ 2 * (w : ℝ)) (hc : ∑ k, (c₀ k - c₁ k) ^ 2 ≤ a ^ 2) :
    0 ≤ 1 - ∫ y, √(gaussProd c₀ w y) * √(gaussProd c₁ w y) ∧
      1 - ∫ y, √(gaussProd c₀ w y) * √(gaussProd c₁ w y) ≤ a ^ 2 / (4 * σsq) := by
  have hw : w ≠ 0 := fun h => by linarith [show (w : ℝ) = 0 from mod_cast h]
  rw [show (∫ y, √(gaussProd c₀ w y) * √(gaussProd c₁ w y)) = _ from
    integral_sqrt_prod_gaussianPDFReal_mul_sqrt _ _ hw, neg_div]
  set u := (∑ k, (c₀ k - c₁ k) ^ 2) / (8 * (w : ℝ))
  have hu : 0 ≤ u := by positivity
  refine ⟨by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hu)],
    (by linarith [Real.add_one_le_exp (-u)] : 1 - Real.exp (-u) ≤ u).trans ?_⟩
  exact div_le_div₀ (sq_nonneg a) hc (by positivity) (by linarith)

/-- The law of `N` masked Gaussian traces is the image, under adding the two shares' leakages in
every trace, of the product of the masked pair laws with noise variance `w` per share. -/
private theorem pi_gaussianMixture_xorMask_eq_map (μ : Measure Bool)
    (hμ : ∀ r, μ.real {r} = 1 / 2) (ℓ₁ ℓ₂ : Fin N → Bool → Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0)
    (x : Bool) :
    (Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j (xor x r)) (w + w)) =
      ((Measure.pi fun _ : Fin N => volume.prod volume).withDensity fun y =>
        ENNReal.ofReal (∏ j, xorMaskDensity (fun b => gaussProd (ℓ₁ j b) w)
          (fun b => gaussProd (ℓ₂ j b) w) x (y j))).map (fun y j => (y j).1 + (y j).2) := by
  have : IsProbabilityMeasure μ := (measure_singleton_of_real_eq_half hμ).2
  set q : Fin N → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun j =>
    xorMaskDensity (fun b => gaussProd (ℓ₁ j b) w) (fun b => gaussProd (ℓ₂ j b) w) x
  have : ∀ j, IsFiniteMeasure ((volume.prod volume).withDensity fun z =>
      ENNReal.ofReal (q j z)) := fun j => isFiniteMeasure_withDensity_ofReal
    (integrable_xorMaskDensity (fun _ => integrable_gaussProd _ _)
      (fun _ => integrable_gaussProd _ _) x).2
  have : ∀ j, SigmaFinite ((((volume.prod volume).withDensity fun z => ENNReal.ofReal
      (q j z))).map fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2) := fun j =>
    gaussianMixture_xorMask_eq_map μ hμ (ℓ₁ j) (ℓ₂ j) hw x ▸ inferInstance
  simp only [gaussianMixture_xorMask_eq_map μ hμ _ _ hw x]
  rw [← Measure.pi_map_pi (f := fun _ (z : (Fin d → ℝ) × (Fin d → ℝ)) => z.1 + z.2)
    (fun _ => by fun_prop), Measure.pi_withDensity
    (f := fun j z => ENNReal.ofReal (q j z)) fun j => by unfold q xorMaskDensity; fun_prop]
  congr 2 with y
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ => xorMaskDensity_nonneg
    (fun _ => gaussProd_nonneg _ _) (fun _ => gaussProd_nonneg _ _) x (y j)).symm

/-- **Advantage bound for masked Gaussian traces.** In trace `j` of `N`, a fresh uniform mask `r`
(law `μ`) splits the secret bit into the shares `(r, x ⊕ r)`, and sample `k` is
`ℓ₁ j r k + ℓ₂ j (x ⊕ r) k` plus Gaussian noise of variance `v ≥ σsq > 0`, independent across
samples and traces: secret `0` has the shares `(r, r)`, secret `1` has `(r, !r)`. If flipping
share `i` changes its contribution to every trace by at most `|aᵢ|` in Euclidean norm, every
measurable test on the record has advantage at most `√(N a₁² a₂² / (2 σsq²))`. -/
theorem abs_measureReal_pi_gaussianMixture_xorMask_sub_le (μ : Measure Bool)
    (hμ : ∀ r, μ.real {r} = 1 / 2) {ℓ₁ ℓ₂ : Fin N → Bool → Fin d → ℝ}
    {a₁ a₂ σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (h₁ : ∀ j, ∑ k, (ℓ₁ j false k - ℓ₁ j true k) ^ 2 ≤ a₁ ^ 2)
    (h₂ : ∀ j, ∑ k, (ℓ₂ j false k - ℓ₂ j true k) ^ 2 ≤ a₂ ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j r) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j (!r)) v).real A| ≤
      √(N * a₁ ^ 2 * a₂ ^ 2 / (2 * σsq ^ 2)) := by
  set w : ℝ≥0 := v / 2 with hwv
  have hw2 : σsq ≤ 2 * (w : ℝ) := by linarith [show (w : ℝ) = (v : ℝ) / 2 by simp [hwv]]
  have hw : w ≠ 0 := fun h => by linarith [show (w : ℝ) = 0 from mod_cast h]
  have h0 := pi_gaussianMixture_xorMask_eq_map μ hμ ℓ₁ ℓ₂ hw false
  have h1 := pi_gaussianMixture_xorMask_eq_map μ hμ ℓ₁ ℓ₂ hw true
  simp only [Bool.false_xor, Bool.true_xor] at h0 h1
  have hmap : Measurable fun y : Fin N → (Fin d → ℝ) × (Fin d → ℝ) => fun j => (y j).1 + (y j).2 :=
    by fun_prop
  have hkey : (2 * N : ℝ) * (a₁ ^ 2 * a₂ ^ 2 / (4 * σsq ^ 2)) =
      N * a₁ ^ 2 * a₂ ^ 2 / (2 * σsq ^ 2) := by ring
  rw [(add_halves v).symm, h0, h1, map_measureReal_apply hmap hA, map_measureReal_apply hmap hA,
    ← hkey]
  refine abs_measureReal_pi_withDensity_sub_le_sqrt (q := fun x j =>
    xorMaskDensity (fun b => gaussProd (ℓ₁ j b) w) (fun b => gaussProd (ℓ₂ j b) w) x)
    (h := a₁ ^ 2 * a₂ ^ 2 / (4 * σsq ^ 2))
    (fun x j => xorMaskDensity_nonneg (fun _ => gaussProd_nonneg _ _)
      (fun _ => gaussProd_nonneg _ _) x)
    (fun x j => integrable_xorMaskDensity (fun _ => integrable_gaussProd _ _)
      (fun _ => integrable_gaussProd _ _) x)
    (fun x j => integral_xorMaskDensity (fun _ => integrable_gaussProd _ _)
      (fun _ => integrable_gaussProd _ _) (fun _ => integral_gaussProd _ hw)
      (fun _ => integral_gaussProd _ hw) x) (fun j => ?_) (hmap hA)
  have hm := one_sub_integral_sqrt_xorMaskDensity_le (ρ₁ := volume) (ρ₂ := volume)
    (f := fun b => gaussProd (ℓ₁ j b) w) (g := fun b => gaussProd (ℓ₂ j b) w)
    (fun _ => gaussProd_nonneg _ _) (fun _ => gaussProd_nonneg _ _)
    (fun _ => integrable_gaussProd _ _) (fun _ => integrable_gaussProd _ _)
    (fun _ => integral_gaussProd _ hw) (fun _ => integral_gaussProd _ hw)
  obtain ⟨u0, u1⟩ := one_sub_integral_sqrt_gaussProd_le hσ hw2 (h₁ j)
  obtain ⟨v0, v1⟩ := one_sub_integral_sqrt_gaussProd_le hσ hw2 (h₂ j)
  calc 1 - a₁ ^ 2 * a₂ ^ 2 / (4 * σsq ^ 2)
      = 1 - 4 * (a₁ ^ 2 / (4 * σsq)) * (a₂ ^ 2 / (4 * σsq)) := by ring
    _ ≤ 1 - 4 * (1 - ∫ y, √(gaussProd (ℓ₁ j false) w y) * √(gaussProd (ℓ₁ j true) w y)) *
          (1 - ∫ z, √(gaussProd (ℓ₂ j false) w z) * √(gaussProd (ℓ₂ j true) w z)) := by gcongr
    _ ≤ _ := by linarith

/-- **Trace count for masked Gaussian traces.** In the setting of
`abs_measureReal_pi_gaussianMixture_xorMask_sub_le`, a test with advantage at least `δ ≥ 0` needs
`2 δ² σsq² ≤ N a₁² a₂²`. -/
theorem two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub (μ : Measure Bool)
    (hμ : ∀ r, μ.real {r} = 1 / 2) {ℓ₁ ℓ₂ : Fin N → Bool → Fin d → ℝ}
    {a₁ a₂ σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (h₁ : ∀ j, ∑ k, (ℓ₁ j false k - ℓ₁ j true k) ^ 2 ≤ a₁ ^ 2)
    (h₂ : ∀ j, ∑ k, (ℓ₂ j false k - ℓ₂ j true k) ^ 2 ≤ a₂ ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j r) v).real A -
        (Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j (!r)) v).real A|) :
    2 * δ ^ 2 * σsq ^ 2 ≤ N * a₁ ^ 2 * a₂ ^ 2 := by
  have h := (Real.le_sqrt hδ (by positivity)).mp
    (hadv.trans (abs_measureReal_pi_gaussianMixture_xorMask_sub_le μ hμ hσ hv h₁ h₂ hA))
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-! ### A witness: a masked bit needs `5000` traces for advantage `1/2` -/

/-- The uniform law of the mask. -/
private noncomputable def maskLaw : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)

private theorem maskLaw_real (r : Bool) : maskLaw.real {r} = 1 / 2 := by
  cases r <;> simp [maskLaw, measureReal_def]

/-- The leakage of a share in a one-sample trace: its value, `0` or `1`. -/
private def shareLeak {N : ℕ} (_ : Fin N) (b : Bool) : Fin 1 → ℝ := fun _ => if b then 1 else 0

/-- Both shares leak their values into one sample `r + (x ⊕ r) + noise` of variance `v ≥ 100`:
the mask, noise, and leakage hypotheses are satisfiable, and any measurable test with advantage
`1/2` requires at least `5000` traces (versus `100` from the unmasked bound). -/
private example {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {A : Set (Fin N → Fin 1 → ℝ)}
    (hA : MeasurableSet A)
    (hadv : 1 / 2 ≤ |(Measure.pi fun j => gaussianMixture maskLaw
        (fun r => shareLeak j r + shareLeak j r) v).real A -
      (Measure.pi fun j => gaussianMixture maskLaw
        (fun r => shareLeak j r + shareLeak j (!r)) v).real A|) :
    (5000 : ℝ) ≤ N := by
  have hs (j : Fin N) : ∑ k, (shareLeak j false k - shareLeak j true k) ^ 2 ≤ 1 ^ 2 := by
    simp [shareLeak]
  have := two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub maskLaw
    maskLaw_real (by norm_num : (0 : ℝ) < 100) hv hs hs hA (by norm_num) hadv
  linarith

end Cslib.Probability
