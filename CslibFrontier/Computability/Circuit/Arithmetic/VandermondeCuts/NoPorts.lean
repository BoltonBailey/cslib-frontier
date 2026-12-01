/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts
public import CslibFrontier.Probability.LogisticGrid
import CslibFrontier.Probability.BernsteinUniform
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pricing the cuts in the absence of ports

In characteristic two without ports, the manuscript of #8623
[Anonymous, Proposition 13][Anonymous2026MonotoneCNF] bounds the number `L` of cuts in a common list
writing every Vandermonde minor table `T_C` as a sum of products:
`log (2 L) = Ω(√d / log (2 d) ^ (5 / 4))` (`Cslib.Circuits.NoPortsCutBound`). This file proves that
bound (`Cslib.Circuits.noPortsCutBound_of_noPortsSources`) from the statements it uses, collected in
`Cslib.Circuits.NoPortsSources`. These are results of [OpenAI2026HamiltonianPermanent], taken as
hypotheses, and the one-bias-per-site bound, which `Cslib.Circuits.biasBound_of_flagSources` proves
from further results of that paper:

* **the lamp certificate** (Theorems 6.1 and 7.1; Lemma 11 of the manuscript): sites `u_i` and, for
  each cut `j`, suppliers `z_{ji}` whose pairings `a_{ji}` with the sites satisfy
  `|a_{ji}| ≤ ‖z_{ji}‖`, `‖z_{ji}‖² = O(m + q)` and `∑ i, a_{ji} ≥ c d / √m`, where `m = log (2 d)`
  and `q = log (2 L)`;
* **the price of a sum of cut products** (Lemmas 2.2 and 11.1 and weighted transport): for every
  displacement `τ ≥ 0` of the suppliers, the weighted price of every Vandermonde minor table `T_C`,
  at distinct parameters, is at most the transport cost `∑ i, A(r_{ji}, t_i)` of some cut `j` plus
  `O(√m q)`, where `A(r, t) = r log (1 + e^{t/r})` (`Real.transportCost`) and
  `r_{ji}² = 1 - 2 τ a_{ji} + τ² ‖z_{ji}‖²` by the cone law;
* **the one-bias-per-site bound** (`Cslib.Circuits.BiasBound`): for biases `θ_i` independent and
  uniform on the `d²` midpoints of `[-M, M]`, `M = 100 m`, with probability at least `3/4` some
  Vandermonde minor table `T_C`, at distinct parameters, has weighted price at least
  `S(θ) - B M log d`, where `S(θ) = ∑ i, A(1, θ_i)`. This is a variant of Lemma 12 of the
  manuscript, which draws the biases from `d` midpoints and bounds the expected deficit by `O(m²)`;
  both follow from the flags of [OpenAI2026HamiltonianPermanent, Sections 9–10] by the same
  argument.

The proof differs from the manuscript's, which averages the exponential moments of the transport
cost over the biases. Here, choose biases for which every cut saves
`τ ∑ i, a_{ji} h(θ_i)` in transport, where `h = ∂_r A(1, ·)` is the entropy
(`Real.softplusEntropy`): its mean is `Ω(d / m^{3/2})` and Bernstein's inequality makes it fail for
one cut with probability `e^{-Ω(d / (m² (m + q)))}`, so a union bound over the `L` cuts applies
while `q` is small. With `τ = m^{3/4} / √d` the second-order expansion of `A`
(`Real.transportCost_le`) gives every cut a saving of `Ω(√d / m^{3/4})`, which exceeds the costs
`O(M log d)`, `O(√m (m + q))` and `O(√m q)` unless `q = Ω(√d / m^{5/4})`.

## Main definitions

* `Cslib.Circuits.biasRange`, `Cslib.Circuits.biasOf`, `Cslib.Circuits.transportBudget`,
  `Cslib.Circuits.supplyDistance`.
* `Cslib.Circuits.CutPricing`, `Cslib.Circuits.BiasBound`, `Cslib.Circuits.NoPortsSources`.

## Main results

* `Cslib.Circuits.transportCost_supplyDistance_le`: the saving of one site.
* `Cslib.Circuits.noPortsCutBound_of_noPortsSources`: the no-ports cut bound from the sources.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemmas 11 and 12 and Proposition 13][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorems 6.1 and 7.1,
  Lemmas 2.2 and 11.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Real Filter
open scoped BigOperators

/-! ### Biases and transport -/

/-- The range `M = 100 log (2 d)` of the biases. -/
@[expose] noncomputable def biasRange (d : ℕ) : ℝ := 100 * log (2 * d)

/-- The biases at a choice `θ` of grid points: the midpoints of `d²` equal subintervals of
`[-M, M]`. -/
@[expose] noncomputable def biasOf (d : ℕ) (θ : Fin d → Fin (d ^ 2)) (i : Fin d) : ℝ :=
  midpointGrid (d ^ 2) (biasRange d) (θ i)

/-- The transport budget `S(t) = ∑ i, A(1, t_i)` for supplying every site from the tip. -/
@[expose] noncomputable def transportBudget {d : ℕ} (t : Fin d → ℝ) : ℝ := ∑ i, softplus (t i)

/-- The distance from a unit site to a supplier `τ z` with pairing `a` and norm `ρ`, by the cone
law: `√(1 - 2 τ a + τ² ρ²)`. -/
@[expose] noncomputable def supplyDistance (τ a ρ : ℝ) : ℝ := √(1 - 2 * τ * a + τ ^ 2 * ρ ^ 2)

/-! ### The interface -/

/-- What the lamp certificate and the weighted spectral prices supply for one list of `L` cuts:
the weighted price of each minor table at each choice of biases, and for each cut and site the
pairing `a_{ji}` of the site with its supplier and the norm `ρ_{ji}` of the supplier. -/
structure CutPricing (K : Type*) [Field K] (d L : ℕ) where
  /-- The weighted price `B_t(T_C)` of the minor table of `C` with biases `t`. -/
  price : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ
  /-- The pairing of site `i` with its supplier on cut `j`. -/
  pairing : Fin L → Fin d → ℝ
  /-- The norm of the supplier of site `i` on cut `j`. -/
  supplierNorm : Fin L → Fin d → ℝ
  /-- Cauchy–Schwarz for a unit site. -/
  abs_pairing_le : ∀ j i, |pairing j i| ≤ supplierNorm j i

/-- The bounds of a lamp certificate with constants `lamp`, `radius` and `sharing`: the suppliers
have squared norms at most `radius (m + q)`, every cut has total pairing at least `lamp d / √m`, and
for every displacement `τ ≥ 0` with `τ ρ_{ji} ≤ 1/4` the weighted price of every Vandermonde minor
table, at distinct parameters `v`, is at most the transport cost of some cut plus `sharing √m q`,
where `m = log (2 d)` and `q = log (2 L)`. The displacements are those of the proof: with
`τ ρ ≤ 1/4` the cone law keeps every supply distance between `1/2` and `2`, where
`Real.transportCost` is the transport term of the manuscript's rule (W3) (at distance zero that rule
reads `max 0 t`). -/
@[expose] def CutPricing.Certifies {K : Type*} [Field K] {d L : ℕ} (P : CutPricing K d L)
    (lamp radius sharing : ℝ) : Prop :=
  (∀ j i, P.supplierNorm j i ^ 2 ≤ radius * (log (2 * d) + log (2 * L))) ∧
    (∀ j, lamp * d / √(log (2 * d)) ≤ ∑ i, P.pairing j i) ∧
    ∀ (t : Fin d → ℝ) (v : Fin d → K), Function.Injective v → ∀ τ : ℝ, 0 ≤ τ →
      (∀ j i, τ * P.supplierNorm j i ≤ 1 / 4) →
        ∃ j, P.price t (Matrix.rectVandermonde v 1 (d / 2)).transpose ≤
      (∑ i, transportCost (supplyDistance τ (P.pairing j i) (P.supplierNorm j i)) (t i)) +
        sharing * √(log (2 * d)) * log (2 * L)

open scoped Classical in
/-- **The one-bias-per-site bound**, a variant of [Anonymous, Lemma 12][Anonymous2026MonotoneCNF]
with `d²` grid points and a bound in probability instead of in expectation: for biases uniform on
the grid, with probability at least `3/4` some Vandermonde minor table, at distinct parameters `v`,
has weighted price at least `S(θ) - B M log d`. -/
@[expose] def BiasBound {K : Type*} [CommRing K] (d : ℕ) (B : ℝ)
    (price : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ) : Prop :=
  (3 / 4 : ℝ) * Fintype.card (Fin d → Fin (d ^ 2)) ≤
    #{θ : Fin d → Fin (d ^ 2) | ∃ v : Fin d → K, Function.Injective v ∧
      transportBudget (biasOf d θ) - B * biasRange d * log d ≤
        price (biasOf d θ) (Matrix.rectVandermonde v 1 (d / 2)).transpose}

/-- **The no-ports sources**, over an infinite field. For every list of `L` cuts with both sides of
at least `d / 3` coordinates writing every Vandermonde minor table as a sum of products, the lamp
certificate and the weighted prices of [OpenAI2026HamiltonianPermanent] supply a
`Cslib.Circuits.CutPricing` with the bounds used by the manuscript, with absolute constants, for
every large `d`. -/
structure NoPortsSources (K : Type*) [Field K] where
  /-- The field is infinite. -/
  infinite : Infinite K
  /-- The lamp constant `c` in `∑ i, a_{ji} ≥ c d / √m`. -/
  lamp : ℝ
  lamp_pos : 0 < lamp
  /-- The radius constant `C` in `ρ_{ji}² ≤ C (m + q)`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant of the cost `O(√m q)` of sharing the summand index. -/
  sharing : ℝ
  sharing_nonneg : 0 ≤ sharing
  /-- The constant `B` of the one-bias-per-site bound. -/
  bias : ℝ
  bias_nonneg : 0 ≤ bias
  /-- The certificate for one list of cuts, for every large `d`. -/
  exists_cutPricing : ∀ᶠ d : ℕ in atTop, ∀ L : ℕ, Even d →
    VandermondeCutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
    ∃ P : CutPricing K d L, P.Certifies lamp radius sharing ∧ BiasBound d bias P.price

/-! ### The saving of one site -/

/-- **The saving of one site.** If `|a| ≤ ρ ≤ R` and `0 ≤ τ R ≤ 1/4`, supplying a site with bias
`t` from the displaced supplier costs at most `A(1, t) - τ a h(t) + 25 τ² R² ψ(t)`. -/
theorem transportCost_supplyDistance_le {τ a ρ R : ℝ} (t : ℝ) (hτ : 0 ≤ τ) (ha : |a| ≤ ρ)
    (hρ : ρ ≤ R) (hτR : τ * R ≤ 1 / 4) :
    transportCost (supplyDistance τ a ρ) t ≤
      softplus t - τ * a * softplusEntropy t + 25 * τ ^ 2 * R ^ 2 * logisticEnvelope t := by
  have hR : 0 ≤ R := (abs_nonneg a).trans (ha.trans hρ)
  have hρ0 : 0 ≤ ρ := (abs_nonneg a).trans ha
  have hτR0 : 0 ≤ τ * R := mul_nonneg hτ hR
  set x := -2 * τ * a + τ ^ 2 * ρ ^ 2 with hx
  have hρ2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
  have hta : |τ * a| ≤ τ * R := by
    rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_mul_of_nonneg_left (ha.trans hρ) hτ
  have hxabs : |x| ≤ 9 / 4 * (τ * R) := by
    have h1 : |x| ≤ 2 * |τ * a| + τ ^ 2 * ρ ^ 2 := by
      rw [hx]
      refine (abs_add_le _ _).trans ?_
      rw [show -2 * τ * a = -2 * (τ * a) by ring, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ τ ^ 2 * ρ ^ 2)]
      norm_num
    have h2 : τ ^ 2 * ρ ^ 2 ≤ (τ * R) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hρ2 (sq_nonneg τ)
    nlinarith
  have hx1 : |x| ≤ 9 / 16 := by linarith
  have hxl := neg_abs_le x
  have hxu := le_abs_self x
  have hr : supplyDistance τ a ρ = √(1 + x) := by
    rw [supplyDistance, hx]; ring_nf
  set r := supplyDistance τ a ρ
  have hrup : r ≤ 1 + x / 2 := by
    rw [hr, Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg x]
  have hrlow : 1 + x / 2 - x ^ 2 / 2 ≤ r := by
    have hx2 : x ^ 2 ≤ |x| * (9 / 16) := by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    have hb : 0 ≤ 1 + x / 2 - x ^ 2 / 2 := by nlinarith
    rw [hr]
    calc 1 + x / 2 - x ^ 2 / 2 = √((1 + x / 2 - x ^ 2 / 2) ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ √(1 + x) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x, sq_abs x, abs_nonneg x])
  have hr12 : 1 / 2 ≤ r := by nlinarith [sq_abs x, abs_nonneg x]
  have hr2 : r ≤ 2 := by linarith
  have hexp := transportCost_le t hr12 hr2
  have hh0 := softplusEntropy_nonneg t
  have hh2 := softplusEntropy_le_envelope t
  have hψ : 0 ≤ logisticEnvelope t := by unfold logisticEnvelope; positivity
  -- The linear term.
  have hlin : (r - 1) * softplusEntropy t ≤
      -(τ * a) * softplusEntropy t + (τ * R) ^ 2 * logisticEnvelope t := by
    have h1 : (r - 1) * softplusEntropy t ≤ x / 2 * softplusEntropy t :=
      mul_le_mul_of_nonneg_right (by linarith) hh0
    have h2 : x / 2 = -(τ * a) + τ ^ 2 * ρ ^ 2 / 2 := by rw [hx]; ring
    have h3 : τ ^ 2 * ρ ^ 2 / 2 * softplusEntropy t ≤ (τ * R) ^ 2 * logisticEnvelope t := by
      have : τ ^ 2 * ρ ^ 2 ≤ (τ * R) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hρ2 (sq_nonneg τ)
      have h4 : τ ^ 2 * ρ ^ 2 / 2 * softplusEntropy t ≤
          (τ * R) ^ 2 / 2 * (2 * logisticEnvelope t) :=
        mul_le_mul (by linarith) hh2 hh0 (by positivity)
      linarith
    rw [h2] at h1
    nlinarith
  -- The quadratic term.
  have hquad :
      4 * (r - 1) ^ 2 * logisticEnvelope t ≤ 81 / 4 * (τ * R) ^ 2 * logisticEnvelope t := by
    have habs : |r - 1| ≤ |x| := by
      rw [abs_le]
      constructor
      · have hx2 : x ^ 2 ≤ |x| * (9 / 16) := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        nlinarith
      · linarith
    have hsq : (r - 1) ^ 2 ≤ (9 / 4 * (τ * R)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans hxabs) 2
    nlinarith
  calc transportCost r t
      ≤ softplus t + (r - 1) * softplusEntropy t + 4 * (r - 1) ^ 2 * logisticEnvelope t := hexp
    _ ≤ softplus t - τ * a * softplusEntropy t + 25 * τ ^ 2 * R ^ 2 * logisticEnvelope t := by
        nlinarith

/-! ### Choosing the biases -/

/-- The average of a function of one coordinate of a uniform tuple. -/
private theorem expect_comp_apply {G : Type*} [Fintype G] [Nonempty G] {d : ℕ} (F : G → ℝ)
    (i : Fin d) : 𝔼 θ : Fin d → G, F (θ i) = 𝔼 ℓ, F ℓ := by
  rw [← Fintype.expect_expect_update _ i]
  simp only [Function.update_self, Fintype.expect_const]

open scoped Classical in
/-- **Choosing the biases.** Let `μ` and `E` be the grid averages of the entropy and the
envelope. If `2 t₀ ≤ μ ∑ i, a_{ji}` for every cut, the suppliers have squared norms at most `R²`,
and `L e^{-t₀² / (2 (4 d R² E + R t₀ / 3))} ≤ 1/4`, then some biases give every cut the transport
saving `t₀ ≤ ∑ i, a_{ji} h(θ_i)`, keep `∑ i, ψ(θ_i) ≤ 8 d E`, and satisfy the one-bias-per-site
bound. -/
private theorem exists_good_bias {K : Type*} [Field K] {d L : ℕ} (hd : 0 < d) (P : CutPricing K d L)
    {R2 B t₀ : ℝ} (hR2 : ∀ j i, P.supplierNorm j i ^ 2 ≤ R2) (ht₀ : 0 ≤ t₀)
    (hmean : ∀ j, 2 * t₀ ≤
      (𝔼 ℓ, softplusEntropy (midpointGrid (d ^ 2) (biasRange d) ℓ)) * ∑ i, P.pairing j i)
    (hunion : L * exp (-t₀ ^ 2 / (2 * (d * (4 * R2 *
      𝔼 ℓ, logisticEnvelope (midpointGrid (d ^ 2) (biasRange d) ℓ)) + √R2 * t₀ / 3))) ≤ 1 / 4)
    (hbias : BiasBound d B P.price) :
    ∃ θ : Fin d → Fin (d ^ 2),
      (∀ j, t₀ ≤ ∑ i, P.pairing j i * softplusEntropy (biasOf d θ i)) ∧
      ∑ i, logisticEnvelope (biasOf d θ i) ≤
        8 * d * 𝔼 ℓ, logisticEnvelope (midpointGrid (d ^ 2) (biasRange d) ℓ) ∧
      ∃ v : Fin d → K, Function.Injective v ∧
        transportBudget (biasOf d θ) - B * biasRange d * log d ≤
          P.price (biasOf d θ) (Matrix.rectVandermonde v 1 (d / 2)).transpose := by
  have : NeZero (d ^ 2) := ⟨by positivity⟩
  set g : Fin (d ^ 2) → ℝ := midpointGrid (d ^ 2) (biasRange d)
  obtain ⟨μ, hμ⟩ : ∃ μ, 𝔼 ℓ, softplusEntropy (g ℓ) = μ := ⟨_, rfl⟩
  obtain ⟨E, hEq⟩ : ∃ E, 𝔼 ℓ, logisticEnvelope (g ℓ) = E := ⟨_, rfl⟩
  simp only [hμ] at hmean
  simp only [hEq] at hunion ⊢
  set N := (Fintype.card (Fin d → Fin (d ^ 2)) : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hbiasOf (θ : Fin d → Fin (d ^ 2)) (i : Fin d) : biasOf d θ i = g (θ i) := rfl
  have hh0 (t : ℝ) := softplusEntropy_nonneg t
  have hh1 (t : ℝ) := softplusEntropy_le_one t
  have hψ0 (t : ℝ) : 0 ≤ logisticEnvelope t := by unfold logisticEnvelope; positivity
  have hψpos (t : ℝ) : 0 < logisticEnvelope t := by unfold logisticEnvelope; positivity
  have hμ0 : 0 ≤ μ := hμ ▸ expect_nonneg fun ℓ _ => hh0 _
  have hμ1 : μ ≤ 1 := hμ ▸ expect_le univ_nonempty fun ℓ _ => hh1 _
  have hE : 0 < E := hEq ▸ expect_pos (fun ℓ _ => hψpos _) univ_nonempty
  have hμE : μ ≤ 2 * E := by
    rw [← hμ, ← hEq, mul_expect]
    exact expect_le_expect fun ℓ _ => softplusEntropy_le_envelope _
  -- Bernstein for one cut.
  set Θ := Fin d → Fin (d ^ 2)
  let bad (j : Fin L) : Finset Θ := {θ | ∑ i, P.pairing j i * softplusEntropy (g (θ i)) < t₀}
  set X := exp (-t₀ ^ 2 / (2 * (d * (4 * R2 * E) + √R2 * t₀ / 3)))
  have hbad (j : Fin L) : ((bad j).card : ℝ) ≤ X * N := by
    have hρ (i : Fin d) : |P.pairing j i| ≤ √R2 :=
      (P.abs_pairing_le j i).trans (Real.le_sqrt_of_sq_le (hR2 j i))
    have hR20 : 0 ≤ R2 := (sq_nonneg _).trans (hR2 j ⟨0, hd⟩)
    let f (i : Fin d) (ℓ : Fin (d ^ 2)) : ℝ := P.pairing j i * (μ - softplusEntropy (g ℓ))
    have hB := ProbabilityTheory.card_filter_sum_ge_le_bernstein (G := Fin (d ^ 2)) f
      (b := √R2) (ε := t₀) (s2 := fun _ => 4 * R2 * E) (Real.sqrt_nonneg _)
      (fun _ => by positivity) ht₀
      (fun i => by
        simp only [f, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hμ, sub_self,
          mul_zero, le_refl])
      (fun i ℓ => by
        have h1 : |μ - softplusEntropy (g ℓ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hh0 (g ℓ), hh1 (g ℓ)]
        calc f i ℓ ≤ |f i ℓ| := le_abs_self _
          _ = |P.pairing j i| * |μ - softplusEntropy (g ℓ)| := abs_mul _ _
          _ ≤ √R2 * 1 := mul_le_mul (hρ i) h1 (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = √R2 := mul_one _)
      (fun i => by
        have ha2 : P.pairing j i ^ 2 ≤ R2 := by
          rw [← sq_abs]
          calc |P.pairing j i| ^ 2 ≤ √R2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hρ i) 2
            _ = R2 := Real.sq_sqrt hR20
        have hpt (ℓ : Fin (d ^ 2)) : f i ℓ ^ 2 ≤ R2 * (μ + softplusEntropy (g ℓ)) := by
          have h0 := hh0 (g ℓ)
          have h1 := hh1 (g ℓ)
          have hsq : (μ - softplusEntropy (g ℓ)) ^ 2 ≤ μ + softplusEntropy (g ℓ) := by nlinarith
          calc f i ℓ ^ 2 = P.pairing j i ^ 2 * (μ - softplusEntropy (g ℓ)) ^ 2 := by
                simp only [f]; ring
            _ ≤ R2 * (μ + softplusEntropy (g ℓ)) :=
                mul_le_mul ha2 hsq (sq_nonneg _) hR20
        calc 𝔼 ℓ, f i ℓ ^ 2 ≤ 𝔼 ℓ, R2 * (μ + softplusEntropy (g ℓ)) :=
              expect_le_expect fun ℓ _ => hpt ℓ
          _ = R2 * (2 * μ) := by
              rw [← mul_expect, expect_add_distrib, Fintype.expect_const, hμ]; ring
          _ ≤ 4 * R2 * E := by nlinarith)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
    refine le_trans (Nat.cast_le.mpr (card_le_card fun θ hθ => ?_)) hB
    simp only [bad, mem_filter, mem_univ, true_and] at hθ ⊢
    have hsum : ∑ i, f i (θ i) =
        μ * ∑ i, P.pairing j i - ∑ i, P.pairing j i * softplusEntropy (g (θ i)) := by
      simp only [f, mul_sub, sum_sub_distrib, mul_sum]
      congr 1; exact sum_congr rfl fun i _ => by ring
    rw [hsum]
    have := hmean j
    linarith
  -- Markov for the envelope.
  let badψ : Finset Θ := {θ | 8 * d * E < ∑ i, logisticEnvelope (g (θ i))}
  have hbadψ : (badψ.card : ℝ) ≤ N / 8 := by
    have hM := card_filter_mul_le_sum (univ : Finset Θ)
      (fun θ => 8 * d * E < ∑ i, logisticEnvelope (g (θ i)))
      (fun θ => ∑ i, logisticEnvelope (g (θ i))) (m := 8 * d * E)
      (fun θ _ => sum_nonneg fun i _ => hψ0 _) (fun θ _ h => h.le)
    have hsum : ∑ θ : Θ, ∑ i, logisticEnvelope (g (θ i)) = N * (d * E) := by
      rw [sum_comm]
      have (i : Fin d) : ∑ θ : Θ, logisticEnvelope (g (θ i)) = N * E := by
        have h := expect_comp_apply (G := Fin (d ^ 2)) (fun ℓ => logisticEnvelope (g ℓ)) i
        rw [hEq, Finset.expect_eq_sum_div_card, card_univ, div_eq_iff hN.ne'] at h
        rw [h]; ring
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum] at hM
    have hdE : 0 < (d : ℝ) * E := by positivity
    have hM' : (badψ.card : ℝ) * (8 * d * E) ≤ N * (d * E) := hM
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  -- Counting.
  classical
  let good : Finset Θ := {θ | ∃ v : Fin d → K, Function.Injective v ∧
    transportBudget (biasOf d θ) - B * biasRange d * log d ≤
      P.price (biasOf d θ) (Matrix.rectVandermonde v 1 (d / 2)).transpose}
  have hgood : (3 / 4 : ℝ) * N ≤ good.card := hbias
  have hU : ((univ.biUnion bad).card : ℝ) ≤ L * (X * N) := by
    calc ((univ.biUnion bad).card : ℝ) ≤ ∑ j : Fin L, ((bad j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j : Fin L, X * N := sum_le_sum fun j _ => hbad j
      _ = L * (X * N) := by simp
  have hlt : ((univ.biUnion bad ∪ badψ).card : ℝ) < good.card := by
    have h2 : ((univ.biUnion bad ∪ badψ).card : ℝ) ≤ (univ.biUnion bad).card + badψ.card := by
      exact_mod_cast card_union_le _ _
    have hXL : L * X ≤ 1 / 4 := hunion
    nlinarith
  obtain ⟨θ, hθg, hθb⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hlt)
  simp only [good, mem_filter, mem_univ, true_and] at hθg
  simp only [mem_union, mem_biUnion, mem_univ, true_and, bad, badψ, mem_filter, not_or,
    not_exists, not_lt] at hθb
  exact ⟨θ, fun j => hθb.1 j, hθb.2, hθg⟩

/-! ### Asymptotics -/

/-- Every power of `y = log (2 d) ^ (1/4)` is eventually at most every power of `x = √d`:
`A y^k ≤ x^j` for every large `d`. -/
private theorem eventually_mul_pow_le (A : ℝ) (k j : ℕ) (hj : 0 < j) :
    ∀ᶠ d : ℕ in atTop, A * (log (2 * d) ^ (1 / 4 : ℝ)) ^ k ≤ √(d : ℝ) ^ j := by
  have hε : (0 : ℝ) < j / 2 := by positivity
  have h1 : (fun x : ℝ => log (2 * x) ^ ((k : ℝ) / 4)) =o[atTop] fun x => (2 * x) ^ ((j : ℝ) / 2) :=
    (isLittleO_log_rpow_rpow_atTop ((k : ℝ) / 4) hε).comp_tendsto
      (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : (fun x : ℝ => (2 * x) ^ ((j : ℝ) / 2)) =O[atTop] fun x => x ^ ((j : ℝ) / 2) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ ((j : ℝ) / 2)) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_rpow (by norm_num) hx, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have h3 := ((h1.trans_isBigO h2).def (by positivity : (0 : ℝ) < 1 / (|A| + 1)))
  have h4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h3.and ((eventually_ge_atTop (1 : ℝ))))
  filter_upwards [h4] with d ⟨hd, hd1⟩
  have hlog : 0 ≤ log (2 * (d : ℝ)) := log_nonneg (by linarith)
  have hy : (log (2 * d) ^ (1 / 4 : ℝ)) ^ k = log (2 * (d : ℝ)) ^ ((k : ℝ) / 4) := by
    rw [← rpow_natCast, ← rpow_mul hlog]; ring_nf
  have hx : √(d : ℝ) ^ j = (d : ℝ) ^ ((j : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg d)]; ring_nf
  rw [hy, hx]
  rw [Real.norm_of_nonneg (rpow_nonneg hlog _), Real.norm_of_nonneg (by positivity)] at hd
  have hA : A ≤ |A| + 1 := by linarith [le_abs_self A]
  have hpos : 0 < |A| + 1 := by positivity
  calc A * log (2 * (d : ℝ)) ^ ((k : ℝ) / 4) ≤ (|A| + 1) * log (2 * (d : ℝ)) ^ ((k : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hA (rpow_nonneg hlog _)
    _ ≤ (|A| + 1) * (1 / (|A| + 1) * (d : ℝ) ^ ((j : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hd hpos.le
    _ = (d : ℝ) ^ ((j : ℝ) / 2) := by field_simp

/-! ### The cut bound -/

/-- **The cut bound from the sources.** This is not
[Anonymous, Proposition 13][Anonymous2026MonotoneCNF], which works from the results of
[OpenAI2026HamiltonianPermanent] themselves: the sources of `Cslib.Circuits.NoPortsSources`,
adapted from those results, give `η √d ≤ log (2 d) ^ (5/4) log (2 L)` for every list of `L` balanced
cuts writing every Vandermonde minor table as a sum of products, for every large even `d`. The
proof uses Bernstein's inequality and a union bound over the cuts where the manuscript uses
exponential moments. -/
theorem noPortsCutBound_of_noPortsSources {K : Type*} [Field K] (S : NoPortsSources K) :
    NoPortsCutBound K := by
  obtain ⟨hK, c, hc, Cr, hCr, Cs, hCs, B, hB, hcert⟩ := S
  refine ⟨hK, ?_⟩
  set K0 : ℝ := 96 * 1600 ^ 2 * Cr / c ^ 2 with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  set A0 : ℝ := 320000 * B + 3840000 * Cr with hA0
  have hA00 : 0 ≤ A0 := by positivity
  set η : ℝ := min (1 / 2) (min (c / (3200 * (1200 * Cr + Cs + 1))) (1 / (2 * (K0 + 1))))
    with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηc : η ≤ c / (3200 * (1200 * Cr + Cs + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hηK : η ≤ 1 / (2 * (K0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη0, ?_⟩
  filter_upwards [eventually_mul_pow_le (32 * Cr) 1 1 one_pos,
    eventually_mul_pow_le (32 * Cr) 10 2 two_pos,
    eventually_mul_pow_le (8 * K0) 7 1 one_pos,
    eventually_mul_pow_le (4 * K0) 12 2 two_pos,
    eventually_mul_pow_le (128 / 9 * 1600 ^ 2 * Cr / c ^ 2) 12 1 one_pos,
    eventually_mul_pow_le 1 4 1 one_pos,
    eventually_mul_pow_le ((A0 + 1) / c) 11 1 one_pos,
    eventually_mul_pow_le 400 4 4 four_pos,
    eventually_ge_atTop 4, hcert] with d F1 F2 F3 F4 F5 F6 F7 F9 hd4 hcert' heven L hrep
  by_contra hlt
  push Not at hlt
  obtain ⟨P, ⟨hρ2, hlamp, hprice⟩, hbias⟩ := hcert' L heven hrep
  have hd : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hdpos : (0 : ℝ) < d := by linarith only [hd]
  -- Opaque notation: `m = log (2 d) = y⁴`, `x = √d`, `q = log (2 L)`.
  obtain ⟨m, hm⟩ : ∃ m, log (2 * (d : ℝ)) = m := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, √(d : ℝ) = x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, log (2 * (L : ℝ)) = q := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, m ^ (1 / 4 : ℝ) = y := ⟨_, rfl⟩
  rw [hm, hy, hx] at F1 F2 F3 F4 F5 F6 F7 F9
  rw [hm, hq, hx] at hlt
  simp only [hm, hq] at hρ2 hlamp hprice
  have hbR : biasRange d = 100 * m := by rw [biasRange, hm]
  have hx2 : x ^ 2 = d := by rw [← hx]; exact Real.sq_sqrt hdpos.le
  have hx0 : 0 ≤ x := by rw [← hx]; exact Real.sqrt_nonneg _
  have hx1 : 2 ≤ x := by nlinarith only [hx2, hx0, hd]
  have hm1 : 1 ≤ m := by
    rw [← hm, Real.le_log_iff_exp_le (by positivity)]
    have := exp_one_lt_d9
    linarith only [this, hd]
  have hm0 : 0 ≤ m := by linarith only [hm1]
  have hy4 : y ^ 4 = m := by rw [← hy, ← rpow_natCast, ← rpow_mul hm0]; norm_num
  have hy1 : 1 ≤ y := by rw [← hy]; exact one_le_rpow hm1 (by norm_num)
  have hy0 : 0 < y := by linarith only [hy1]
  have hm54 : m ^ (5 / 4 : ℝ) = y ^ 5 := by rw [← hy, ← rpow_natCast, ← rpow_mul hm0]; norm_num
  have hsqm : √m = y ^ 2 := by
    rw [← hy, ← rpow_natCast, ← rpow_mul hm0, sqrt_eq_rpow]; norm_num
  have hlogd : log d ≤ m := by rw [← hm]; exact log_le_log hdpos (by linarith only [hd])
  -- At least one cut.
  obtain ⟨j0, -⟩ := hprice 0 (fun i => Infinite.natEmbedding K i)
    ((Infinite.natEmbedding K).injective.comp Fin.val_injective) 0 le_rfl fun _ _ => by simp
  have hL1 : (1 : ℝ) ≤ L := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact j0.elim0)
  have hq0 : 0 < q := by rw [← hq]; exact log_pos (by linarith only [hL1])
  have hexpq : exp q = 2 * L := by rw [← hq]; exact exp_log (by linarith only [hL1])
  rw [hm54] at hlt
  have hy5 : 1 ≤ y ^ 5 := one_le_pow₀ hy1
  have hqx : q ≤ x / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hy5 hq0.le
    have h2 := mul_le_mul_of_nonneg_right hη2 hx0
    linarith only [h1, h2, hlt]
  have hyq : y ^ 6 * q ≤ η * x * y := by
    have := mul_le_mul_of_nonneg_right hlt.le hy0.le
    calc y ^ 6 * q = y ^ 5 * q * y := by ring
      _ ≤ η * x * y := this
  -- The grid averages: `E ≤ 6 / m` and `μ ≥ 1 / (800 m)`.
  have hF9 : 400 * m ≤ x ^ 4 := by rw [← hy4]; exact F9
  obtain ⟨k, hk⟩ := heven
  have hk0 : 0 < k := by omega
  have hdp : d ^ 2 = 2 * (2 * k ^ 2) := by rw [hk]; ring
  have hp0 : 0 < 2 * k ^ 2 := by positivity
  have hpR : ((2 * k ^ 2 : ℕ) : ℝ) = x ^ 4 / 2 := by
    have h1 : (d : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    have h2 : x ^ 4 = (d : ℝ) ^ 2 := by rw [← hx2]; ring
    rw [h2, h1]; push_cast; ring
  obtain ⟨E, hEdef⟩ : ∃ E,
      𝔼 ℓ : Fin (d ^ 2), logisticEnvelope (midpointGrid (d ^ 2) (biasRange d) ℓ) = E :=
    ⟨_, rfl⟩
  have hEpos : 0 < E := by
    have : NeZero (d ^ 2) := ⟨by positivity⟩
    rw [← hEdef]
    exact expect_pos (fun ℓ _ => by unfold logisticEnvelope; positivity) univ_nonempty
  have hE6 : E ≤ 6 / m := by
    have key : ∀ n : ℕ, n = 2 * (2 * k ^ 2) →
        𝔼 ℓ : Fin n, logisticEnvelope (midpointGrid n (biasRange d) ℓ) ≤
          64 * (1 / ((2 * k ^ 2 : ℕ) : ℝ) + 4 / biasRange d) := by
      rintro n rfl
      exact expect_logisticEnvelope_le hp0 (by rw [hbR]; positivity)
    have h0 := key (d ^ 2) hdp
    rw [hEdef, hpR, hbR] at h0
    have hx4 : 0 < x ^ 4 := by positivity
    have h3 : 64 * (1 / (x ^ 4 / 2) + 4 / (100 * m)) = 128 / x ^ 4 + 64 * 4 / (100 * m) := by
      field_simp; ring
    have h1 : 128 / x ^ 4 ≤ 128 / (400 * m) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hF9
    have h2 : 128 / (400 * m) + 64 * 4 / (100 * m) ≤ 6 / m := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith only [hm1]
    linarith only [h0, h1, h2, h3]
  have hμ : 1 / (800 * m) ≤
      𝔼 ℓ : Fin (d ^ 2), softplusEntropy (midpointGrid (d ^ 2) (biasRange d) ℓ) := by
    have key : ∀ n : ℕ, n = 2 * (2 * k ^ 2) →
        1 / (8 * biasRange d) ≤ 𝔼 ℓ : Fin n, softplusEntropy (midpointGrid n (biasRange d) ℓ) := by
      rintro n rfl
      exact inv_eight_mul_le_expect_softplusEntropy (by linarith only [hbR, hm1])
        (by linarith only [hpR, hbR, hF9])
    have h0 := key (d ^ 2) hdp
    have h800 : 1 / (800 * m) = 1 / (8 * biasRange d) := by
      rw [hbR, ← mul_assoc]; norm_num
    rw [h800]
    exact h0
  -- The parameters.
  obtain ⟨R2, hR2⟩ : ∃ R2, Cr * (m + q) = R2 := ⟨_, rfl⟩
  have hR2pos : 0 < R2 := by rw [← hR2]; positivity
  obtain ⟨T, hT⟩ : ∃ T, c * x ^ 2 / (1600 * y ^ 6) = T := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [← hT]; positivity
  have hTy : T * (1600 * y ^ 6) = c * x ^ 2 := by rw [← hT]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ, y ^ 3 / x = τ := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [← hτ]; positivity
  have hτx : τ * x = y ^ 3 := by rw [← hτ]; field_simp
  -- The displacement is small: `τ √R2 ≤ 1/4`.
  have hτR : τ * √R2 ≤ 1 / 4 := by
    have hF1 : 32 * Cr * y ≤ x := by simpa only [pow_one] using F1
    have hsq : τ ^ 2 * R2 * x ^ 2 ≤ x ^ 2 / 16 := by
      have hτ2 : τ ^ 2 * x ^ 2 = y ^ 6 := by
        calc τ ^ 2 * x ^ 2 = (τ * x) ^ 2 := by ring
          _ = y ^ 6 := by rw [hτx]; ring
      have h1 : Cr * (y ^ 6 * q) ≤ Cr * (η * x * y) := mul_le_mul_of_nonneg_left hyq hCr.le
      have h3 : η * (Cr * y) ≤ 1 / 2 * (Cr * y) :=
        mul_le_mul_of_nonneg_right hη2 (by positivity)
      have h4 : x * (32 * Cr * y) ≤ x * x := mul_le_mul_of_nonneg_left hF1 hx0
      have h5 : τ ^ 2 * R2 * x ^ 2 = Cr * y ^ 10 + Cr * (y ^ 6 * q) := by
        rw [← hR2, ← hy4]; linear_combination (Cr * (y ^ 4 + q)) * hτ2
      rw [h5]
      nlinarith only [h1, h3, h4, F2, hx0]
    have hsq' : τ ^ 2 * R2 ≤ 1 / 16 := by
      have hx2pos : 0 < x ^ 2 := by positivity
      nlinarith only [hsq, hx2pos]
    calc τ * √R2 = √(τ ^ 2 * R2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ0]
      _ ≤ √(1 / 16) := Real.sqrt_le_sqrt hsq'
      _ = 1 / 4 := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hEy : E * y ^ 4 ≤ 6 := by
    rw [hy4]; have := mul_le_mul_of_nonneg_right hE6 hm0
    rwa [div_mul_cancel₀ _ (by linarith only [hm1])] at this
  -- The union bound over the cuts: `L e^{-T² / (2 (4 d R² E + R T / 3))} ≤ 1/4`.
  have hcore : K0 * ((q + 1) * (y ^ 4 + q) * y ^ 8) ≤ x ^ 2 := by
    have hη1 : η ≤ 1 := by linarith only [hη2]
    have hK0η : K0 * η ^ 2 ≤ 1 / 4 := by
      have h1 : η * (2 * (K0 + 1)) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity)]; simpa using hηK
      nlinarith only [h1, hK0, hη0]
    have hq2 : y ^ 8 * q ^ 2 ≤ η ^ 2 * x ^ 2 := by
      have h1 : (y ^ 5 * q) ^ 2 ≤ (η * x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlt.le 2
      have h2 : y ^ 8 ≤ y ^ 10 := pow_le_pow_right₀ hy1 (by norm_num)
      nlinarith only [h1, h2, sq_nonneg q]
    have hq12 : y ^ 12 * q ≤ η * x * y ^ 7 := by
      have := mul_le_mul_of_nonneg_right hlt.le (by positivity : (0 : ℝ) ≤ y ^ 7)
      linarith only [this, show y ^ 12 * q = y ^ 5 * q * y ^ 7 by ring]
    have hq8 : y ^ 8 * q ≤ η * x * y ^ 7 := by
      have h1 : y ^ 8 * q ≤ y ^ 12 * q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy1 (by norm_num)) hq0.le
      linarith only [h1, hq12]
    have hF3 : 8 * K0 * y ^ 7 ≤ x := by simpa only [pow_one] using F3
    have h7 : K0 * (η * x * y ^ 7) ≤ x ^ 2 / 16 := by
      have h1 : x * (8 * K0 * y ^ 7) ≤ x * x := mul_le_mul_of_nonneg_left hF3 hx0
      have h2 : η * (K0 * x * y ^ 7) ≤ 1 / 2 * (K0 * x * y ^ 7) :=
        mul_le_mul_of_nonneg_right hη2 (by positivity)
      nlinarith only [h1, h2]
    have h8 : K0 * (y ^ 8 * q ^ 2) ≤ x ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left hq2 hK0
      nlinarith only [this, hK0η, sq_nonneg x]
    have hexp : (q + 1) * (y ^ 4 + q) * y ^ 8 =
        y ^ 12 * q + y ^ 8 * q ^ 2 + y ^ 12 + y ^ 8 * q := by ring
    rw [hexp]
    nlinarith only [h7, h8, F4, mul_le_mul_of_nonneg_left hq12 hK0,
      mul_le_mul_of_nonneg_left hq8 hK0]
  set D := 2 * (d * (4 * R2 * E) + √R2 * T / 3) with hD
  have hDpos : 0 < D := by
    have : 0 < (d : ℝ) * (4 * R2 * E) := by positivity
    have : 0 ≤ √R2 * T / 3 := by positivity
    rw [hD]; linarith
  have hVT : 4 * (q + 1) * (d * (4 * R2 * E)) ≤ T ^ 2 := by
    -- Clear the denominators `y⁴` and `(1600 y⁶)²`.
    have hpos : 0 < y ^ 4 * (1600 * y ^ 6) ^ 2 := by positivity
    have hc2 : K0 * c ^ 2 = 96 * 1600 ^ 2 * Cr := by rw [hK0def]; field_simp
    have hL : 4 * (q + 1) * (d * (4 * R2 * E)) * (y ^ 4 * (1600 * y ^ 6) ^ 2) ≤
        96 * 1600 ^ 2 * Cr * ((q + 1) * (y ^ 4 + q) * y ^ 8) * x ^ 2 * y ^ 4 := by
      rw [← hx2, ← hR2, ← hy4]
      have hEy' : E * y ^ 4 ≤ 6 := hEy
      have hnn : 0 ≤ 16 * (q + 1) * x ^ 2 * (Cr * (y ^ 4 + q)) * (1600 * y ^ 6) ^ 2 := by
        positivity
      nlinarith only [mul_le_mul_of_nonneg_left hEy' hnn]
    have hR : T ^ 2 * (y ^ 4 * (1600 * y ^ 6) ^ 2) = c ^ 2 * x ^ 4 * y ^ 4 := by
      rw [show T ^ 2 * (y ^ 4 * (1600 * y ^ 6) ^ 2) = (T * (1600 * y ^ 6)) ^ 2 * y ^ 4 by ring,
        hTy]; ring
    have hmid : 96 * 1600 ^ 2 * Cr * ((q + 1) * (y ^ 4 + q) * y ^ 8) * x ^ 2 * y ^ 4 ≤
        c ^ 2 * x ^ 4 * y ^ 4 := by
      rw [← hc2]
      have := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℝ) ≤ c ^ 2 * x ^ 2 * y ^ 4)
      nlinarith only [this]
    exact le_of_mul_le_mul_right (by rw [hR]; exact hL.trans hmid) hpos
  have hRT : (q + 1) * √R2 ≤ 3 / 4 * T := by
    have hF5 : 128 / 9 * 1600 ^ 2 * Cr / c ^ 2 * y ^ 12 ≤ x := by simpa only [pow_one] using F5
    have hF6 : y ^ 4 ≤ x := by simpa only [one_mul, pow_one] using F6
    have hsq : (q + 1) ^ 2 * R2 ≤ (3 / 4 * T) ^ 2 := by
      have h1 : q + 1 ≤ x := by linarith only [hqx, hx1]
      have h2 : y ^ 4 + q ≤ 2 * x := by linarith only [hqx, hF6, hx0]
      have h3 : (q + 1) ^ 2 * R2 ≤ 8 * Cr * x ^ 3 := by
        rw [← hR2]
        have h4 : (q + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith only [hq0]) h1 2
        have h5 : m + q ≤ 2 * x := by rw [← hy4]; exact h2
        calc (q + 1) ^ 2 * (Cr * (m + q)) ≤ x ^ 2 * (Cr * (2 * x)) :=
              mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 hCr.le) (by positivity)
                (by positivity)
          _ = 8 * Cr * x ^ 3 / 4 := by ring
          _ ≤ 8 * Cr * x ^ 3 := by nlinarith only [hCr, hx0, pow_nonneg hx0 3]
      have h6 : 8 * Cr * x ^ 3 * (1600 * y ^ 6) ^ 2 ≤ (3 / 4) ^ 2 * (c ^ 2 * x ^ 4) := by
        have hc0 : c ^ 2 ≠ 0 := by positivity
        calc 8 * Cr * x ^ 3 * (1600 * y ^ 6) ^ 2 =
            128 / 9 * 1600 ^ 2 * Cr / c ^ 2 * y ^ 12 * (9 * c ^ 2 * x ^ 3 / 16) := by
              field_simp; ring
          _ ≤ x * (9 * c ^ 2 * x ^ 3 / 16) :=
              mul_le_mul_of_nonneg_right hF5 (by positivity)
          _ = (3 / 4) ^ 2 * (c ^ 2 * x ^ 4) := by ring
      have h7 : (3 / 4 * T) ^ 2 * (1600 * y ^ 6) ^ 2 = (3 / 4) ^ 2 * (c ^ 2 * x ^ 4) := by
        rw [show (3 / 4 * T) ^ 2 * (1600 * y ^ 6) ^ 2 = (3 / 4) ^ 2 * (T * (1600 * y ^ 6)) ^ 2
          by ring, hTy]; ring
      have hpos : 0 < (1600 * y ^ 6) ^ 2 := by positivity
      have : (q + 1) ^ 2 * R2 * (1600 * y ^ 6) ^ 2 ≤ (3 / 4 * T) ^ 2 * (1600 * y ^ 6) ^ 2 := by
        rw [h7]; nlinarith only [mul_le_mul_of_nonneg_right h3 hpos.le, h6]
      exact le_of_mul_le_mul_right this hpos
    calc (q + 1) * √R2 = √((q + 1) ^ 2 * R2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hq0])]
      _ ≤ √((3 / 4 * T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 / 4 * T := Real.sqrt_sq (by positivity)
  have hunion : (L : ℝ) * exp (-T ^ 2 / D) ≤ 1 / 4 := by
    have hqD : (q + 1) * D ≤ T ^ 2 := by
      rw [hD]
      have := mul_le_mul_of_nonneg_right hRT hT0
      nlinarith only [this, hVT]
    have h1 : -T ^ 2 / D ≤ -(q + 1) := by
      rw [div_le_iff₀ hDpos]; linarith only [hqD]
    have h2 : exp (-T ^ 2 / D) ≤ exp (-q) * exp (-1) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [h1])
    have h3 : (L : ℝ) * exp (-q) = 1 / 2 := by
      rw [exp_neg, hexpq]; field_simp
    have h4 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      have := add_one_le_exp (1 : ℝ); linarith only [this]
    calc (L : ℝ) * exp (-T ^ 2 / D) ≤ L * (exp (-q) * exp (-1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith only [hL1])
      _ = 1 / 2 * exp (-1) := by rw [← mul_assoc, h3]
      _ ≤ 1 / 4 := by linarith only [h4]
  -- Choose the biases.
  have hR2' : ∀ j i, P.supplierNorm j i ^ 2 ≤ R2 := fun j i => (hρ2 j i).trans_eq hR2
  have hmean : ∀ j, 2 * T ≤
      (𝔼 ℓ, softplusEntropy (midpointGrid (d ^ 2) (biasRange d) ℓ)) * ∑ i, P.pairing j i := by
    intro j
    have hl := hlamp j
    rw [hsqm] at hl
    have hμ0 : 0 ≤ 1 / (800 * m) := by positivity
    calc 2 * T = 1 / (800 * m) * (c * d / y ^ 2) := by
          rw [← hT, ← hy4, ← hx2]; field_simp; ring
      _ ≤ _ := mul_le_mul hμ hl (by positivity) (hμ0.trans hμ)
  obtain ⟨θ, hθ1, hθ2, v, hv, hC⟩ := exists_good_bias (by omega : 0 < d) P hR2' hT0 hmean
    (by rw [hEdef]; exact hunion) hbias
  rw [hEdef] at hθ2
  obtain ⟨j, hj⟩ := hprice (biasOf d θ) v hv τ hτ0 fun j i =>
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hR2' j i)) hτ0).trans hτR
  rw [hsqm] at hj
  -- The saving of cut `j`.
  have hsite (i : Fin d) : transportCost (supplyDistance τ (P.pairing j i) (P.supplierNorm j i))
      (biasOf d θ i) ≤ softplus (biasOf d θ i) -
        τ * (P.pairing j i * softplusEntropy (biasOf d θ i)) +
        25 * τ ^ 2 * R2 * logisticEnvelope (biasOf d θ i) := by
    have := transportCost_supplyDistance_le (biasOf d θ i) hτ0 (P.abs_pairing_le j i)
      (Real.le_sqrt_of_sq_le (hR2' j i)) hτR
    rw [Real.sq_sqrt hR2pos.le] at this
    linarith only [this]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hsite i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hS : transportBudget (biasOf d θ) = ∑ i, softplus (biasOf d θ i) := rfl
  have hsave := hθ1 j
  have hchain : τ * T ≤ B * (100 * m) * log d + 25 * τ ^ 2 * R2 * (8 * d * E) + Cs * y ^ 2 * q := by
    rw [hbR] at hC
    have h1 := mul_le_mul_of_nonneg_left hsave hτ0
    have h2 := mul_le_mul_of_nonneg_left hθ2 (by positivity : (0 : ℝ) ≤ 25 * τ ^ 2 * R2)
    linarith only [hC, hj, hsum, hS, h1, h2]
  -- The saving exceeds the costs.
  have hτT : τ * T * (1600 * y ^ 3) = c * x := by
    rw [← hτ, ← hT]; field_simp
  have hZ : 0 < 1600 * y ^ 3 := by positivity
  have hF7 : (A0 + 1) * y ^ 11 ≤ c * x := by
    have := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using F7 :
      (A0 + 1) / c * y ^ 11 ≤ x) hc.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
  have hy11 : 0 < y ^ 11 := by positivity
  have hcost1 : B * (100 * m) * log d * (1600 * y ^ 3) ≤ 160000 * B * y ^ 11 := by
    have h1 : m * log d ≤ m * m := mul_le_mul_of_nonneg_left hlogd hm0
    have h2 : B * (m * log d) * (1600 * y ^ 3) ≤ B * (m * m) * (1600 * y ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB) hZ.le
    have h3 : m * m = y ^ 8 := by rw [← hy4]; ring
    rw [h3] at h2
    nlinarith only [h2]
  have hcost2 : 25 * τ ^ 2 * R2 * (8 * d * E) * (1600 * y ^ 3) ≤
      1920000 * Cr * y ^ 9 + 1920000 * Cr * (y ^ 5 * q) := by
    have hτ2 : τ ^ 2 * d = y ^ 6 := by
      rw [← hx2]; calc τ ^ 2 * x ^ 2 = (τ * x) ^ 2 := by ring
        _ = y ^ 6 := by rw [hτx]; ring
    have hEq : 25 * τ ^ 2 * R2 * (8 * d * E) * (1600 * y ^ 3) =
        320000 * Cr * (y ^ 4 + q) * y ^ 5 * (E * y ^ 4) := by
      rw [← hR2, ← hy4]
      linear_combination (320000 * Cr * (y ^ 4 + q) * E * y ^ 3) * hτ2
    rw [hEq]
    have hnn : 0 ≤ 320000 * Cr * (y ^ 4 + q) * y ^ 5 := by positivity
    have := mul_le_mul_of_nonneg_left hEy hnn
    nlinarith only [this]
  have hcost3 : (1920000 * Cr + 1600 * Cs) * (y ^ 5 * q) ≤ c / 2 * x := by
    have h1 : (1200 * Cr + Cs) * η ≤ c / 3200 := by
      have h2 : η * (3200 * (1200 * Cr + Cs + 1)) ≤ c := by
        rw [← le_div_iff₀ (by positivity)]; exact hηc
      nlinarith only [h2, hη0]
    have h3 := mul_le_mul_of_nonneg_left hlt.le
      (by positivity : (0 : ℝ) ≤ 1920000 * Cr + 1600 * Cs)
    have h4 : (1920000 * Cr + 1600 * Cs) * (η * x) ≤ c / 2 * x := by
      have := mul_le_mul_of_nonneg_right h1 hx0
      nlinarith only [this]
    linarith only [h3, h4]
  have hcost4 : Cs * y ^ 2 * q * (1600 * y ^ 3) = 1600 * Cs * (y ^ 5 * q) := by ring
  have hy9 : y ^ 9 ≤ y ^ 11 := pow_le_pow_right₀ hy1 (by norm_num)
  have hfinal := mul_le_mul_of_nonneg_right hchain hZ.le
  rw [hτT, add_mul, add_mul, hcost4] at hfinal
  nlinarith only [hfinal, hcost1, hcost2, hcost3, hF7, hy11, hy9, hA0, hCr, hc, hx0,
    mul_le_mul_of_nonneg_left hy9 hCr.le]

end Cslib.Circuits
