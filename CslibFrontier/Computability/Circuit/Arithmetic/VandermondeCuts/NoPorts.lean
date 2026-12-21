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
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.BigOperators.Expect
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
open Cslib.ForMathlib.ProbabilityTheory (card_filter_sum_ge_le_bernstein)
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
  have hρ0 : 0 ≤ ρ := (abs_nonneg a).trans ha
  have hτR0 : 0 ≤ τ * R := mul_nonneg hτ (hρ0.trans hρ)
  have hτa : |τ * a| ≤ τ * R := by
    rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_mul_of_nonneg_left (ha.trans hρ) hτ
  have hτρ : τ ^ 2 * ρ ^ 2 ≤ (τ * R) ^ 2 := by rw [mul_pow]; gcongr
  -- The supply distance is `√(1 + x)` with `|x| ≤ 9/4 τ R ≤ 9/16`.
  set x := -2 * τ * a + τ ^ 2 * ρ ^ 2 with hx
  have hxabs : |x| ≤ 9 / 4 * (τ * R) := by
    rw [abs_le] at hτa ⊢; constructor <;> nlinarith [sq_nonneg (τ * ρ)]
  have hx1 : |x| ≤ 9 / 16 := by linarith
  have hx2 : x ^ 2 ≤ 9 / 16 * |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hr : supplyDistance τ a ρ = √(1 + x) := by rw [supplyDistance, hx]; ring_nf
  set r := supplyDistance τ a ρ
  have hrup : r ≤ 1 + x / 2 := by
    rw [hr, sqrt_le_left (by linarith [neg_abs_le x])]; linarith [sq_nonneg x]
  have hrlow : 1 + x / 2 - x ^ 2 / 2 ≤ r := by
    rw [hr]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg x, sq_abs x, abs_nonneg x])
  have hr1 : (r - 1) ^ 2 ≤ (9 / 4 * (τ * R)) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le x]) (by linarith [le_abs_self x, abs_nonneg x])
  -- The second-order expansion of the transport cost around `r = 1`.
  have hψ := (logisticEnvelope_pos t).le
  have hh0 := softplusEntropy_nonneg t
  linarith [transportCost_le t (r := r) (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]),
    mul_le_mul_of_nonneg_right (by linarith : r - 1 ≤ -(τ * a) + τ ^ 2 * ρ ^ 2 / 2) hh0,
    mul_le_mul hτρ (softplusEntropy_le_envelope t) hh0 (by positivity),
    mul_le_mul_of_nonneg_right hr1 hψ, mul_nonneg (sq_nonneg (τ * R)) hψ]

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
  have hh0 (t : ℝ) := softplusEntropy_nonneg t
  have hh1 (t : ℝ) := softplusEntropy_le_one t
  have hμ0 : 0 ≤ μ := hμ ▸ expect_nonneg fun ℓ _ => hh0 _
  have hμ1 : μ ≤ 1 := hμ ▸ expect_le univ_nonempty fun ℓ _ => hh1 _
  have hE : 0 < E := hEq ▸ expect_pos (fun ℓ _ => logisticEnvelope_pos _) univ_nonempty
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
    have hB := card_filter_sum_ge_le_bernstein (G := Fin (d ^ 2)) f
      (b := √R2) (ε := t₀) (s2 := fun _ => 4 * R2 * E) (Real.sqrt_nonneg _)
      (fun _ => by positivity) ht₀
      (fun i => by
        simp only [f, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hμ, sub_self,
          mul_zero, le_refl])
      (fun i ℓ => (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hh1 (g ℓ)], by linarith [hh0 (g ℓ)]⟩)).trans (hρ i))
      (fun i => by
        have ha2 : P.pairing j i ^ 2 ≤ R2 := (sq_le_sq.mpr ((P.abs_pairing_le j i).trans
          (le_abs_self _))).trans (hR2 j i)
        calc 𝔼 ℓ, f i ℓ ^ 2 ≤ 𝔼 ℓ, R2 * (μ + softplusEntropy (g ℓ)) :=
              expect_le_expect fun ℓ _ => by
                rw [mul_pow]; refine mul_le_mul ha2 ?_ (sq_nonneg _) hR20
                nlinarith [hh0 (g ℓ), hh1 (g ℓ)]
          _ = R2 * (2 * μ) := by
              rw [← mul_expect, expect_add_distrib, Fintype.expect_const, hμ]; ring
          _ ≤ 4 * R2 * E := by linarith [mul_le_mul_of_nonneg_left hμE hR20])
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
    refine le_trans (Nat.cast_le.mpr (card_le_card fun θ hθ => ?_)) hB
    simp only [bad, mem_filter, mem_univ, true_and] at hθ ⊢
    have hsum : ∑ i, f i (θ i) =
        μ * ∑ i, P.pairing j i - ∑ i, P.pairing j i * softplusEntropy (g (θ i)) := by
      simp only [f, mul_sub, sum_sub_distrib, mul_sum]
      congr 1; exact sum_congr rfl fun i _ => by ring
    linarith [hmean j]
  -- Markov for the envelope.
  let badψ : Finset Θ := {θ | 8 * d * E < ∑ i, logisticEnvelope (g (θ i))}
  have hbadψ : (badψ.card : ℝ) ≤ N / 8 := by
    have hM := card_filter_mul_le_sum (univ : Finset Θ)
      (fun θ => 8 * d * E < ∑ i, logisticEnvelope (g (θ i)))
      (fun θ => ∑ i, logisticEnvelope (g (θ i))) (m := 8 * d * E)
      (fun θ _ => sum_nonneg fun i _ => (logisticEnvelope_pos _).le) (fun θ _ h => h.le)
    rw [← Fintype.card_mul_expect (fun θ : Θ => ∑ i, logisticEnvelope (g (θ i))),
      expect_sum_comm] at hM
    have hψ (i : Fin d) : 𝔼 θ : Θ, logisticEnvelope (g (θ i)) = E :=
      (expect_comp_apply (fun ℓ => logisticEnvelope (g ℓ)) i).trans hEq
    simp only [hψ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hM
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < d * E)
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
    cast_linarith [card_union_le (univ.biUnion bad) badψ,
      mul_le_mul_of_nonneg_right (hunion : L * X ≤ 1 / 4) hN.le]
  obtain ⟨θ, hθg, hθb⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hlt)
  simp only [good, mem_filter, mem_univ, true_and] at hθg
  simp only [mem_union, mem_biUnion, mem_univ, true_and, bad, badψ, mem_filter, not_or,
    not_exists, not_lt] at hθb
  exact ⟨θ, fun j => hθb.1 j, hθb.2, hθg⟩

/-! ### Asymptotics -/

/-- Every power of `y = log (2 d) ^ (1/4)` is eventually small next to `x = √d`: `A y^k ≤ ε x` for
every large `d`. -/
private theorem eventually_mul_pow_le (A : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, A * (log (2 * d) ^ (1 / 4 : ℝ)) ^ k ≤ ε * √(d : ℝ) := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos).eventually
      (Real.eventually_mul_log_rpow_le_rpow (2 * A / ε) (1 / 4 * k) one_half_pos),
    eventually_ge_atTop 1] with d hd hd1
  rw [← sqrt_eq_rpow, sqrt_mul zero_le_two, div_mul_eq_mul_div, div_le_iff₀ hε] at hd
  rw [← rpow_natCast, ← rpow_mul (log_nonneg (by cast_linarith [hd1]))]
  nlinarith [sqrt_two_lt_three_halves, mul_nonneg hε.le (sqrt_nonneg (d : ℝ))]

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
  -- `96 · 1600² Cr` is the constant of the union bound.
  obtain ⟨η, hη0, hη2, hηc, hηK⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      η * (3200 * (1200 * Cr + Cs + 1)) ≤ c ∧ η * (2 * (96 * 1600 ^ 2 * Cr + 1)) ≤ c := by
    refine ⟨min (1 / 2) (min (c / (3200 * (1200 * Cr + Cs + 1)))
      (c / (2 * (96 * 1600 ^ 2 * Cr + 1)))), by positivity, min_le_left _ _, ?_, ?_⟩ <;>
    rw [← le_div_iff₀ (by positivity)]
    exacts [(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨η, hη0, ?_⟩
  filter_upwards [eventually_mul_pow_le (32 * Cr) 10 one_pos,
    eventually_mul_pow_le (8 * (96 * 1600 ^ 2 * Cr)) 12 (pow_pos hc 2),
    eventually_mul_pow_le (320000 * B + 3840000 * Cr + 1) 11 hc,
    eventually_mul_pow_le 400 4 one_pos, eventually_ge_atTop 4, hcert]
    with d F1 F2 F3 F4 hd4 hcert' heven L hrep
  by_contra! hlt
  obtain ⟨P, ⟨hρ2, hlamp, hprice⟩, hbias⟩ := hcert' L heven hrep
  -- Opaque notation: `log (2 d) = y⁴`, `x = √d`, `q = log (2 L)`.
  generalize hm : log (2 * (d : ℝ)) = m at F1 F2 F3 F4 hlt hρ2 hlamp hprice
  generalize hy : m ^ (1 / 4 : ℝ) = y at F1 F2 F3 F4
  generalize hx : √(d : ℝ) = x at F1 F2 F3 F4 hlt
  generalize hq : log (2 * (L : ℝ)) = q at hlt hρ2 hprice
  have hx2 : x ^ 2 = d := hx ▸ sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := hx ▸ sqrt_nonneg _
  have hx1 : 2 ≤ x := hx ▸ le_sqrt_of_sq_le (by cast_linarith)
  have hm0 : 0 ≤ m := by rw [← hm]; exact log_nonneg (by cast_linarith)
  have hy4 : y ^ 4 = m := by rw [← hy, ← rpow_natCast, ← rpow_mul hm0]; norm_num
  have hm1 : 1 ≤ m := by
    rw [← hm, le_log_iff_exp_le (by cast_linarith)]; cast_linarith [exp_one_lt_d9]
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow hm1 (by norm_num)
  subst hy4
  have hy0 : 0 ≤ y := by linarith
  have hm54 : (y ^ 4) ^ (5 / 4 : ℝ) = y ^ 5 := by real_log
  have hsqm : √(y ^ 4) = y ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [hm54] at hlt
  simp only [hsqm] at hlamp hprice
  have hlogd : log d ≤ y ^ 4 := hm ▸ log_le_log (by positivity) (by linarith)
  have hbR : biasRange d = 100 * y ^ 4 := by rw [biasRange, hm]
  -- At least one cut.
  obtain ⟨j0, -⟩ := hprice 0 (fun i => Infinite.natEmbedding K i)
    ((Infinite.natEmbedding K).injective.comp Fin.val_injective) 0 le_rfl fun _ _ => by simp
  have hq0 : 0 ≤ q := hq ▸ log_nonneg (by cast_linarith [j0.pos])
  have hqx : q ≤ x / 2 := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hy1 : 1 ≤ y ^ 5) hq0,
      mul_le_mul_of_nonneg_right hη2 hx0]
  -- The grid averages: `E ≤ 6 / y⁴` and `μ ≥ 1 / (800 y⁴)`.
  have hx4 : 400 * y ^ 4 ≤ x ^ 4 := by linarith [le_self_pow₀ (by linarith : 1 ≤ x) four_ne_zero]
  obtain ⟨p, hp⟩ := (heven.pow_of_ne_zero two_ne_zero).two_dvd
  have hpR : (p : ℝ) = x ^ 4 / 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; cast_linarith
  have hp0 : 0 < p := by exact_mod_cast (by rw [hpR]; positivity : (0 : ℝ) < p)
  obtain ⟨E, hEdef⟩ :
      ∃ E, 𝔼 ℓ : Fin (d ^ 2), logisticEnvelope (midpointGrid (d ^ 2) (biasRange d) ℓ) = E :=
    ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hEdef ▸ expect_nonneg fun ℓ _ => (logisticEnvelope_pos _).le
  have hEy : E * y ^ 4 ≤ 6 := by
    have h := expect_logisticEnvelope_le hp0 (M := biasRange d) (by rw [hbR]; positivity)
    rw [← hp, hEdef, hbR] at h
    calc E * y ^ 4 ≤ 64 * (1 / (200 * y ^ 4) + 4 / (100 * y ^ 4)) * y ^ 4 := by
          gcongr; exact h.trans (by gcongr; linarith)
      _ ≤ 6 := by field_simp; norm_num
  have hμ : 1 / (800 * y ^ 4) ≤
      𝔼 ℓ : Fin (d ^ 2), softplusEntropy (midpointGrid (d ^ 2) (biasRange d) ℓ) := by
    rw [hp, show 800 * y ^ 4 = 8 * biasRange d by rw [hbR]; ring]
    exact inv_eight_mul_le_expect_softplusEntropy (by rw [hbR]; linarith)
      (by rw [hpR, hbR]; linarith)
  -- The parameters: the squared radius `R2`, the saving `T` and the displacement `τ`.
  obtain ⟨R2, hR2⟩ : ∃ R2, Cr * (y ^ 4 + q) = R2 := ⟨_, rfl⟩
  have hR2pos : 0 < R2 := by rw [← hR2]; positivity
  obtain ⟨T, hT⟩ : ∃ T, c * x ^ 2 / (1600 * y ^ 6) = T := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [← hT]; positivity
  have hTy : T * (1600 * y ^ 6) = c * x ^ 2 := by rw [← hT]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ, y ^ 3 / x = τ := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [← hτ]; positivity
  have hτx : τ * x = y ^ 3 := by rw [← hτ]; field_simp
  -- The displacement is small: `τ √R2 ≤ 1/4`.
  have hτR : τ * √R2 ≤ 1 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, sq_sqrt hR2pos.le]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < x ^ 2)
    rw [show τ ^ 2 * R2 * x ^ 2 = (τ * x) ^ 2 * R2 by ring, hτx, ← hR2]
    have := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ Cr * y)
    have := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ Cr * y * x)
    have := mul_le_mul_of_nonneg_left (le_self_pow₀ hy1 (by norm_num : 10 ≠ 0))
      (by positivity : 0 ≤ Cr * x)
    linarith [mul_le_mul_of_nonneg_right F1 hx0, mul_le_mul_of_nonneg_left hx1 hx0]
  -- The union bound over the cuts: `L e^{-T² / (2 (4 d R2 E + √R2 T / 3))} ≤ 1/4`.
  have hcore : 96 * 1600 ^ 2 * Cr * ((q + 1) * (y ^ 4 + q) * y ^ 8) ≤ c ^ 2 * x ^ 2 := by
    have hη : 2 * (96 * 1600 ^ 2 * Cr) * η * (2 * η) ≤ c * c :=
      mul_le_mul (by linarith) (by linarith [mul_nonneg hCr.le hη0.le]) (by positivity) hc.le
    have := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ Cr * y ^ 7)
    have := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ Cr * y ^ 7 * x)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num : 7 ≤ 12))
      (by positivity : 0 ≤ Cr * x)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num : 8 ≤ 12))
      (by positivity : 0 ≤ Cr * q)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num : 8 ≤ 10))
      (by positivity : 0 ≤ Cr * q ^ 2)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlt.le 2) hCr.le
    linarith [mul_le_mul_of_nonneg_right F2 hx0, mul_le_mul_of_nonneg_left hx1
      (by positivity : 0 ≤ c ^ 2 * x), mul_le_mul_of_nonneg_right hη (sq_nonneg x),
      sq_nonneg (c * x)]
  have hVT : 4 * (q + 1) * (d * (4 * R2 * E)) ≤ T ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (1600 * y ^ 6) ^ 2)
    rw [show T ^ 2 * (1600 * y ^ 6) ^ 2 = (T * (1600 * y ^ 6)) ^ 2 by ring, hTy, ← hx2, ← hR2]
    linarith [mul_le_mul_of_nonneg_left hEy
      (by positivity : 0 ≤ 16 * (q + 1) * x ^ 2 * Cr * (y ^ 4 + q) * 1600 ^ 2 * y ^ 8),
      mul_le_mul_of_nonneg_right hcore (sq_nonneg x)]
  have hRT : (q + 1) * √R2 ≤ 3 / 4 * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt hR2pos.le]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (1600 * y ^ 6) ^ 2)
    rw [show (3 / 4 * T) ^ 2 * (1600 * y ^ 6) ^ 2 = 9 / 16 * (T * (1600 * y ^ 6)) ^ 2 by ring,
      hTy, ← hR2]
    have := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : q + 1 ≤ x) 2)
      (mul_le_mul_of_nonneg_left (by linarith : y ^ 4 + q ≤ 2 * x) hCr.le) (by positivity)
      (by positivity)
    linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (1600 * y ^ 6) ^ 2),
      mul_le_mul_of_nonneg_right F2 (by positivity : 0 ≤ x ^ 3), sq_nonneg (c * x ^ 2)]
  have hunion : (L : ℝ) * exp (-T ^ 2 / (2 * (d * (4 * R2 * E) + √R2 * T / 3))) ≤ 1 / 4 := by
    have harg : -T ^ 2 / (2 * (d * (4 * R2 * E) + √R2 * T / 3)) ≤ -(q + 1) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hRT hT0.le]
    have hL0 : (0 : ℝ) < L := by cast_linarith [j0.pos]
    have he1 := exp_neg_one_lt_half
    real_log [harg, hq, he1]
  -- Choose the biases.
  have hρR (j i) : P.supplierNorm j i ^ 2 ≤ R2 := (hρ2 j i).trans_eq hR2
  have hmean (j : Fin L) : 2 * T ≤
      (𝔼 ℓ, softplusEntropy (midpointGrid (d ^ 2) (biasRange d) ℓ)) * ∑ i, P.pairing j i := by
    have hμ0 : 0 ≤ 1 / (800 * y ^ 4) := by positivity
    have hcd : 0 ≤ c * d / y ^ 2 := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul hμ (hlamp j) hcd (hμ0.trans hμ))
    rw [← hT, ← hx2]; field_simp; ring
  obtain ⟨θ, hθ1, hθ2, v, hv, hC⟩ := exists_good_bias (by omega) P hρR hT0.le hmean
    (by rw [hEdef]; exact hunion) hbias
  obtain ⟨j, hj⟩ := hprice (biasOf d θ) v hv τ hτ0 fun j i =>
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (hρR j i)) hτ0).trans hτR
  -- The saving of cut `j`: `τ T ≤ B M log d + 25 τ² R2 (8 d E) + Cs y² q`.
  have hsum : ∑ i, transportCost (supplyDistance τ (P.pairing j i) (P.supplierNorm j i))
      (biasOf d θ i) ≤ transportBudget (biasOf d θ) -
        τ * ∑ i, P.pairing j i * softplusEntropy (biasOf d θ i) +
        25 * τ ^ 2 * R2 * ∑ i, logisticEnvelope (biasOf d θ i) := by
    simp only [transportBudget, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    gcongr with i
    convert transportCost_supplyDistance_le (biasOf d θ i) hτ0 (P.abs_pairing_le j i)
      (le_sqrt_of_sq_le (hρR j i)) hτR using 1
    rw [sq_sqrt hR2pos.le]; ring
  have hchain : τ * T ≤ B * (100 * y ^ 4) * log d + 25 * τ ^ 2 * R2 * (8 * d * E) +
      Cs * y ^ 2 * q := by
    rw [hbR] at hC
    linarith [mul_le_mul_of_nonneg_left (hθ1 j) hτ0, mul_le_mul_of_nonneg_left
      (hθ2.trans_eq (by rw [hEdef])) (by positivity : (0 : ℝ) ≤ 25 * τ ^ 2 * R2)]
  -- The saving exceeds the costs.
  have hτT : τ * T * (1600 * y ^ 3) = c * x := by rw [← hτ, ← hT]; field_simp
  have hcost : 25 * τ ^ 2 * R2 * (8 * d * E) * (1600 * y ^ 3) =
      320000 * Cr * (y ^ 4 + q) * y ^ 5 * (E * y ^ 4) := by
    rw [← hR2, ← hx2]
    linear_combination (320000 * Cr * (y ^ 4 + q) * E * y ^ 3 * (τ * x + y ^ 3)) * hτx
  have := mul_le_mul_of_nonneg_right hchain (by positivity : (0 : ℝ) ≤ 1600 * y ^ 3)
  rw [add_mul, add_mul, hτT, hcost] at this
  linarith [mul_le_mul_of_nonneg_left hEy
      (by positivity : 0 ≤ 320000 * Cr * (y ^ 4 + q) * y ^ 5),
    mul_le_mul_of_nonneg_left hlogd (by positivity : 0 ≤ B * y ^ 7),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num : 9 ≤ 11)) hCr.le,
    mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ 1920000 * Cr + 1600 * Cs),
    mul_le_mul_of_nonneg_right hηc hx0, pow_pos (by linarith : 0 < y) 11, mul_nonneg hη0.le hx0]

end Cslib.Circuits
