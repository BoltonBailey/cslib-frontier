/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts.NoPorts
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Pricing a dictionary in the absence of ports

In every characteristic without ports, the manuscript of #8623 compares two bounds on the weighted
price of a Vandermonde minor table on `n₀ = d a` columns, grouped `a` to each of `d` sites
[Anonymous, Section 9][Anonymous2026MonotoneCNF]: a lower bound near the *star budget*
`S = ∑ A(1, θ)` (`Cslib.Circuits.transportBudget` of the slot biases), and an upper bound for every
table written by one dictionary of small factors (`Cslib.Circuits.IsVandermondeDictionary`). The
comparison bounds the size of every such dictionary:
`c d a ≤ Q (d + (1 + d / a) log² n₀ + √m log (2 L))`, where `m = log (2 d)` and `Q = log (2 d D)`
for `D` labels and `L` products (`Cslib.Circuits.NoPortsDictionaryBound`).

This file proves that bound (`Cslib.Circuits.noPortsDictionaryBound_of_dictionarySources`) from the
statements it uses, collected in `Cslib.Circuits.DictionarySources`. For each dictionary they
supply a `Cslib.Circuits.DictionaryPricing`: the weighted price of each table with the slot
biases `θ_j`, the midpoints of `a` equal subintervals of `[-M, M]` with `M = 100 log n₀`, and for
each label `f` and site `i` the pairing `⟨u_i, Z_f⟩` of the site with the supplier of the label and
the norm `‖Z_f‖`, with the following bounds (`Cslib.Circuits.DictionaryPricing.Certifies`):

* **the pointwise certificate** [Anonymous, Theorem 17][Anonymous2026MonotoneCNF]: every site
  covered by a label pairs with its supplier at least `c √m`, and `‖Z_f‖² ≤ C Q`. Its proof rests
  on [OpenAI2026HamiltonianPermanent, Lemma 7.3, Equation (7.1) and Section 7.4];
* **the lower price**: some Vandermonde minor table has weighted price at least
  `S - C₀ (d + (1 + d / a) log² n₀)`, from the exterior near-star estimate
  [Anonymous, Theorem 14][Anonymous2026MonotoneCNF] ([OpenAI2026HamiltonianPermanent,
  Theorem 8.1]) and the parity correction [Anonymous, Lemma 15][Anonymous2026MonotoneCNF];
* **the upper price**: supplying each factor of a product from its displaced supplier `τ Z_f`, the
  weighted price of every table is at most the largest transport cost of a product plus
  `O(√m log (2 L))`, by the weighted price rules (W2) and (W3) and the diagonal rate bound
  [OpenAI2026HamiltonianPermanent, Lemmas 2.2 and 11.1].

Here the sources enter as a hypothesis, so this file proves a conditional step of Section 9, not
its conclusion. For an infinite field without library field ports, the sources are supplied and
the bound is proved in `CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the
ports case of Theorem 1 remains open under #8623.

The saving of a product is computed as in `Cslib.Circuits.noPortsCutBound_of_noPortsSources`, by the
second-order expansion of the transport cost (`Cslib.Circuits.transportCost_supplyDistance_le`)
instead of the manuscript's shorter-transport corollary [Anonymous, Corollary 18]: every slot saves
`τ ⟨u_i, Z_f⟩ h(θ_j)` up to `O(τ² Q ψ(θ_j))`, and the averages of the entropy `h` and the envelope
`ψ` over the grid (`Cslib.inv_eight_mul_le_expect_softplusEntropy`,
`Cslib.expect_logisticEnvelope_le`) make the saving `Ω(d a / Q)` at `τ ∝ √m / Q`.

## Main definitions

* `Cslib.Circuits.siteOf`, `Cslib.Circuits.slotBias`.
* `Cslib.Circuits.DictionaryPricing`, `Cslib.Circuits.DictionarySources`.
* `Cslib.Circuits.NoPortsDictionaryBound`: the bound, as a proposition about a field.

## Main results

* `Cslib.Circuits.noPortsDictionaryBound_of_dictionarySources`: the bound from the sources.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 14, Lemma 15, Theorem 17 and Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemmas 2.2, 7.3 and
  11.1, Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Real Filter
open scoped BigOperators

/-! ### Sites, slots and biases -/

/-- The site of a column: the `d a` columns are the slots `(i, j)`, `a` at each of `d` sites, in
lexicographic order. -/
@[expose] def siteOf {d a : ℕ} (k : Fin (d * a)) : Fin d :=
  (finProdFinEquiv.symm k).1

/-- The bias of a column: the midpoint of the `j`-th of `a` equal subintervals of `[-M, M]` for its
slot `j`, with `M = 100 log (d a)`. -/
@[expose] noncomputable def slotBias (d a : ℕ) (k : Fin (d * a)) : ℝ :=
  midpointGrid a (100 * log (d * a)) (finProdFinEquiv.symm k).2

/-! ### The interface -/

/-- What the pointwise certificate and the weighted spectral prices supply for one dictionary with
`D` labels on `d a` columns: the weighted price of each minor table with the slot biases, and for
each label `f` and site `i` the pairing `⟨u_i, Z_f⟩` of the unit site with the supplier of the
label, and the norm of the supplier. -/
structure DictionaryPricing (K : Type*) [Field K] (d a D : ℕ) where
  /-- The weighted price of the minor table of a matrix, with the slot biases. -/
  price : Matrix (Fin (d * a / 2)) (Fin (d * a)) K → ℝ
  /-- The pairing of site `i` with the supplier of label `f`. -/
  pairing : Fin D → Fin d → ℝ
  /-- The norm of the supplier of label `f`. -/
  supplierNorm : Fin D → ℝ
  /-- Cauchy–Schwarz for a unit site. -/
  abs_pairing_le : ∀ f i, |pairing f i| ≤ supplierNorm f

/-- The bounds that the sources supply for a dictionary `A`, `term`, with constants `lamp`,
`radius`, `star` and `sharing`, where `m = log (2 d)` and `Q = log (2 d D)`:

* every site covered by a label pairs with its supplier at least `lamp √m`, and the suppliers have
  squared norms at most `radius Q` (the pointwise certificate);
* some Vandermonde minor table has weighted price at least `S - star (d + (1 + d / a) log² (d a))`
  (the exterior near-star estimate and the parity correction);
* for every displacement `τ ≥ 0` with `τ ‖Z_f‖ ≤ 1/4` and every Vandermonde minor table, if the
  transport cost of supplying each column of each product from the displaced supplier of its label
  is at most `B`, then the weighted price is at most `B + sharing √m log (2 L)` (the weighted price
  rules (W2) and (W3) with the diagonal rate bound). The label of a column in a product is any `g`
  with `g ℓ k ∈ term ℓ` and `k ∈ A (g ℓ k)`, unique since the sets of the labels of a product
  partition the columns. -/
@[expose] def DictionaryPricing.Certifies {K : Type*} [Field K] {d a D L : ℕ}
    (P : DictionaryPricing K d a D) (A : Fin D → Finset (Fin (d * a)))
    (term : Fin L → Finset (Fin D)) (lamp radius star sharing : ℝ) : Prop :=
  (∀ f, ∀ k ∈ A f, lamp * √(log (2 * d)) ≤ P.pairing f (siteOf k)) ∧
    (∀ f, P.supplierNorm f ^ 2 ≤ radius * log (2 * d * D)) ∧
    (∃ v : Fin (d * a) → K, Function.Injective v ∧
      transportBudget (slotBias d a) - star * (d + (1 + d / a) * log (d * a) ^ 2) ≤
        P.price (Matrix.rectVandermonde v 1 (d * a / 2)).transpose) ∧
    ∀ v : Fin (d * a) → K, Function.Injective v → ∀ τ : ℝ, 0 ≤ τ →
      (∀ f, τ * P.supplierNorm f ≤ 1 / 4) → ∀ g : Fin L → Fin (d * a) → Fin D,
        (∀ ℓ k, g ℓ k ∈ term ℓ ∧ k ∈ A (g ℓ k)) → ∀ B : ℝ,
          (∀ ℓ, ∑ k, transportCost (supplyDistance τ (P.pairing (g ℓ k) (siteOf k))
            (P.supplierNorm (g ℓ k))) (slotBias d a k) ≤ B) →
          P.price (Matrix.rectVandermonde v 1 (d * a / 2)).transpose ≤
            B + sharing * √(log (2 * d)) * log (2 * L)

/-- **The dictionary sources**, over an infinite field. There is an exponent `κ > 0` such that for
all `α, η > 0` with `α + η < κ` and every `C_η`, every dictionary for the Vandermonde tables on
`d a` columns with factors of at most `d ^ α` columns and `log₂ D ≤ C_η d ^ η` labels gets a
`Cslib.Circuits.DictionaryPricing` with the bounds of the manuscript, with absolute constants, for
every large even `d`. The exponent `κ` is the constant `c_*` of the pointwise certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF]. These are steps of the manuscript's proof
(Theorem 17, Theorem 14 with Lemma 15, and the weighted price rules), taken here as a hypothesis.
For an infinite field without library field ports they are supplied in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`. -/
structure DictionarySources (K : Type*) [Field K] where
  /-- The field is infinite. -/
  infinite : Infinite K
  /-- The exponent `c_*` of the pointwise certificate. -/
  certExponent : ℝ
  certExponent_pos : 0 < certExponent
  /-- The constant `c` in `⟨u_i, Z_f⟩ ≥ c √m`. -/
  lamp : ℝ
  lamp_pos : 0 < lamp
  /-- The constant `C` in `‖Z_f‖² ≤ C Q`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant of the deficit of the lower price. -/
  star : ℝ
  star_nonneg : 0 ≤ star
  /-- The constant of the cost `O(√m log (2 L))` of the sum over the products. -/
  sharing : ℝ
  sharing_nonneg : 0 ≤ sharing
  /-- The pricing of every dictionary, for every large even `d`. -/
  exists_pricing : ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < certExponent →
    ∀ᶠ d : ℕ in atTop, ∀ a t D L : ℕ, Even d → 1 ≤ a → (t : ℝ) ≤ (d : ℝ) ^ α →
      logb 2 D ≤ Cη * (d : ℝ) ^ η → ∀ (A : Fin D → Finset (Fin (d * a)))
        (term : Fin L → Finset (Fin D)), IsVandermondeDictionary K t A term →
        ∃ P : DictionaryPricing K d a D, P.Certifies A term lamp radius star sharing

/-- **The no-ports dictionary bound**, as a proposition about a field: the field is infinite, and
there are constants `κ, c > 0` such that for all `α, η > 0` with `α + η < κ` and every `C_η`, for
every large even `d`, every even `a` with `0 < a ≤ d` and `400 log (d a) ≤ a`, every dictionary
for the Vandermonde tables on `d a` columns with factors of at most `d ^ α` columns, `L` products
and `log₂ D ≤ C_η d ^ η` labels has `c d a ≤ Q (d + (1 + d / a) log² (d a) + √m log (2 L))`,
where `m = log (2 d)` and `Q = log (2 d D)`. This is the comparison of
[Anonymous, Section 9][Anonymous2026MonotoneCNF] before the choice of parameters. -/
@[expose] def NoPortsDictionaryBound (K : Type*) [Field K] : Prop :=
  Infinite K ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < κ →
    ∀ᶠ d : ℕ in atTop, ∀ a t D L : ℕ, Even d → Even a → 0 < a → a ≤ d → 400 * log (d * a) ≤ a →
      (t : ℝ) ≤ (d : ℝ) ^ α → logb 2 D ≤ Cη * (d : ℝ) ^ η →
      VandermondeDictionaryRepresentable K (d * a) t D L →
      c * d * a ≤ log (2 * d * D) *
        (d + (1 + d / a) * log (d * a) ^ 2 + √(log (2 * d)) * log (2 * L))

/-! ### Sums over the columns -/

/-- A sum over the columns is a sum over the sites and the slots. -/
private theorem sum_columns {d a : ℕ} (F : Fin d → Fin a → ℝ) :
    ∑ k : Fin (d * a), F (siteOf k) (finProdFinEquiv.symm k).2 = ∑ i, ∑ j, F i j := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  rfl

/-- A function of the slot bias summed over the columns is `d` times its sum over the grid. -/
private theorem sum_slotBias {d a : ℕ} (F : ℝ → ℝ) :
    ∑ k : Fin (d * a), F (slotBias d a k) =
      d * ∑ j : Fin a, F (midpointGrid a (100 * log (d * a)) j) := by
  have := sum_columns (d := d) (a := a) fun _ j => F (midpointGrid a (100 * log (d * a)) j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- The displacement `τ = κ √m / Q` keeps a supplier of squared norm at most `radius Q` within
`1/4`, when `κ √radius ≤ 1/4` and `0 < m ≤ Q`. -/
private theorem mul_sqrt_le_quarter {m Q radius κ : ℝ} (hm : 0 < m) (hmQ : m ≤ Q)
    (hradius : 0 < radius) (hκ : 0 < κ) (hκr : κ * √radius ≤ 1 / 4) :
    κ * √m / Q * √(radius * Q) ≤ 1 / 4 := by
  have hQ : 0 < Q := hm.trans_le hmQ
  real_log [hmQ, hκr]

/-- **The saving of a product.** Let `a = 2 p` slots at each of `d` sites carry the grid biases on
`[-M, M]`, `M = 100 log (d a)`, with `1 ≤ M`, `4 M ≤ a` and `M ≤ 200 m`, `0 < m ≤ Q`. If every
column pairs with its supplier at least `lamp √m`, the suppliers have squared norms at most
`radius Q`, and `τ = κ √m / Q` with `κ √radius ≤ 1/4` and `115200 radius κ ≤ lamp`, then the
transport cost of supplying every column is at most `S - κ lamp d a / (3200 Q)`. -/
private theorem sum_transportCost_le {d p : ℕ} {m Q lamp radius κ : ℝ} (hm : 0 < m) (hmQ : m ≤ Q)
    (hM1 : 1 ≤ 100 * log (d * (2 * p : ℕ))) (hMa : 4 * (100 * log (d * (2 * p : ℕ))) ≤ (2 * p : ℕ))
    (hMm : 100 * log (d * (2 * p : ℕ)) ≤ 200 * m) (hlamp : 0 < lamp) (hradius : 0 < radius)
    (hκ : 0 < κ) (hκr : κ * √radius ≤ 1 / 4) (hκl : 115200 * radius * κ ≤ lamp)
    (pair rho : Fin (d * (2 * p)) → ℝ) (habs : ∀ k, |pair k| ≤ rho k)
    (hrho : ∀ k, rho k ^ 2 ≤ radius * Q) (hpair : ∀ k, lamp * √m ≤ pair k) :
    ∑ k, transportCost (supplyDistance (κ * √m / Q) (pair k) (rho k)) (slotBias d (2 * p) k) ≤
      transportBudget (slotBias d (2 * p)) - κ * lamp * d * (2 * p : ℕ) / (3200 * Q) := by
  set M := 100 * log (d * (2 * p : ℕ)) with hMdef
  have hQ : 0 < Q := hm.trans_le hmQ
  have hM0 : 0 < M := by linarith
  have h2p : ((2 * p : ℕ) : ℝ) = 2 * p := by push_cast; ring
  have hp2 : 2 * M ≤ p := by linarith
  have hp : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
  set τ := κ * √m / Q with hτdef
  have hτ : 0 ≤ τ := by positivity
  set R := √(radius * Q) with hRdef
  have hrhoR (k) : rho k ≤ R := by
    rw [hRdef]
    exact Real.le_sqrt_of_sq_le (hrho k)
  have hτR : τ * R ≤ 1 / 4 := mul_sqrt_le_quarter hm hmQ hradius hκ hκr
  -- Each column saves `τ lamp √m h(θ)` up to `25 τ² radius Q ψ(θ)`.
  have hterm (k) : transportCost (supplyDistance τ (pair k) (rho k)) (slotBias d (2 * p) k) ≤
      softplus (slotBias d (2 * p) k) - τ * (lamp * √m) * softplusEntropy (slotBias d (2 * p) k) +
        25 * τ ^ 2 * (radius * Q) * logisticEnvelope (slotBias d (2 * p) k) := by
    have h := transportCost_supplyDistance_le (slotBias d (2 * p) k) hτ (habs k) (hrhoR k) hτR
    have hR2 : R ^ 2 = radius * Q := Real.sq_sqrt (by positivity)
    have hh := softplusEntropy_nonneg (slotBias d (2 * p) k)
    have hpk : τ * (lamp * √m) * softplusEntropy (slotBias d (2 * p) k) ≤
        τ * pair k * softplusEntropy (slotBias d (2 * p) k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpair k) hτ) hh
    rw [hR2] at h
    linarith
  -- The grid sums of the entropy and the envelope.
  have hent : ∑ k : Fin (d * (2 * p)), softplusEntropy (slotBias d (2 * p) k) ≥
      d * ((2 * p : ℕ) / (8 * M)) := by
    rw [sum_slotBias]
    have h := inv_eight_mul_le_expect_softplusEntropy (p := p) (by linarith) hp2
    rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, le_div_iff₀ (by positivity)]
      at h
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : ((2 * p : ℕ) : ℝ) / (8 * M) ≤
        ∑ j : Fin (2 * p), softplusEntropy (midpointGrid (2 * p) M j) := by
      calc ((2 * p : ℕ) : ℝ) / (8 * M) = 1 / (8 * M) * ((2 * p : ℕ) : ℝ) := by ring
        _ ≤ _ := h
    exact mul_le_mul_of_nonneg_left this hd0
  have henv : ∑ k : Fin (d * (2 * p)), logisticEnvelope (slotBias d (2 * p) k) ≤
      d * (288 * (2 * p : ℕ) / M) := by
    rw [sum_slotBias]
    have h := expect_logisticEnvelope_le hp hM0
    rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
      at h
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hd0
    have hpM : (1 : ℝ) / p ≤ 1 / (2 * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have : 64 * (1 / (p : ℝ) + 4 / M) ≤ 288 / M := by
      have : 64 * (1 / (2 * M) + 4 / M) = 288 / M := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (add_le_add_right hpM (4 / M)) (by norm_num :
        (0 : ℝ) ≤ 64)]
    calc 64 * (1 / (p : ℝ) + 4 / M) * ((2 * p : ℕ) : ℝ) ≤ 288 / M * ((2 * p : ℕ) : ℝ) := by
          gcongr
      _ = 288 * (2 * p : ℕ) / M := by ring
  -- Combine, with `τ √m = κ m / Q` and `m / M ≥ 1 / 200`.
  set n : ℝ := ((2 * p : ℕ) : ℝ) with hn
  set X : ℝ := d * n with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : τ * (lamp * √m) * (d * (n / (8 * M))) = κ * lamp * m * X / (8 * M * Q) := by
    rw [hτdef, hX]; field_simp; rw [Real.sq_sqrt hm.le]; ring
  have e2 : 25 * τ ^ 2 * (radius * Q) * (d * (288 * n / M)) =
      7200 * κ ^ 2 * radius * m * X / (M * Q) := by
    rw [hτdef, hX]; field_simp; rw [Real.sq_sqrt hm.le]; ring
  have key : lamp * M / 3200 + 7200 * κ * radius * m ≤ lamp * m / 8 := by
    have h1 : lamp * M / 3200 ≤ lamp * m / 16 := by nlinarith
    have h2 : 7200 * κ * radius * m ≤ lamp * m / 16 := by nlinarith
    linarith
  have hfac : 0 ≤ κ * X / (M * Q) := by positivity
  have hcomb : κ * lamp * d * n / (3200 * Q) + 7200 * κ ^ 2 * radius * m * X / (M * Q) ≤
      κ * lamp * m * X / (8 * M * Q) := by
    have l1 : κ * lamp * d * n / (3200 * Q) + 7200 * κ ^ 2 * radius * m * X / (M * Q) =
        κ * X / (M * Q) * (lamp * M / 3200 + 7200 * κ * radius * m) := by
      rw [hX]; field_simp
    have l2 : κ * lamp * m * X / (8 * M * Q) = κ * X / (M * Q) * (lamp * m / 8) := by
      field_simp
    rw [l1, l2]
    exact mul_le_mul_of_nonneg_left key hfac
  have hτl : 0 ≤ τ * (lamp * √m) := by positivity
  have hτq : 0 ≤ 25 * τ ^ 2 * (radius * Q) := by positivity
  calc ∑ k, transportCost (supplyDistance τ (pair k) (rho k)) (slotBias d (2 * p) k)
      ≤ ∑ k : Fin (d * (2 * p)), (softplus (slotBias d (2 * p) k) -
          τ * (lamp * √m) * softplusEntropy (slotBias d (2 * p) k) +
          25 * τ ^ 2 * (radius * Q) * logisticEnvelope (slotBias d (2 * p) k)) :=
        sum_le_sum fun k _ => hterm k
    _ = transportBudget (slotBias d (2 * p)) -
          τ * (lamp * √m) * ∑ k : Fin (d * (2 * p)), softplusEntropy (slotBias d (2 * p) k) +
          25 * τ ^ 2 * (radius * Q) *
            ∑ k : Fin (d * (2 * p)), logisticEnvelope (slotBias d (2 * p) k) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
        rfl
    _ ≤ transportBudget (slotBias d (2 * p)) - τ * (lamp * √m) * (d * (n / (8 * M))) +
          25 * τ ^ 2 * (radius * Q) * (d * (288 * n / M)) := by
        gcongr
    _ ≤ transportBudget (slotBias d (2 * p)) - κ * lamp * d * n / (3200 * Q) := by
        rw [e1, e2]
        linarith

/-! ### The dictionary bound -/

/-- **The no-ports dictionary bound from the sources.** This is a conditional step, not the
conclusion of [Anonymous, Section 9][Anonymous2026MonotoneCNF] or Theorem 1: the sources of
`Cslib.Circuits.DictionarySources`, including [Anonymous, Theorem 17 and Lemma 15], are taken as
a hypothesis. For an infinite field without library field ports they are supplied, and the bound is
proved, in `CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the ports case
of Theorem 1 remains open under #8623. From the sources it proves the comparison of Section 9
before the choice of parameters: the lower price of some Vandermonde minor table against the upper
price of every product of a dictionary, which saves `Ω(d a / Q)` on the star budget. The saving is
computed by the second-order expansion of the transport cost instead of the manuscript's
shorter-transport corollary. -/
theorem noPortsDictionaryBound_of_dictionarySources {K : Type*} [Field K]
    (S : DictionarySources K) : NoPortsDictionaryBound K := by
  obtain ⟨hK, κs, hκs, lamp, hlamp, radius, hradius, star, hstar, sharing, hsharing,
    hpricing⟩ := S
  set κ : ℝ := min (lamp / (115200 * radius)) (1 / (4 * (√radius + 1))) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκl : 115200 * radius * κ ≤ lamp := by
    have := min_le_left (lamp / (115200 * radius)) (1 / (4 * (√radius + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hκr : κ * √radius ≤ 1 / 4 := by
    have h := min_le_right (lamp / (115200 * radius)) (1 / (4 * (√radius + 1)))
    have hs := Real.sqrt_nonneg radius
    calc κ * √radius ≤ 1 / (4 * (√radius + 1)) * √radius := by gcongr
      _ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
  set c : ℝ := κ * lamp / (3200 * (star + sharing + 1)) with hcdef
  refine ⟨hK, κs, hκs, c, by positivity, fun α η Cη hα hη hαη => ?_⟩
  filter_upwards [hpricing α η Cη hα hη hαη, eventually_ge_atTop 2] with d hd hd2
  intro a t D L hde hae ha0 had haM ht hD ⟨A, term, hdict⟩
  obtain ⟨p, rfl⟩ : ∃ p, a = 2 * p := ⟨a / 2, (Nat.two_mul_div_two_of_even hae).symm⟩
  obtain ⟨P, hcert, hrad, ⟨v, hv, hlow⟩, hup⟩ :=
    hd (2 * p) t D L hde (by omega) ht hD A term hdict
  set m := log (2 * (d : ℝ)) with hmdef
  have hm : 0 < m := log_pos (by cast_linarith)
  set X : ℝ := d + (1 + d / ((2 * p : ℕ) : ℝ)) * log (d * ((2 * p : ℕ) : ℝ)) ^ 2 with hXdef
  have hX : 0 ≤ X := by positivity
  -- Without products, the upper price contradicts the lower price.
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exfalso
    have h := hup v hv 0 le_rfl (fun f => by simp) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
      (transportBudget (slotBias d (2 * p)) - star * X - 1) (fun ℓ => ℓ.elim0)
    simp only [Nat.cast_zero, mul_zero, log_zero, add_zero] at h
    linarith
  -- With a product, there is a label, so `Q ≥ m`.
  have hcover (ℓ : Fin L) (k : Fin (d * (2 * p))) : ∃ f, f ∈ term ℓ ∧ k ∈ A f := by
    have hk : k ∈ (term ℓ).biUnion A := by rw [(hdict.2.1 ℓ).2]; exact Finset.mem_univ k
    exact Finset.mem_biUnion.mp hk
  have hcols : 0 < d * (2 * p) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨f₀, -, -⟩ := hcover ⟨0, hL⟩ ⟨0, hcols⟩
  set Q := log (2 * d * D) with hQdef
  have hmQ : m ≤ Q := log_le_log (by cast_linarith) (by cast_nlinarith [f₀.pos])
  have hQ : 0 < Q := hm.trans_le hmQ
  -- The label of each column in each product.
  choose g hg using hcover
  -- The parameters of the grid.
  have hlogn : log 2 ≤ log (d * ((2 * p : ℕ) : ℝ)) :=
    log_le_log (by norm_num) (by cast_nlinarith)
  have hM1 : 1 ≤ 100 * log (d * ((2 * p : ℕ) : ℝ)) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this
    linarith
  have hMm : 100 * log (d * ((2 * p : ℕ) : ℝ)) ≤ 200 * m := by
    have : log (d * ((2 * p : ℕ) : ℝ)) ≤ log ((2 * d) * (2 * d)) :=
      log_le_log (by exact_mod_cast hcols) (by cast_nlinarith)
    have h2 : log ((2 * (d : ℝ)) * (2 * d)) = 2 * m := by
      rw [log_mul (by positivity) (by positivity), hmdef]; ring
    linarith
  -- Every product saves `κ lamp d a / (3200 Q)`.
  set τ := κ * √m / Q with hτdef
  have hsave (ℓ : Fin L) := sum_transportCost_le (d := d) (p := p) hm hmQ hM1
    (by linarith [haM]) hMm hlamp hradius hκ hκr hκl (fun k => P.pairing (g ℓ k) (siteOf k))
    (fun k => P.supplierNorm (g ℓ k))
    (fun k => P.abs_pairing_le _ _) (fun k => hrad (g ℓ k)) (fun k => hcert (g ℓ k) k (hg ℓ k).2)
  have hτf (f : Fin D) : τ * P.supplierNorm f ≤ 1 / 4 := by
    have hρ : P.supplierNorm f ≤ √(radius * Q) := Real.le_sqrt_of_sq_le (hrad f)
    have hτ0 : 0 ≤ τ := by positivity
    exact (mul_le_mul_of_nonneg_left hρ hτ0).trans
      (mul_sqrt_le_quarter hm hmQ hradius hκ hκr)
  have hupper := hup v hv τ (by positivity) hτf g hg _ hsave
  -- Compare the two prices.
  have hlog2L : 0 ≤ log (2 * (L : ℝ)) := log_nonneg (by cast_linarith)
  set W := √m * log (2 * (L : ℝ)) with hWdef
  have hW : 0 ≤ W := by positivity
  set n : ℝ := ((2 * p : ℕ) : ℝ) with hndef
  set Z : ℝ := κ * lamp * d * n with hZdef
  have hcmp : Z / (3200 * Q) ≤ star * X + sharing * W := by
    have h := hlow.trans hupper
    have e : sharing * √m * log (2 * (L : ℝ)) = sharing * W := by rw [hWdef]; ring
    linarith
  have hY : star * X + sharing * W ≤ (star + sharing + 1) * (X + W) := by
    have e : (star + sharing + 1) * (X + W) =
        star * X + sharing * W + (star * W + sharing * X + X + W) := by ring
    rw [e]
    linarith [mul_nonneg hstar hW, mul_nonneg hsharing hX]
  have hss : 0 < star + sharing + 1 := by positivity
  rw [div_le_iff₀ (by positivity)] at hcmp
  have hgoal : c * d * n = Z / (3200 * (star + sharing + 1)) := by
    rw [hcdef, hZdef]; ring
  rw [hgoal, div_le_iff₀ (by positivity)]
  calc Z ≤ (star * X + sharing * W) * (3200 * Q) := hcmp
    _ ≤ (star + sharing + 1) * (X + W) * (3200 * Q) := by gcongr
    _ = Q * (X + W) * (3200 * (star + sharing + 1)) := by ring

end Cslib.Circuits
