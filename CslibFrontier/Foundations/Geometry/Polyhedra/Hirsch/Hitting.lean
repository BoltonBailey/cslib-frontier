/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Law

/-!
# Hitting sets for product probability laws

Defines the hitting-set property `Cslib.Polyhedra.Hirsch.Layer.Law.Hits` for a family of
`(2 * c) ^ h` tuples in `Fin h → Ω` against arbitrary coordinatewise events of marginal probability
at least `c⁻¹`, and proves (`Cslib.Polyhedra.Hirsch.Layer.Law.many_samples`) that such a hitting
family exists for all sufficiently large heights `h` whenever `0 < c`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Law.Hits`: a family of `(2 * c) ^ h` length-`h` tuples hits every
  product set `∏ i, P i` whose coordinates each have `p`-probability at least `c⁻¹`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.many_samples`: for any finite law `p` and `0 < c`, a hitting
  sample `p.Hits c h sample` exists for all sufficiently large `h`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Hitting` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer.Law

variable {Ω : Type*} [Fintype Ω] (p : Law Ω) (c : ℕ)

/-- A family of `(2 * c) ^ h` tuples of length `h` hits every coordinatewise family `P : Fin h →
Set Ω` whose marginal `p`-probabilities are all at least `c⁻¹`. -/
def Hits (h : ℕ) (sample : Fin ((2 * c) ^ h) → Fin h → Ω) : Prop :=
  ∀ P : Fin h → Set Ω, (∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i)) → ∃ j, ∀ i, sample j i ∈ P i

/-- For any finite law `p` and `0 < c`, a `(2 * c) ^ h`-sized hitting sample for `p.copies h`
exists for all sufficiently large `h`. -/
theorem many_samples (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop, ∃ sample, p.Hits c h sample := by
  have ht : Tendsto (fun h : ℕ => (h : ℝ) / (2 : ℝ) ^ h * Fintype.card Ω) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)).mul_const
      (Fintype.card Ω : ℝ)
  filter_upwards [ht.eventually (eventually_lt_nhds zero_lt_one)] with h hh
  let I := {P : Fin h → Set Ω // ∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i)}
  let event := fun (P : I) (x : Fin h → Ω) => ∀ i, x i ∈ P.val i
  have he : ∀ P, (c : ℝ)⁻¹^h ≤ (p.copies h).prob (event P) := by
    intro P
    change _ ≤ (product _).prob (fun x => ∀ i, x i ∈ P.val i)
    rw [independent (fun _ : Fin h => p) (fun i x => x ∈ P.val i)]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity : ∀ i : Fin h,
      i ∈ Finset.univ → 0 ≤ (c : ℝ)⁻¹) (fun i _ => P.property i)
  have hn : Fintype.card I ≤ 2 ^ (Fintype.card Ω*h) := by
    simpa [I, pow_mul] using Fintype.card_subtype_le (fun P : Fin h → Set Ω =>
      ∀ i, (c : ℝ)⁻¹ ≤ p.prob (· ∈ P i))
  have hpow : (Fintype.card Ω*h : ℕ) < (2 : ℝ) ^ h := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hh
    simpa [mul_comm] using hh
  have hmul : -(((2 * c) ^ h : ℕ) : ℝ) * (c : ℝ)⁻¹^h = -(2 : ℝ) ^ h := by
    have hn : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [neg_mul, mul_pow, hn]
  have hcnt : Fintype.card I * Real.exp (-(((2 * c) ^ h : ℕ) : ℝ) * (c : ℝ)⁻¹^h) < 1 := by
    rw [hmul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    apply lt_of_le_of_lt _ (Real.exp_lt_exp.mpr hpow)
    calc
      _ ≤ (2 : ℝ) ^ (Fintype.card Ω*h) := by exact_mod_cast hn
      _ ≤ (Real.exp 1) ^ (Fintype.card Ω*h) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
  obtain ⟨sample, hs⟩ := (p.copies h).hitting ((2 * c) ^ h) event _ he hcnt
  exact ⟨sample, fun P hp => hs ⟨P, hp⟩⟩

end Cslib.Polyhedra.Hirsch.Layer.Law
