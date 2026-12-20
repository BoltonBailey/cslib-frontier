/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.OptimalAuction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bulow–Klemperer theorem

For a single item and i.i.d. bidders drawn from a regular distribution `μ` with density `f` on
`[0, h]`, the **Bulow–Klemperer theorem** ([BulowKlemperer1996], Corollary on p. 189;
[Roughgarden2016], Theorem 6.5; [Hartline2021], Theorem 5.2.1, p. 165) states that the expected
revenue of the second-price (Vickrey) auction with **no reserve price** and `n + 1` bidders is at
least the expected revenue of Myerson's optimal auction with `n` bidders (and hence at least that
of every DSIC, IR—or pure-strategy Bayes–Nash equilibrium with nonpositive zero-type payments—
`n`-bidder single-item mechanism, possibly randomizing its allocation in
`Vickrey.singleItemSimplex`).

The proof follows the standard virtual-welfare argument:

1. For any valuation distribution with a density, the expected virtual valuation is zero
   (`HasValueDensity.integral_virtualValue_eq_zero`), by applying the one-dimensional revenue
   identity `HasValueDensity.integral_payment_eq_integral_virtualValue_mul` to the constant
   allocation curve `g = 1`.
2. Decompose `Fin (n + 1)` via `MeasurableEquiv.piFinSuccAbove _ (Fin.last n)` into the extra
   bidder and the first `n` bidders. Run Myerson's optimal `n`-bidder reserve rule on the first
   `n` bidders, and assign any remaining weight `1 − ∑ⱼ rⱼ` to the `(n + 1)`-th bidder. By
   independence (`integral_prod_mul`) and step 1, the extra bidder's expected virtual surplus is
   `0`, so the combined expected virtual welfare equals Myerson's `n`-bidder optimal revenue.
3. Because `μ` is regular, its virtual valuation `φ` is strictly increasing on `(0, ∞)`. On the
   almost-sure event that all bids are strictly positive, the `(n + 1)`-bidder Vickrey allocation
   gives weight `1` to the highest bidder, which dominates this convex combination pointwise.
   Integrating yields `E[revenue(Myerson_n)] ≤ E[revenue(Vickrey_{n+1})]`.

## Main results

* `SingleParameter.HasValueDensity.integral_virtualValue_eq_zero`: `E[φ(v)] = 0`.
* `SingleParameter.Vickrey.integral_sum_payment_reserve_le_vickrey_succ`: **Bulow–Klemperer
  theorem** comparing Myerson's `n`-bidder reserve auction to the `(n + 1)`-bidder Vickrey auction.
* `SingleParameter.Vickrey.integral_sum_payment_le_vickrey_succ`: **Bulow–Klemperer theorem** for
  arbitrary DSIC, individually rational `n`-bidder single-item mechanisms.
* `SingleParameter.Vickrey.integral_sum_payment_le_vickrey_succ_of_interimOptimal`:
  **Bulow–Klemperer
  theorem** for arbitrary Bayes–Nash equilibria of `n`-bidder single-item mechanisms with
  nonpositive zero-type interim payments.

## References

* [J. Bulow, P. Klemperer, *Auctions versus negotiations*][BulowKlemperer1996]
* [T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*][Roughgarden2016]
* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter

/-- **Expected virtual valuation is zero**: applying the one-dimensional revenue identity
`HasValueDensity.integral_payment_eq_integral_virtualValue_mul` to the constant curve `g = 1`
gives `E[φ(v)] = E[v − ∫₀ᵛ 1] = 0`. -/
theorem HasValueDensity.integral_virtualValue_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ∫ v, virtualValue μ f v ∂μ = 0 := by
  simpa [intervalIntegral.integral_const] using
    (hμ.integral_payment_eq_integral_virtualValue_mul (g := fun _ => 1) measurable_const
      (B := 1) fun _ _ => by norm_num).symm

namespace Vickrey

private theorem reserve_abs_le_one {n : ℕ} (φ : ℝ → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    |reserveAllocation φ v i| ≤ 1 :=
  abs_le_one_of_mem_singleItemSimplex
    (singleItemFeasible_subset_singleItemSimplex (reserveAllocation_mem_singleItemFeasible φ v)) i

private theorem reserve_myerson_eq_and_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (n : ℕ) :
    (∫ v, ∑ i : Fin n, (myerson (reserveAllocation (virtualValue μ f))).payment v i
        ∂Measure.pi (fun _ : Fin n => μ) =
      ∫ v, ∑ i : Fin n, virtualValue μ f (v i) * reserveAllocation (virtualValue μ f) v i
        ∂Measure.pi (fun _ : Fin n => μ)) ∧
      Integrable (fun v : Fin n → ℝ =>
          ∑ i : Fin n, virtualValue μ f (v i) * reserveAllocation (virtualValue μ f) v i)
        (Measure.pi fun _ : Fin n => μ) :=
  ⟨integral_sum_myersonPayment_eq (fun _ => hμ)
      (fun i => measurable_reserveAllocation hμ.measurable_virtualValue i)
      (fun v _ => reserve_abs_le_one _ v),
    integrable_finsetSum _ fun i _ => integrable_virtualValue_mul (fun _ => hμ) i
      (measurable_reserveAllocation hμ.measurable_virtualValue i)
      (fun v _ => reserve_abs_le_one _ v i)⟩

/-- **Bulow–Klemperer theorem (Myerson reserve vs. Vickrey with one extra bidder)**
([BulowKlemperer1996], Corollary on p. 189; [Roughgarden2016], Theorem 6.5; [Hartline2021],
Theorem 5.2.1, p. 165): for i.i.d. regular bidders drawn from `μ`, the expected revenue of
Myerson's optimal `n`-bidder reserve auction is at most the expected revenue of the `(n + 1)`-bidder
Vickrey auction with no reserve price. -/
theorem integral_sum_payment_reserve_le_vickrey_succ
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h) (n : ℕ) :
    ∫ v, ∑ i : Fin n, (myerson (reserveAllocation (virtualValue μ f))).payment v i
        ∂Measure.pi (fun _ : Fin n => μ) ≤
      ∫ v, ∑ i : Fin (n + 1), (Vickrey.mechanism (ι := Fin (n + 1))).payment v i
        ∂Measure.pi (fun _ : Fin (n + 1) => μ) := by
  set φ := virtualValue μ f
  set ν := Measure.pi (fun _ : Fin n => μ)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
  obtain ⟨hres_eq, hres_int⟩ := reserve_myerson_eq_and_integrable hμ n
  have hB_vic : ∀ v : Fin (n + 1) → ℝ, 0 ≤ v → ∀ i, |allocation v i| ≤ 1 := fun v _ =>
    abs_le_one_of_mem_singleItemSimplex
      (singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible v))
  rw [hres_eq, mechanism_isDSIC.integral_sum_payment_eq mechanism_isNormalized (fun _ => hμ)
    (fun i => measurable_allocation i) hB_vic]
  have hA_int := hres_int.comp_snd μ
  have hB_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      φ p.1 * (1 - ∑ j : Fin n, reserveAllocation φ p.2 j)) (μ.prod ν) :=
    hμ.integrable_virtualValue.mul_prod ((integrable_const 1).sub (integrable_finsetSum _ fun j _ =>
      Integrable.of_bound
        (measurable_reserveAllocation hμ.measurable_virtualValue j).aestronglyMeasurable
        1 (.of_forall fun w => reserve_abs_le_one φ w j)))
  have hLHS : ∫ w, ∑ j : Fin n, φ (w j) * reserveAllocation φ w j ∂ν =
      ∫ p : ℝ × (Fin n → ℝ), ((∑ j : Fin n, φ (p.2 j) * reserveAllocation φ p.2 j) +
        φ p.1 * (1 - ∑ j : Fin n, reserveAllocation φ p.2 j)) ∂(μ.prod ν) := by
    rw [integral_add hA_int hB_int,
      integral_prod_mul φ (fun w => 1 - ∑ j : Fin n, reserveAllocation φ w j),
      show ∫ x, φ x ∂μ = 0 from hμ.integral_virtualValue_eq_zero, zero_mul, add_zero,
      integral_prod _ hA_int]
    simp only [integral_const, probReal_univ, one_smul, φ, ν]
  rw [hLHS, ← hmp.integral_comp']
  refine integral_mono_ae (hA_int.add hB_int) (hmp.integrable_comp_of_integrable
    (integrable_finsetSum _ fun i _ => integrable_virtualValue_mul (fun _ => hμ) i
      (measurable_allocation i) (fun v hv => hB_vic v hv i))) ?_
  have hae_pos : ∀ᵐ p ∂(μ.prod ν), ∀ i : Fin (n + 1), 0 < e.symm p i := by
    have := hμ.nullSingletonClass
    refine hmp.quasiMeasurePreserving.ae (ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => μ) i).ae ?_)
    filter_upwards [hμ.ae_mem, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx h0 using
      lt_of_le_of_ne hx.1 (Ne.symm h0)
  filter_upwards [hae_pos] with p hv
  set v := e.symm p
  obtain ⟨w, hw⟩ := exists_wins v
  have hle (i : Fin (n + 1)) : φ (v i) ≤ φ (v w) :=
    (eq_or_ne i w).elim (· ▸ le_rfl) fun hi =>
      (hreg.strictMonoOn_Ioi hμ).monotoneOn (hv i) (hv w) (hw i hi).1
  have hr : 0 ≤ 1 - ∑ j : Fin n, reserveAllocation φ p.2 j :=
    sub_nonneg.2 (reserveAllocation_mem_singleItemFeasible φ p.2).2
  calc (∑ j : Fin n, φ (p.2 j) * reserveAllocation φ p.2 j) +
        φ p.1 * (1 - ∑ j : Fin n, reserveAllocation φ p.2 j)
    _ ≤ (∑ j : Fin n, φ (v w) * reserveAllocation φ p.2 j) +
          φ (v w) * (1 - ∑ j : Fin n, reserveAllocation φ p.2 j) := by
        gcongr with j _
        · exact reserveAllocation_nonneg φ p.2 j
        · simpa [v, e] using hle j.castSucc
        · simpa [v, e] using hle (Fin.last n)
    _ = φ (v w) := by
        rw [← Finset.mul_sum]
        ring
    _ = ∑ i : Fin (n + 1), φ (v i) * allocation v i := by
        rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun j _ hj => by
          simp [allocation_eq_zero_iff.2 fun h => hj (h.unique hw)],
          allocation_eq_one_iff.2 hw, mul_one]

/-- **Bulow–Klemperer theorem (DSIC form)** ([BulowKlemperer1996], Corollary on p. 189;
[Roughgarden2016], Theorem 6.5; [Hartline2021], Theorem 5.2.1, p. 165): for i.i.d. regular bidders
drawn from `μ`, every DSIC, individually rational `n`-bidder single-item mechanism (which may
randomize its allocation in `singleItemSimplex`) has expected revenue at most that of the
`(n + 1)`-bidder Vickrey auction with no reserve price. -/
theorem integral_sum_payment_le_vickrey_succ
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h) {n : ℕ}
    {M : Mechanism (Fin n)} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i : Fin n, M.payment v i ∂Measure.pi (fun _ : Fin n => μ) ≤
      ∫ v, ∑ i : Fin (n + 1), (Vickrey.mechanism (ι := Fin (n + 1))).payment v i
        ∂Measure.pi (fun _ : Fin (n + 1) => μ) :=
  (integral_sum_payment_le_reserve hμ hreg hM hIR hMX hMm).trans
    (integral_sum_payment_reserve_le_vickrey_succ hμ hreg n)

/-- **Bulow–Klemperer theorem (Bayes–Nash / BIC form)** ([BulowKlemperer1996], Corollary on p. 189;
[Hartline2021], Theorem 5.2.1, p. 165): for i.i.d. regular bidders drawn from `μ`, every
pure-strategy Bayes–Nash equilibrium `β : Fin n → ℝ → ℝ` of an `n`-bidder single-item mechanism
(which may randomize its allocation in `singleItemSimplex`) with nonpositive zero-type interim
payments, measurable composed allocations, and jointly integrable payments under `Measure.pi` has
expected revenue at most that of the `(n + 1)`-bidder Vickrey auction with no reserve price. -/
theorem integral_sum_payment_le_vickrey_succ_of_interimOptimal
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h) {n : ℕ}
    {M : Mechanism (Fin n)} {β : Fin n → ℝ → ℝ}
    (hBN : M.InterimOptimal (fun _ => μ) (fun _ => h) β)
    (h0 : ∀ i, M.interimPayment (fun _ => μ) β i (β i 0) ≤ 0)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i)
      (Measure.pi fun _ : Fin n => μ))
    (hx : ∀ i, Measurable fun v : Fin n → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i : Fin n, M.payment (fun j => β j (v j)) i ∂Measure.pi (fun _ : Fin n => μ) ≤
      ∫ v, ∑ i : Fin (n + 1), (Vickrey.mechanism (ι := Fin (n + 1))).payment v i
        ∂Measure.pi (fun _ : Fin (n + 1) => μ) := by
  have hB : ∀ b : Fin n → ℝ, 0 ≤ b → ∀ i, |M.allocation b i| ≤ 1 :=
    fun b hb => abs_le_one_of_mem_singleItemSimplex (hMX b hb)
  obtain ⟨hres_eq, hres_int⟩ := reserve_myerson_eq_and_integrable hμ n
  have hmax := isVirtualWelfareMaximizing_reserveAllocation (ι := Fin n)
    (hreg.strictMonoOn_Ioi hμ).monotoneOn (virtualValue_le μ f 0)
  have hvw_le : ∫ v, ∑ i : Fin n, virtualValue μ f (v i) * M.allocation (fun j => β j (v j)) i
        ∂Measure.pi (fun _ : Fin n => μ) ≤
      ∫ v, ∑ i : Fin n, (myerson (reserveAllocation (virtualValue μ f))).payment v i
        ∂Measure.pi (fun _ : Fin n => μ) := by
    rw [hres_eq]
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ => Integrable.mono'
        ((measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
          hμ.integrable_virtualValue).norm
        ((hμ.measurable_virtualValue.comp (measurable_pi_apply i)).mul (hx i)).aestronglyMeasurable
        ((ae_mem_box fun _ : Fin n => hμ).mono fun v hv => by
          simpa only [norm_mul, Real.norm_eq_abs, Function.comp_apply, Function.eval] using
            mul_le_of_le_one_right (abs_nonneg _) (hB _ (fun j => hBN.nonneg (hv j)) i)))
      hres_int ((ae_mem_box fun _ : Fin n => hμ).mono fun v hv =>
        (hmax v fun j => (hv j).1).2 _ (hMX _ fun j => hBN.nonneg (hv j)))
  linarith [hBN.integral_sum_payment_eq (fun _ => hμ) hp hx hB,
    Finset.sum_nonpos (s := Finset.univ) fun i _ => h0 i,
    integral_sum_payment_reserve_le_vickrey_succ hμ hreg n]

end Vickrey

end Cslib.GameTheory.SingleParameter
