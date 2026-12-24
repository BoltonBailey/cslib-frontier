/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Holmstrom
public import CslibFrontier.GameTheory.Mechanism.Indirect
public import CslibFrontier.GameTheory.Mechanism.Taxation
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Ring

/-!
# Connected-domain payment uniqueness, budget deficits, and multi-parameter revenue equivalence

This module completes the payment-uniqueness and revenue-equivalence results of [Nisan2007],
§9.5.5 (pp. 230–231) and §9.6.3 (pp. 235–237):

1. **Connected-domain DSIC payment uniqueness** ([Nisan2007], Theorem 9.37 and §9.5.5 Corollary (i),
   pp. 230–231): for a finite outcome space `Ω`, if agent `i`'s valuation domain `V i ⊆ (Ω → ℝ)` is
   connected (`IsPreconnected (V i)` in the product topology on `Ω → ℝ`, requiring neither convexity
   nor smoothness), then any two DSIC mechanisms on `V` sharing the same outcome rule differ in
   agent `i`'s payment only by a function `hᵢ(b₋ᵢ)` independent of `bᵢ`
   (`Mechanism.payment_sub_eq_of_isPreconnected`,
   `Mechanism.isDSICOn_iff_exists_payment_shift_of_isPreconnected`), and every DSIC
   welfare-maximizing mechanism on connected domains is a Groves mechanism
   (`Mechanism.exists_groves_of_isPreconnected`). The proof follows Nisan's partition of `V i` by
   outcomes, using finite unions of closures (`Set.Finite.closure_biUnion`) to handle unbounded
   connected domains without assuming positive metric distance between disjoint closed sets.
2. **Bilateral trade DSIC budget deficit** ([Nisan2007], §9.3.5.3 and §9.5.5 Corollary (ii),
   pp. 220–221, 231): using `Mechanism.twoOutcomeVal` from `Holmstrom.lean` on
   `bilateralTradeDomains v_l v_h`, any DSIC welfare-maximizing mechanism making zero payments on
   no-trade charges the buyer `v_s` and pays the seller `v_b` on trade (`v_l < v_s < v_b < v_h`),
   incurring a strict subsidy `v_s - v_b < 0` (`bilateralTrade_payments_of_zero_noTrade`); more
   generally, any DSIC, welfare-maximizing, ex-post individually rational mechanism satisfies
   `p_buyer + p_seller ≤ v_s - v_b < 0` on every profitable trade `v_l ≤ v_s < v_b ≤ v_h`
   (`bilateralTrade_budget_deficit_of_isIROn`).
3. **Public project DSIC budget deficit** ([Nisan2007], §9.3.5.5 and §9.5.5 Corollary (iii),
   pp. 221, 231): for a public project of cost `C > 0` and nonnegative citizen valuations
   `publicProjectDomains`, the Clarke-pivot VCG mechanism `publicProjectVCG C f` is DSIC, ex-post
   IR, and makes no positive transfers. Every DSIC, socially efficient, ex-post IR mechanism charges
   each citizen at most its Clarke-pivot VCG payment (`publicProject_payment_le_vcg_of_isIROn`, with
   equality when zero-value citizens pay `0`). On any built profile (`C < ∑ i, vᵢ`), total VCG
   payments satisfy `∑ i, pᵢ ≤ C` always (`publicProjectVCG_sum_payment_le`), with strict deficit
   `∑ i, pᵢ < C` whenever at least two citizens have strictly positive valuation
   (`publicProjectVCG_sum_payment_lt`); note that in contrast to the unqualified remark on p. 221 of
   [Nisan2007], equality `∑ i, pᵢ = C` occurs when a single citizen has `v_{i₀} > C` and all other
   citizens have `v_j = 0`. Consequently, for `2 ≤ Fintype.card ι` and `0 < C`, no DSIC, efficient,
   ex-post IR mechanism recovers the project cost on all built profiles
   (`not_publicProject_costRecovery_of_isIROn`).
4. **Multi-parameter convex-domain Bayesian Revenue Equivalence** ([Nisan2007], §9.6.3,
   Theorem 9.46, pp. 235–237): at the measure-theoretic interim level (for arbitrary prior
   measures without requiring `IsProbabilityMeasure`), any two direct `BayesianMechanism`s
   satisfying `InterimTruthful` with integrable interim utilities and interim payment slices,
   shared priors, valuations, and outcome rule, and a convex valuation space
   `Set.range (D₁.valuation i) ⊆ (Ω → ℝ)` for a fixed player `i` have constant interim-payment
   difference across types `t : T i`
   (`BayesianMechanism.interimPayment_sub_eq_of_interimTruthful`). For two indirect
   `BayesianMechanism`s sharing priors and valuations, with `InterimOptimal` strategies realizing
   the same social choice function, integrable interim utilities (`HasIntegrableUtility`), and
   integrable interim payment slices (`HasIntegrableInterimPayment`), the fixed-player results
   require a convex valuation space `Set.range (M₁.valuation i) ⊆ (Ω → ℝ)` and matching interim
   payment integrals at a reference type `t₀ : T i` for that fixed player `i`: for arbitrary prior
   measures (without requiring `IsProbabilityMeasure`), this forces identical raw interim payment
   integrals for player `i` at every type `t : T i`
   (`BayesianMechanism.interimPayment_eq_of_implementsInBayesNash`), and adding independent
   probability priors `[∀ j, IsProbabilityMeasure (M₁.prior j)]` together with product-measure
   integrability of player `i`'s ex-ante equilibrium payments against `Measure.pi M₁.prior` and
   `Measure.pi M₂.prior` yields equal ex-ante expected payments from player `i`
   (`BayesianMechanism.integral_payment_eq_of_implementsInBayesNash`). For total expected revenue
   (`BayesianMechanism.integral_sum_payment_eq_of_implementsInBayesNash`), under independent
   probability priors `[∀ i, IsProbabilityMeasure (M₁.prior i)]`, **every** player `i` must have
   a convex valuation space `Set.range (M₁.valuation i) ⊆ (Ω → ℝ)`, a reference type `t₀ : T i`
   with matching interim expected payments, and product-measure integrable ex-ante equilibrium
   payments against `Measure.pi M₁.prior` and `Measure.pi M₂.prior`. By reducing along convex
   segments to `SingleParameter.IsTruthfulOn.payment_eq`, this proves Theorem 9.46 (pp. 236–237)
   without Nisan's auxiliary continuous-differentiability assumption (Assumption 2, p. 237) and
   without assuming `Ω` is finite. Applying this to the public project yields the Bayesian
   public-project budget-deficit corollary (`BayesianMechanism.publicProject_interimPayment_le_vcg`,
   `BayesianMechanism.publicProject_expected_revenue_le_vcg`, [Nisan2007], §9.6.3, p. 237).

No running-time or computability claim is made in this module.

## Main definitions

* `Mechanism.bilateralTradeDomains`: convex buyer/seller valuation domains on `[v_l, v_h]`.
* `Mechanism.publicProjectDomains`: convex nonnegative citizen valuation domains for a public
  project.
* `Mechanism.IsPublicProjectEfficient`: social efficiency for a public project of cost `C`.
* `Mechanism.publicProjectVCG`: Clarke-pivot VCG mechanism for the public project problem.
* `BayesianMechanism.publicProjectVCGBayesian`: direct Bayesian wrapper for public-project VCG.

## Main results

* `Mechanism.payment_sub_eq_of_isPreconnected`,
  `Mechanism.isDSICOn_iff_exists_payment_shift_of_isPreconnected`,
  `Mechanism.exists_groves_of_isPreconnected`: **Theorem 9.37** and **§9.5.5 Corollary (i)**
  ([Nisan2007], pp. 230–231).
* `Mechanism.bilateralTrade_payments_of_zero_noTrade`,
  `Mechanism.bilateralTrade_budget_deficit_of_isIROn`,
  `Mechanism.not_bilateralTrade_budgetBalanced_of_isIROn`: **§9.5.5 Corollary (ii)** ([Nisan2007],
  p. 231).
* `Mechanism.publicProjectVCG_isDSICOn`, `Mechanism.publicProjectVCG_isIROn`,
  `Mechanism.publicProjectVCG_noPositiveTransfersOn`, `Mechanism.publicProjectVCG_sum_payment_le`,
  `Mechanism.publicProjectVCG_sum_payment_lt`, `Mechanism.publicProject_payment_eq_vcg_of_zero_pay`,
  `Mechanism.publicProject_payment_le_vcg_of_isIROn`,
  `Mechanism.not_publicProject_costRecovery_of_isIROn`: **§9.3.5.5** and **§9.5.5 Corollary (iii)**
  ([Nisan2007], pp. 221, 231).
* `BayesianMechanism.interimPayment_sub_eq_of_interimTruthful`: measure-theoretic interim form of
  direct multi-parameter revenue equivalence on convex valuation domains (arbitrary prior measures
  under `InterimTruthful` and integrable interim utilities/payments).
* `BayesianMechanism.interimPayment_eq_of_implementsInBayesNash`: fixed-player raw interim payment
  integral equality for two indirect mechanisms with `InterimOptimal` strategies, integrable
  interim utilities and payment slices, a convex valuation space for player `i`, and a matching
  reference type `t₀ : T i` (arbitrary prior measures; genuine interim expectations under
  `IsProbabilityMeasure`).
* `BayesianMechanism.integral_payment_eq_of_implementsInBayesNash`: **Theorem 9.46 (fixed-player
  ex-ante payment)** ([Nisan2007], §9.6.3, pp. 236–237), adding independent probability priors
  `[∀ j, IsProbabilityMeasure (M₁.prior j)]` and product-measure integrable ex-ante equilibrium
  payments for player `i` (with convex valuation space and matching reference type `t₀ : T i` for
  player `i`).
* `BayesianMechanism.integral_sum_payment_eq_of_implementsInBayesNash`: **Theorem 9.46 (Multi-
  parameter Revenue Equivalence Principle, total expected revenue)** ([Nisan2007], §9.6.3,
  pp. 236–237), under independent probability priors `[∀ i, IsProbabilityMeasure (M₁.prior i)]`,
  requiring a convex valuation space, a matching reference type `t₀ : T i`, and product-measure
  integrable ex-ante equilibrium payments for **every** player `i`.
* `BayesianMechanism.publicProject_interimPayment_le_vcg`,
  `BayesianMechanism.publicProject_expected_revenue_le_vcg`: Bayesian public project budget deficit
  ([Nisan2007], §9.6.3, p. 237).

## References

* [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*][Nisan2007]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory

/-! ### 1. Connected-domain DSIC payment uniqueness (Nisan 2007, Theorem 9.37 & §9.5.5 Cor. (i)) -/

namespace Mechanism

variable {ι Ω : Type*}

private theorem update_mem_domain [DecidableEq ι] {V : ι → Set (Ω → ℝ)} {b : ι → Ω → ℝ} {i : ι}
    {v : Ω → ℝ} (hb : ∀ j, b j ∈ V j) (hv : v ∈ V i) :
    ∀ j, Function.update b i v j ∈ V j := fun j => by
  rcases eq_or_ne j i with rfl | hji <;> simp [*, hb j]

/-- **DSIC payment uniqueness on arbitrary connected domains** ([Nisan2007], Theorem 9.37, §9.5.5,
pp. 230–231): for a finite outcome space `Ω`, if `M₁` and `M₂` are DSIC on `V` with the same
outcome rule and `V i` is connected (`IsPreconnected (V i)` in the product topology on `Ω → ℝ`),
then `p₁(vᵢ, b₋ᵢ) − p₂(vᵢ, b₋ᵢ)` is independent of `vᵢ ∈ V i`. -/
theorem payment_sub_eq_of_isPreconnected [DecidableEq ι] [Finite Ω] {M₁ M₂ : Mechanism ι Ω}
    {V : ι → Set (Ω → ℝ)} (hout : M₁.outcome = M₂.outcome)
    (hM₁ : M₁.IsDSICOn V) (hM₂ : M₂.IsDSICOn V) {i : ι} (hV : IsPreconnected (V i))
    {b : ι → Ω → ℝ} (hb : ∀ j, b j ∈ V j) {v₀ v₁ : Ω → ℝ} (hv₀ : v₀ ∈ V i) (hv₁ : v₁ ∈ V i) :
    M₁.payment (Function.update b i v₁) i - M₂.payment (Function.update b i v₁) i =
      M₁.payment (Function.update b i v₀) i - M₂.payment (Function.update b i v₀) i := by
  have := Fintype.ofFinite Ω
  obtain ⟨p₁, hp₁, hmax₁⟩ := (isDSICOn_iff_taxation.1 hM₁) i b fun j _ => hb j
  obtain ⟨p₂, hp₂, hmax₂⟩ := (isDSICOn_iff_taxation.1 hM₂) i b fun j _ => hb j
  set f : (Ω → ℝ) → Ω := fun v => M₁.outcome (Function.update b i v)
  have hf₂ : ∀ v, M₂.outcome (Function.update b i v) = f v := fun v => by simp only [f, hout]
  set a₀ : Ω := f v₀
  set B : Set Ω := {a | p₁ a - p₁ a₀ = p₂ a - p₂ a₀}
  set U₁ : Set (Ω → ℝ) := {v ∈ V i | f v ∈ B}
  set U₂ : Set (Ω → ℝ) := {v ∈ V i | f v ∉ B}
  have hfib : ∀ S : Set Ω, {v ∈ V i | f v ∈ S} = ⋃ a ∈ S, {v ∈ V i | f v = a} := fun S => by
    ext v
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨hv, hS⟩ => ⟨f v, hS, hv, rfl⟩, fun ⟨_, hS, hv, heq⟩ => ⟨hv, heq ▸ hS⟩⟩
  have hdisj : Disjoint (closure U₁) (closure U₂) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [show U₁ = {v ∈ V i | f v ∈ B} from rfl, hfib B, (Set.toFinite B).closure_biUnion] at hx₁
    rw [show U₂ = {v ∈ V i | f v ∈ Bᶜ} from rfl, hfib Bᶜ, (Set.toFinite Bᶜ).closure_biUnion] at hx₂
    simp only [mem_iUnion, exists_prop] at hx₁ hx₂
    obtain ⟨a, haB, hxa⟩ := hx₁
    obtain ⟨c, hcB, hxc⟩ := hx₂
    have hdiff_eq : p₁ c - p₁ a = p₂ c - p₂ a := by
      refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
      obtain ⟨va, ⟨hva_mem, hva_eq⟩, hva_dist⟩ := Metric.mem_closure_iff.1 hxa (ε / 4) (by linarith)
      obtain ⟨vc, ⟨hvc_mem, hvc_eq⟩, hvc_dist⟩ := Metric.mem_closure_iff.1 hxc (ε / 4) (by linarith)
      have h1a := hmax₁ va hva_mem c ⟨vc, hvc_mem, hvc_eq⟩
      have h1c := hmax₁ vc hvc_mem a ⟨va, hva_mem, hva_eq⟩
      have h2a := hmax₂ va hva_mem c ⟨vc, hvc_mem, (hf₂ vc).trans hvc_eq⟩
      have h2c := hmax₂ vc hvc_mem a ⟨va, hva_mem, (hf₂ va).trans hva_eq⟩
      simp only [hf₂, show M₁.outcome (Function.update b i va) = a from hva_eq,
        show M₁.outcome (Function.update b i vc) = c from hvc_eq, hva_eq, hvc_eq] at h1a h1c h2a h2c
      have hdist (ω : Ω) : |vc ω - va ω| < ε / 2 := by
        have h1 : |vc ω - va ω| ≤ dist vc va := Real.dist_eq (vc ω) (va ω) ▸ dist_le_pi_dist vc va ω
        have h2 := dist_triangle vc x va
        rw [dist_comm vc x] at h2
        linarith
      have habs : |(p₁ c - p₁ a) - (p₂ c - p₂ a)| ≤ (vc c - va c) - (vc a - va a) :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith [hdist c, hdist a, le_abs_self (vc c - va c), neg_le_abs (vc a - va a)]
    exact hcB (show p₁ c - p₁ a₀ = p₂ c - p₂ a₀ by
      linarith [show p₁ a - p₁ a₀ = p₂ a - p₂ a₀ from haB])
  have hv₁_in : f v₁ ∈ B := by
    by_contra hnotB
    have hsub₁ := subset_compl_iff_disjoint_right.2 (hdisj.mono_left subset_closure)
    have hsub₂ := subset_compl_iff_disjoint_right.2 (hdisj.symm.mono_left subset_closure)
    obtain ⟨w, hwV, hw₂, hw₁⟩ := hV (closure U₂)ᶜ (closure U₁)ᶜ
      isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
      (fun v hv => by
        by_cases hB : f v ∈ B
        · exact Or.inl (hsub₁ ⟨hv, hB⟩)
        · exact Or.inr (hsub₂ ⟨hv, hB⟩))
      ⟨v₀, hv₀, hsub₁ ⟨hv₀, show p₁ a₀ - p₁ a₀ = p₂ a₀ - p₂ a₀ by ring⟩⟩
      ⟨v₁, hv₁, hsub₂ ⟨hv₁, hnotB⟩⟩
    exact (em (f w ∈ B)).elim (fun hB => hw₁ (subset_closure ⟨hwV, hB⟩))
      (fun hB => hw₂ (subset_closure ⟨hwV, hB⟩))
  rw [hp₁ v₁ hv₁, hp₂ v₁ hv₁, hp₁ v₀ hv₀, hp₂ v₀ hv₀, hf₂ v₁, hf₂ v₀]
  linarith [show p₁ (f v₁) - p₁ a₀ = p₂ (f v₁) - p₂ a₀ from hv₁_in]

/-- **Theorem 9.37 (payment uniqueness on connected domains, full equivalence)** ([Nisan2007],
§9.5.5, pp. 230–231): for a finite outcome space `Ω` and connected domains `V i`, given a DSIC
mechanism `(f, p)` on `V`, a mechanism `(f, p')` with the same outcome rule is DSIC on `V` if and
only if there exist report-independent shifts `hᵢ(b₋ᵢ)` such that `p' b i = p b i + h i b` for all
profiles `b` in `V`. -/
theorem isDSICOn_iff_exists_payment_shift_of_isPreconnected [DecidableEq ι] [Finite Ω]
    {f : (ι → Ω → ℝ) → Ω} {p p' : (ι → Ω → ℝ) → ι → ℝ} {V : ι → Set (Ω → ℝ)}
    (hM : IsDSICOn (⟨f, p⟩ : Mechanism ι Ω) V) (hV : ∀ i, IsPreconnected (V i)) :
    IsDSICOn (⟨f, p'⟩ : Mechanism ι Ω) V ↔
      ∃ h : ι → (ι → Ω → ℝ) → ℝ,
        (∀ i b v, h i (Function.update b i v) = h i b) ∧
        ∀ b, (∀ j, b j ∈ V j) → ∀ i, p' b i = p b i + h i b := by
  classical
  constructor
  · intro hM'
    let v₀ : ι → Ω → ℝ := fun i => if hne : (V i).Nonempty then hne.some else 0
    let h : ι → (ι → Ω → ℝ) → ℝ := fun i b =>
      p' (Function.update b i (v₀ i)) i - p (Function.update b i (v₀ i)) i
    refine ⟨h, fun i b v => by simp only [h, Function.update_idem], fun b hb i => ?_⟩
    have hne : (V i).Nonempty := ⟨b i, hb i⟩
    have hv₀ : v₀ i ∈ V i := by simpa only [v₀, hne, ↓reduceDIte] using hne.some_mem
    have key := payment_sub_eq_of_isPreconnected (M₁ := ⟨f, p'⟩) (M₂ := ⟨f, p⟩) rfl hM' hM
      (hV i) hb hv₀ (hb i)
    simp only [Function.update_eq_self] at key
    dsimp only [h]
    linarith
  · rintro ⟨h, hh, hpay⟩ i b v hb hv
    have key := hM i b v hb hv
    simp only [utility, hpay b hb i, hpay (Function.update b i v) (update_mem_domain hb hv) i,
      hh i b v] at key ⊢
    linarith

/-- **§9.5.5 Corollary (i) (Groves uniqueness on connected domains)** ([Nisan2007], p. 231): for a
finite outcome space `Ω` and arbitrary connected valuation domains `V i`, every DSIC,
welfare-maximizing direct mechanism on `V` is a Groves mechanism on `V`. -/
theorem exists_groves_of_isPreconnected [Fintype ι] [DecidableEq ι] [Finite Ω]
    {M : Mechanism ι Ω} {V : ι → Set (Ω → ℝ)}
    (hM : M.IsDSICOn V) (hf : IsWelfareMaximizingOn M.outcome V)
    (hV : ∀ i, IsPreconnected (V i)) :
    ∃ h : ι → (ι → Ω → ℝ) → ℝ,
      (∀ i b v, h i (Function.update b i v) = h i b) ∧
      ∀ b, (∀ j, b j ∈ V j) → ∀ i, M.payment b i = (groves M.outcome h).payment b i := by
  obtain ⟨h, hh, hpay⟩ :=
    (isDSICOn_iff_exists_payment_shift_of_isPreconnected (f := M.outcome)
      (p := (groves M.outcome (fun _ _ => 0)).payment) (p' := M.payment)
      (groves_isDSICOn hf fun _ _ _ _ _ => rfl) hV).1 hM
  refine ⟨h, hh, fun b hb i => ?_⟩
  have := hpay b hb i
  simp only [groves, zero_sub] at this ⊢
  linarith

/-! ### 2. Bilateral trade DSIC budget deficit (Nisan 2007, §9.3.5.3 & §9.5.5 Cor. (ii)) -/

/-- Bilateral trade valuation domains on `[v_l, v_h]` ([Nisan2007], §9.3.5.3, p. 220): agent `0`
(the buyer) has valuation `twoOutcomeVal v_b` (`v_b` on `true` / trade, `0` on `false` / no-trade)
with `v_b ∈ [v_l, v_h]`, and agent `1` (the seller) has valuation `twoOutcomeVal (-v_s)` (`-v_s` on
trade, `0` on no-trade) with `v_s ∈ [v_l, v_h]`. -/
@[expose] def bilateralTradeDomains (v_l v_h : ℝ) : Fin 2 → Set (Bool → ℝ) :=
  ![twoOutcomeVal '' Icc v_l v_h, (fun s => twoOutcomeVal (-s)) '' Icc v_l v_h]

private theorem convex_image_twoOutcomeVal_mul {s : Set ℝ} (hs : Convex ℝ s) (c : ℝ) :
    Convex ℝ ((fun x => twoOutcomeVal (c * x)) '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a * x + b * y, hs hx hy ha hb hab, ?_⟩
  ext ω
  cases ω <;> simp only [twoOutcomeVal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ↓reduceIte, Bool.false_eq_true] <;> ring

/-- Both buyer and seller valuation domains in `bilateralTradeDomains v_l v_h` are convex. -/
theorem bilateralTradeDomains_convex (v_l v_h : ℝ) (i : Fin 2) :
    Convex ℝ (bilateralTradeDomains v_l v_h i) := by
  match i with
  | 0 => simpa only [bilateralTradeDomains, Matrix.cons_val_zero, one_mul] using
      convex_image_twoOutcomeVal_mul (convex_Icc v_l v_h) 1
  | 1 => simpa only [bilateralTradeDomains, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_one_mul] using convex_image_twoOutcomeVal_mul (convex_Icc v_l v_h) (-1)

private theorem bilateralTrade_profile_mem {v_l v_h v_b v_s : ℝ}
    (hb : v_b ∈ Icc v_l v_h) (hs : v_s ∈ Icc v_l v_h) :
    ∀ j : Fin 2, (![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] : Fin 2 → Bool → ℝ) j ∈
      bilateralTradeDomains v_l v_h j :=
  Fin.forall_fin_two.2 ⟨⟨v_b, hb, rfl⟩, ⟨v_s, hs, rfl⟩⟩

private theorem bilateralTrade_outcome_true {v_l v_h v_b v_s : ℝ}
    {f : (Fin 2 → Bool → ℝ) → Bool}
    (hf : IsWelfareMaximizingOn f (bilateralTradeDomains v_l v_h))
    (hb : v_b ∈ Icc v_l v_h) (hs : v_s ∈ Icc v_l v_h) (hlt : v_s < v_b) :
    f ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] = true := by
  have hmax := hf ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] (bilateralTrade_profile_mem hb hs) true
  cases hout : f ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)]
  · simp only [hout, welfare, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoOutcomeVal, ↓reduceIte, Bool.false_eq_true] at hmax
    linarith
  · rfl

private theorem bilateralTrade_outcome_false {v_l v_h v_b v_s : ℝ}
    {f : (Fin 2 → Bool → ℝ) → Bool}
    (hf : IsWelfareMaximizingOn f (bilateralTradeDomains v_l v_h))
    (hb : v_b ∈ Icc v_l v_h) (hs : v_s ∈ Icc v_l v_h) (hlt : v_b < v_s) :
    f ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] = false := by
  have hmax :=
    hf ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] (bilateralTrade_profile_mem hb hs) false
  cases hout : f ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)]
  · rfl
  · simp only [hout, welfare, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoOutcomeVal, ↓reduceIte, Bool.false_eq_true] at hmax
    linarith

private theorem bilateralTrade_groves_eval {v_l v_h v_b v_s : ℝ}
    {M : Mechanism (Fin 2) Bool}
    (hM : M.IsDSICOn (bilateralTradeDomains v_l v_h))
    (hf : IsWelfareMaximizingOn M.outcome (bilateralTradeDomains v_l v_h))
    (hb : v_b ∈ Icc v_l v_h) (hs : v_s ∈ Icc v_l v_h) (hlt : v_s < v_b) :
    ∃ h₀ h₁ : ℝ,
      M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] = true ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 0 = h₀ + v_s ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 1 = h₁ - v_b ∧
      M.payment ![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] 0 =
        h₀ + (if M.outcome ![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] then v_s else 0) ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] 1 =
        h₁ - (if M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] then v_b else 0) := by
  obtain ⟨h, hh, hpay⟩ := exists_groves_of_convex hM hf (bilateralTradeDomains_convex v_l v_h)
  let prof : Fin 2 → Bool → ℝ := ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)]
  have hvl : v_l ∈ Icc v_l v_h := ⟨le_rfl, hb.1.trans hb.2⟩
  have hvh : v_h ∈ Icc v_l v_h := ⟨hb.1.trans hb.2, le_rfl⟩
  have hprofL : (![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] : Fin 2 → Bool → ℝ) =
      Function.update prof 0 (twoOutcomeVal v_l) := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hprofH : (![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] : Fin 2 → Bool → ℝ) =
      Function.update prof 1 (twoOutcomeVal (-v_h)) := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hh0 : h 0 ![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] = h 0 prof :=
    hprofL ▸ hh 0 prof (twoOutcomeVal v_l)
  have hh1 : h 1 ![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] = h 1 prof :=
    hprofH ▸ hh 1 prof (twoOutcomeVal (-v_h))
  have hout := bilateralTrade_outcome_true hf hb hs hlt
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hp0 := hpay prof (bilateralTrade_profile_mem hb hs) 0
  have hp1 := hpay prof (bilateralTrade_profile_mem hb hs) 1
  have hpL := hpay _ (bilateralTrade_profile_mem hvl hs) 0
  have hpH := hpay _ (bilateralTrade_profile_mem hb hvh) 1
  simp only [groves, he0, he1, Finset.sum_singleton, prof, hout, hh0, hh1, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoOutcomeVal, ↓reduceIte, sub_neg_eq_add] at hp0 hp1 hpL hpH
  refine ⟨h 0 prof, h 1 prof, hout, hp0, hp1, ?_, ?_⟩
  · cases hL : M.outcome ![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] <;>
      simp only [hL, ↓reduceIte, Bool.false_eq_true, sub_zero, add_zero,
        sub_neg_eq_add] at hpL ⊢ <;>
      exact hpL
  · cases hH : M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] <;>
      simp only [hH, ↓reduceIte, Bool.false_eq_true, sub_zero] at hpH ⊢ <;>
      exact hpH

/-- **Bilateral trade uniqueness under zero no-trade payments** ([Nisan2007], §9.3.5.3 and §9.5.5
Corollary (ii), first sentence, pp. 220–221, 231): any DSIC, welfare-maximizing bilateral trade
mechanism on `[v_l, v_h]` that makes zero payments on no-trade charges the buyer `v_s` and pays the
seller `v_b` whenever `v_l < v_s < v_b < v_h`, so the mechanism strictly subsidizes trade
(`∑ i, pᵢ = v_s - v_b < 0`). -/
theorem bilateralTrade_payments_of_zero_noTrade {v_l v_h v_b v_s : ℝ}
    {M : Mechanism (Fin 2) Bool}
    (hM : M.IsDSICOn (bilateralTradeDomains v_l v_h))
    (hf : IsWelfareMaximizingOn M.outcome (bilateralTradeDomains v_l v_h))
    (hzero : ∀ b, (∀ j, b j ∈ bilateralTradeDomains v_l v_h j) →
      M.outcome b = false → ∀ i, M.payment b i = 0)
    (hls : v_l < v_s) (hsb : v_s < v_b) (hbh : v_b < v_h) :
    M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] = true ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 0 = v_s ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 1 = -v_b ∧
      ∑ i : Fin 2, M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] i = v_s - v_b := by
  have hb : v_b ∈ Icc v_l v_h := ⟨(hls.trans hsb).le, hbh.le⟩
  have hs : v_s ∈ Icc v_l v_h := ⟨hls.le, (hsb.trans hbh).le⟩
  have hvl : v_l ∈ Icc v_l v_h := ⟨le_rfl, (hls.trans (hsb.trans hbh)).le⟩
  have hvh : v_h ∈ Icc v_l v_h := ⟨(hls.trans (hsb.trans hbh)).le, le_rfl⟩
  obtain ⟨h₀, h₁, hout, hp0, hp1, hpL, hpH⟩ := bilateralTrade_groves_eval hM hf hb hs hsb
  have houtL := bilateralTrade_outcome_false hf hvl hs hls
  have houtH := bilateralTrade_outcome_false hf hb hvh hbh
  rw [houtL, hzero _ (bilateralTrade_profile_mem hvl hs) houtL 0] at hpL
  rw [houtH, hzero _ (bilateralTrade_profile_mem hb hvh) houtH 1] at hpH
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at hpL hpH
  refine ⟨hout, by linarith, by linarith, ?_⟩
  rw [Fin.sum_univ_two]
  linarith

/-- **Bilateral trade DSIC budget deficit under ex-post IR** ([Nisan2007], §9.5.5 Corollary (ii),
second sentence, p. 231): every DSIC, welfare-maximizing, ex-post individually rational bilateral
trade mechanism on `[v_l, v_h]` satisfies `p_buyer ≤ v_s`, `p_seller ≤ -v_b`, and strict deficit
`∑ i, pᵢ ≤ v_s - v_b < 0` on every profitable trade `v_l ≤ v_s < v_b ≤ v_h`. -/
theorem bilateralTrade_budget_deficit_of_isIROn {v_l v_h v_b v_s : ℝ}
    {M : Mechanism (Fin 2) Bool}
    (hM : M.IsDSICOn (bilateralTradeDomains v_l v_h))
    (hf : IsWelfareMaximizingOn M.outcome (bilateralTradeDomains v_l v_h))
    (hIR : M.IsIROn (bilateralTradeDomains v_l v_h))
    (hb : v_b ∈ Icc v_l v_h) (hs : v_s ∈ Icc v_l v_h) (hsb : v_s < v_b) :
    M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] = true ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 0 ≤ v_s ∧
      M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] 1 ≤ -v_b ∧
      ∑ i : Fin 2, M.payment ![twoOutcomeVal v_b, twoOutcomeVal (-v_s)] i ≤ v_s - v_b := by
  have hvl : v_l ∈ Icc v_l v_h := ⟨le_rfl, hb.1.trans hb.2⟩
  have hvh : v_h ∈ Icc v_l v_h := ⟨hb.1.trans hb.2, le_rfl⟩
  obtain ⟨h₀, h₁, hout, hp0, hp1, hpL, hpH⟩ := bilateralTrade_groves_eval hM hf hb hs hsb
  have hirL := hIR 0 ![twoOutcomeVal v_l, twoOutcomeVal (-v_s)] (bilateralTrade_profile_mem hvl hs)
  have hirH := hIR 1 ![twoOutcomeVal v_b, twoOutcomeVal (-v_h)] (bilateralTrade_profile_mem hb hvh)
  simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one, twoOutcomeVal] at hirL hirH
  have hh0 : h₀ ≤ 0 := by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · cases hL : M.outcome ![twoOutcomeVal v_l, twoOutcomeVal (-v_l)] <;>
        simp only [hL, ↓reduceIte, Bool.false_eq_true, add_zero] at hpL hirL <;> linarith
    · rw [bilateralTrade_outcome_false hf hvl hs hlt] at hpL hirL
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpL hirL
      linarith
  have hh1 : h₁ ≤ 0 := by
    rcases eq_or_lt_of_le hb.2 with rfl | hlt
    · cases hH : M.outcome ![twoOutcomeVal v_b, twoOutcomeVal (-v_b)] <;>
        simp only [hH, ↓reduceIte, Bool.false_eq_true, sub_zero] at hpH hirH <;> linarith
    · rw [bilateralTrade_outcome_false hf hb hvh hlt] at hpH hirH
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hpH hirH
      linarith
  refine ⟨hout, by linarith, by linarith, ?_⟩
  rw [Fin.sum_univ_two]
  linarith

/-- **Impossibility of budget-balanced DSIC bilateral trade** ([Nisan2007], §9.5.5 Corollary (ii),
p. 231): whenever `v_l < v_h`, no DSIC, welfare-maximizing, ex-post IR mechanism on
`bilateralTradeDomains v_l v_h` achieves nonnegative total payments on all profiles. -/
theorem not_bilateralTrade_budgetBalanced_of_isIROn {v_l v_h : ℝ} (hlh : v_l < v_h)
    {M : Mechanism (Fin 2) Bool}
    (hM : M.IsDSICOn (bilateralTradeDomains v_l v_h))
    (hf : IsWelfareMaximizingOn M.outcome (bilateralTradeDomains v_l v_h))
    (hIR : M.IsIROn (bilateralTradeDomains v_l v_h)) :
    ¬ ∀ b, (∀ j, b j ∈ bilateralTradeDomains v_l v_h j) → 0 ≤ ∑ i : Fin 2, M.payment b i := by
  intro hbb
  linarith [(bilateralTrade_budget_deficit_of_isIROn hM hf hIR
      ⟨hlh.le, le_rfl⟩ ⟨le_rfl, hlh.le⟩ hlh).2.2.2,
    hbb _ (bilateralTrade_profile_mem ⟨hlh.le, le_rfl⟩ ⟨le_rfl, hlh.le⟩)]

/-! ### 3. Public project DSIC budget deficit (Nisan 2007, §9.3.5.5 & §9.5.5 Cor. (iii)) -/

/-- Nonnegative citizen valuation domains for the public project problem ([Nisan2007], §9.3.5.5,
p. 221): each citizen `i` values building (`true`) at some `vᵢ ≥ 0` and not building (`false`) at
`0`. -/
@[expose] def publicProjectDomains (ι : Type*) : ι → Set (Bool → ℝ) :=
  fun _ => twoOutcomeVal '' Ici (0 : ℝ)

theorem publicProjectDomains_convex (i : ι) : Convex ℝ (publicProjectDomains ι i) := by
  simpa only [publicProjectDomains, one_mul] using
    convex_image_twoOutcomeVal_mul (convex_Ici (0 : ℝ)) 1

theorem zero_mem_publicProjectDomains (i : ι) : (0 : Bool → ℝ) ∈ publicProjectDomains ι i :=
  ⟨0, le_rfl, by ext ω; cases ω <;> simp [twoOutcomeVal]⟩

/-- Social efficiency for a public project of commonly known cost `C` ([Nisan2007], §9.3.5.5,
p. 221): on every profile `b` in `V`, `f b` maximizes net social surplus
`(∑ i, b i ω) - (if ω then C else 0)` over `ω : Bool` (equivalently, builds whenever `∑ i, vᵢ > C`
and does not build whenever `∑ i, vᵢ < C`). -/
@[expose] def IsPublicProjectEfficient [Fintype ι] (C : ℝ) (f : (ι → Bool → ℝ) → Bool)
    (V : ι → Set (Bool → ℝ)) : Prop :=
  ∀ b, (∀ i, b i ∈ V i) → ∀ ω : Bool,
    (∑ i, b i ω) - (if ω then C else 0) ≤ (∑ i, b i (f b)) - (if f b then C else 0)

/-- The **Clarke-pivot VCG mechanism for a public project** of cost `C` ([Nisan2007], §9.3.5.5,
p. 221): with `S₋ᵢ = ∑ j ≠ i, b j true`, citizen `i` pays `max (C - S₋ᵢ) 0` when the project is
built (`f b = true`) and `max (S₋ᵢ - C) 0` when it is not built (`f b = false`). -/
@[expose] noncomputable def publicProjectVCG [Fintype ι] [DecidableEq ι]
    (C : ℝ) (f : (ι → Bool → ℝ) → Bool) : Mechanism ι Bool where
  outcome := f
  payment b i :=
    if f b then max (C - ∑ j ∈ Finset.univ.erase i, b j true) 0
    else max ((∑ j ∈ Finset.univ.erase i, b j true) - C) 0

private theorem publicProject_pay_step {C S v : ℝ} {o₁ o₂ : Bool}
    (hopt : (if o₁ then v + S - C else 0) ≤ (if o₂ then v + S - C else 0)) :
    (if o₁ then v else 0) - (if o₁ then max (C - S) 0 else max (S - C) 0) ≤
      (if o₂ then v else 0) - (if o₂ then max (C - S) 0 else max (S - C) 0) := by
  cases o₁ <;> cases o₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, max_def] at hopt ⊢ <;>
    split_ifs <;> linarith

/-- The public-project VCG mechanism is DSIC on any domain where `b j false = 0` for all `j`
(in particular on `publicProjectDomains ι`). -/
theorem publicProjectVCG_isDSICOn [Fintype ι] [DecidableEq ι] {C : ℝ}
    {f : (ι → Bool → ℝ) → Bool} {V : ι → Set (Bool → ℝ)}
    (hfalse : ∀ j, ∀ v ∈ V j, v false = 0) (hf : IsPublicProjectEfficient C f V) :
    (publicProjectVCG C f).IsDSICOn V := by
  intro i b v hb hv
  have hb' := update_mem_domain hb hv
  have hsum := Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ)
    (fun _ (r : Bool → ℝ) => r true) b v
  have hsum_false : ∑ j, Function.update b i v j false = 0 :=
    Finset.sum_eq_zero fun j _ => hfalse j _ (hb' j)
  have hsplit : ∑ j, Function.update b i v j true =
      v true + ∑ j ∈ Finset.univ.erase i, b j true := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hsum]
  have hopt := hf (Function.update b i v) hb' (f b)
  have hv_eq (o : Bool) : v o = if o then v true else 0 := by cases o <;> simp [hfalse i v hv]
  simp only [utility, publicProjectVCG, hsum]
  rw [hv_eq (f b), hv_eq (f (Function.update b i v))]
  refine publicProject_pay_step ?_
  cases h1 : f b <;> cases h2 : f (Function.update b i v) <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hsum_false, sub_zero, hsplit] at hopt ⊢ <;>
    exact hopt

/-- The public-project VCG mechanism makes no positive transfers. -/
theorem publicProjectVCG_noPositiveTransfersOn [Fintype ι] [DecidableEq ι]
    (C : ℝ) (f : (ι → Bool → ℝ) → Bool) (V : ι → Set (Bool → ℝ)) :
    (publicProjectVCG C f).NoPositiveTransfersOn V := fun i b _ => by
  simp only [publicProjectVCG]
  split_ifs <;> exact le_max_right _ _

/-- The public-project VCG mechanism is ex-post individually rational on
`publicProjectDomains ι`. -/
theorem publicProjectVCG_isIROn [Fintype ι] [DecidableEq ι] {C : ℝ}
    {f : (ι → Bool → ℝ) → Bool} (hf : IsPublicProjectEfficient C f (publicProjectDomains ι)) :
    (publicProjectVCG C f).IsIROn (publicProjectDomains ι) := by
  intro i b hb
  obtain ⟨vi, hvi, hbi⟩ := hb i
  have hvi0 : 0 ≤ vi := Set.mem_Ici.1 hvi
  have hsum_false : ∑ j, b j false = 0 := Finset.sum_eq_zero fun j _ => by
    obtain ⟨_, _, hbj⟩ := hb j; rw [← hbj]; rfl
  have hsplit : ∑ j, b j true = b i true + ∑ j ∈ Finset.univ.erase i, b j true :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hopt := hf b hb (!f b)
  simp only [utility, publicProjectVCG, ← hbi, twoOutcomeVal] at hopt ⊢
  cases h : f b <;>
    simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsum_false,
      sub_zero, hsplit, ← hbi, twoOutcomeVal, max_def] at hopt ⊢ <;>
    split_ifs <;> linarith

/-- A citizen with value `0` pays `0` under `publicProjectVCG` on `publicProjectDomains ι`
(including at exact ties `∑_{j ≠ i} v_j = C`). -/
theorem publicProjectVCG_payment_zero [Fintype ι] [DecidableEq ι] {C : ℝ}
    {f : (ι → Bool → ℝ) → Bool} (hf : IsPublicProjectEfficient C f (publicProjectDomains ι))
    {b : ι → Bool → ℝ} (hb : ∀ j, b j ∈ publicProjectDomains ι j) (i : ι) :
    (publicProjectVCG C f).payment (Function.update b i 0) i = 0 := by
  have hb0 := update_mem_domain hb (zero_mem_publicProjectDomains i)
  have hsum := Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ)
    (fun _ (r : Bool → ℝ) => r true) b 0
  have hsum_false : ∑ j, Function.update b i 0 j false = 0 := Finset.sum_eq_zero fun j _ => by
    obtain ⟨_, _, hbj⟩ := hb0 j; rw [← hbj]; rfl
  have hsplit : ∑ j, Function.update b i 0 j true = ∑ j ∈ Finset.univ.erase i, b j true := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, Pi.zero_apply,
      zero_add, hsum]
  have hopt := hf _ hb0 (!f (Function.update b i 0))
  simp only [publicProjectVCG, hsum]
  cases h : f (Function.update b i 0) <;>
    simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsum_false,
      sub_zero, hsplit] at hopt ⊢ <;>
    exact max_eq_right (by linarith)

private theorem publicProjectVCG_sum_eq_pivotal [Fintype ι] [DecidableEq ι] {C : ℝ}
    {f : (ι → Bool → ℝ) → Bool} {b : ι → Bool → ℝ} (hf_true : f b = true) :
    ∑ i, (publicProjectVCG C f).payment b i =
      ∑ i ∈ Finset.univ.filter (fun i => ∑ j ∈ Finset.univ.erase i, b j true < C),
        (C - ((∑ j, b j true) - b i true)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => ∑ j ∈ Finset.univ.erase i, b j true < C)]
  have hrest : ∑ i ∈ Finset.univ.filter
      (fun i => ¬ ∑ j ∈ Finset.univ.erase i, b j true < C),
      (publicProjectVCG C f).payment b i = 0 := Finset.sum_eq_zero fun i hi => by
    have hge := not_lt.1 (Finset.mem_filter.1 hi).2
    simp only [publicProjectVCG, hf_true, ↓reduceIte]
    exact max_eq_right (by linarith)
  rw [hrest, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt := (Finset.mem_filter.1 hi).2
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hlt
  simp only [publicProjectVCG, hf_true, ↓reduceIte, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact max_eq_left (by linarith)

private theorem sum_pivotal_le_linear [Fintype ι] {C : ℝ} {b : ι → Bool → ℝ}
    (hb : ∀ j, 0 ≤ b j true) (P : Finset ι) :
    ∑ i ∈ P, (C - ((∑ j, b j true) - b i true)) ≤
      (P.card : ℝ) * (C - ∑ j, b j true) + ∑ j, b j true := by
  have hexpand : ∑ i ∈ P, (C - ((∑ j, b j true) - b i true)) =
      (P.card : ℝ) * (C - ∑ j, b j true) + ∑ i ∈ P, b i true := by
    rw [show ∑ i ∈ P, (C - ((∑ j, b j true) - b i true)) = ∑ i ∈ P, ((C - ∑ j, b j true) + b i true)
        from Finset.sum_congr rfl fun _ _ => by ring,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hexpand]
  exact add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg hb)

/-- **Upper bound on public-project VCG revenue** ([Nisan2007], §9.3.5.5, p. 221): on any
nonnegative profile where the project is efficient (`C ≤ ∑ i, vᵢ`), total Clarke-pivot
VCG payments never exceed `C`. -/
theorem publicProjectVCG_sum_payment_le [Fintype ι] [DecidableEq ι] {C : ℝ} (hC : 0 ≤ C)
    {f : (ι → Bool → ℝ) → Bool} {b : ι → Bool → ℝ}
    (hb : ∀ j, 0 ≤ b j true) (hf_true : f b = true) (hge : C ≤ ∑ i, b i true) :
    ∑ i, (publicProjectVCG C f).payment b i ≤ C := by
  classical
  rw [publicProjectVCG_sum_eq_pivotal hf_true]
  set P : Finset ι := Finset.univ.filter fun i => ∑ j ∈ Finset.univ.erase i, b j true < C
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]; exact hC
  · have hlin := sum_pivotal_le_linear (C := C) hb P
    cast_nlinarith [hpos]

/-- **Strict deficit of public-project VCG revenue** ([Nisan2007], §9.3.5.5, p. 221, sharpened with
the exact boundary condition): on any nonnegative profile with `0 < C < ∑ i, vᵢ` in which at least
two citizens have strictly positive valuation, total Clarke-pivot VCG payments are strictly less
than `C`. (When only a single citizen `i₀` has `v_{i₀} > C` and all other `v_j = 0`, equality
`∑ i, pᵢ = C` holds.) -/
theorem publicProjectVCG_sum_payment_lt [Fintype ι] [DecidableEq ι] {C : ℝ} (hC : 0 < C)
    {f : (ι → Bool → ℝ) → Bool} {b : ι → Bool → ℝ}
    (hb : ∀ j, 0 ≤ b j true) (hf_true : f b = true) (hgt : C < ∑ i, b i true)
    (htwo : ∃ i j : ι, i ≠ j ∧ 0 < b i true ∧ 0 < b j true) :
    ∑ i, (publicProjectVCG C f).payment b i < C := by
  classical
  rw [publicProjectVCG_sum_eq_pivotal hf_true]
  set P : Finset ι := Finset.univ.filter fun i => ∑ j ∈ Finset.univ.erase i, b j true < C
  by_cases h0 : P.card = 0
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]; exact hC
  · by_cases h1 : P.card = 1
    · obtain ⟨i₀, hP1⟩ := Finset.card_eq_one.1 h1
      rw [hP1, Finset.sum_singleton]
      obtain ⟨i, j, hij, hi, hj⟩ := htwo
      obtain ⟨k, hki₀, hkpos⟩ : ∃ k, k ≠ i₀ ∧ 0 < b k true :=
        if hki : i = i₀ then ⟨j, hki ▸ hij.symm, hj⟩ else ⟨i, hki, hi⟩
      have hle := Finset.single_le_sum (fun r _ => hb r)
        (Finset.mem_erase.2 ⟨hki₀, Finset.mem_univ k⟩)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀)] at hle
      linarith
    · have hlin := sum_pivotal_le_linear (C := C) hb P
      cast_nlinarith [show 2 ≤ P.card by omega]

private theorem publicProject_payment_sub_vcg [Fintype ι] [DecidableEq ι] {C : ℝ}
    {M : Mechanism ι Bool}
    (hM : M.IsDSICOn (publicProjectDomains ι))
    (hf : IsPublicProjectEfficient C M.outcome (publicProjectDomains ι))
    {b : ι → Bool → ℝ} (hb : ∀ j, b j ∈ publicProjectDomains ι j) (i : ι) :
    M.payment b i - (publicProjectVCG C M.outcome).payment b i =
      M.payment (Function.update b i 0) i := by
  have hsub := payment_sub_eq_of_convex (M₁ := M) (M₂ := publicProjectVCG C M.outcome) rfl hM
    (publicProjectVCG_isDSICOn (fun _ _ ⟨_, _, hx⟩ => by rw [← hx]; rfl) hf)
    (publicProjectDomains_convex i) hb (zero_mem_publicProjectDomains i) (hb i)
  rwa [Function.update_eq_self, publicProjectVCG_payment_zero hf hb i, sub_zero] at hsub

/-- **Public-project payment uniqueness when zero-value citizens pay `0`** ([Nisan2007], §9.5.5
Corollary (iii), p. 231): every DSIC, efficient public-project mechanism on `publicProjectDomains ι`
in which zero-value citizens pay `0` has payments identically equal to `publicProjectVCG`. -/
theorem publicProject_payment_eq_vcg_of_zero_pay [Fintype ι] [DecidableEq ι] {C : ℝ}
    {M : Mechanism ι Bool}
    (hM : M.IsDSICOn (publicProjectDomains ι))
    (hf : IsPublicProjectEfficient C M.outcome (publicProjectDomains ι))
    (hzero : ∀ (i : ι) (b : ι → Bool → ℝ), (∀ j, b j ∈ publicProjectDomains ι j) →
      M.payment (Function.update b i 0) i = 0)
    {b : ι → Bool → ℝ} (hb : ∀ j, b j ∈ publicProjectDomains ι j) (i : ι) :
    M.payment b i = (publicProjectVCG C M.outcome).payment b i := by
  linarith [publicProject_payment_sub_vcg hM hf hb i, hzero i b hb]

/-- **Public-project payment upper bound under ex-post IR** ([Nisan2007], §9.5.5 Corollary (iii),
p. 231): every DSIC, efficient, ex-post IR public-project mechanism on `publicProjectDomains ι`
charges every citizen at most its Clarke-pivot VCG payment. -/
theorem publicProject_payment_le_vcg_of_isIROn [Fintype ι] [DecidableEq ι] {C : ℝ}
    {M : Mechanism ι Bool}
    (hM : M.IsDSICOn (publicProjectDomains ι))
    (hf : IsPublicProjectEfficient C M.outcome (publicProjectDomains ι))
    (hIR : M.IsIROn (publicProjectDomains ι))
    {b : ι → Bool → ℝ} (hb : ∀ j, b j ∈ publicProjectDomains ι j) (i : ι) :
    M.payment b i ≤ (publicProjectVCG C M.outcome).payment b i := by
  have hir0 :=
    hIR i (Function.update b i 0) (update_mem_domain hb (zero_mem_publicProjectDomains i))
  simp only [utility, Function.update_self, Pi.zero_apply, zero_sub, neg_nonneg] at hir0
  linarith [publicProject_payment_sub_vcg hM hf hb i]

/-- **Public-project DSIC budget-deficit impossibility** ([Nisan2007], §9.5.5 Corollary (iii),
p. 231): when `2 ≤ Fintype.card ι` and `0 < C`, no DSIC, socially efficient, ex-post IR public
project mechanism on `publicProjectDomains ι` can recover the cost `C` on all built profiles. -/
theorem not_publicProject_costRecovery_of_isIROn [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {M : Mechanism ι Bool}
    (hM : M.IsDSICOn (publicProjectDomains ι))
    (hf : IsPublicProjectEfficient C M.outcome (publicProjectDomains ι))
    (hIR : M.IsIROn (publicProjectDomains ι)) :
    ¬ ∀ b, (∀ j, b j ∈ publicProjectDomains ι j) → M.outcome b = true →
        C ≤ ∑ i, M.payment b i := by
  intro hrec
  let b : ι → Bool → ℝ := fun _ => twoOutcomeVal C
  have hb : ∀ j, b j ∈ publicProjectDomains ι j := fun _ => ⟨C, hC.le, rfl⟩
  have hsum_gt : C < ∑ i : ι, b i true := by
    simp only [b, twoOutcomeVal, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    cast_nlinarith only [hcard, hC]
  have hout : M.outcome b = true := by
    have hopt := hf b hb true
    cases h : M.outcome b
    · have hfalse : ∑ i : ι, b i false = 0 := by simp [b, twoOutcomeVal]
      simp only [h, Bool.false_eq_true, ↓reduceIte, hfalse, sub_zero] at hopt
      linarith
    · rfl
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
  have hle_vcg : ∑ i, M.payment b i ≤ ∑ i, (publicProjectVCG C M.outcome).payment b i :=
    Finset.sum_le_sum fun k _ => publicProject_payment_le_vcg_of_isIROn hM hf hIR hb k
  have hlt_C := publicProjectVCG_sum_payment_lt hC (fun _ => by simp [b, twoOutcomeVal, hC.le]) hout
    hsum_gt ⟨i, j, hij, by simp [b, twoOutcomeVal, hC], by simp [b, twoOutcomeVal, hC]⟩
  linarith [hrec b hb hout]

end Mechanism

/-! ### 4. Multi-parameter convex-domain Bayesian Revenue Equivalence (Nisan 2007, Theorem 9.46) -/

namespace BayesianMechanism

variable {ι Ω : Type*} {T X₁ X₂ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, MeasurableSpace (T i)]

/-- **Direct multi-parameter convex-domain Revenue Equivalence (measure-theoretic interim form)**
([Nisan2007], Theorem 9.46, §9.6.3, pp. 236–237): for arbitrary prior measures (without assuming
`IsProbabilityMeasure` or guarded `IsTruthful`), if two direct `BayesianMechanism`s `D₁, D₂` share
the same priors, valuations, and outcome rule, satisfy `InterimTruthful` with integrable interim
utilities and interim payments, and player `i`'s valuation space
`Set.range (D₁.valuation i) ⊆ (Ω → ℝ)` is convex, then
`D₁.interimPayment (fun _ => id) i t − D₂.interimPayment (fun _ => id) i t` is independent of
`t : T i`.

Unlike the proof sketch on p. 237 of [Nisan2007], no differentiability of interim outcome
probabilities (Assumption 2) and no finiteness of `Ω` are needed: restricting to the convex segment
connecting `v₀` and `v₁` reduces directly to `SingleParameter.IsTruthfulOn.payment_eq`. -/
theorem interimPayment_sub_eq_of_interimTruthful {D₁ D₂ : BayesianMechanism ι T T Ω}
    (hprior : D₁.prior = D₂.prior) (hval : D₁.valuation = D₂.valuation)
    (hout : D₁.outcome = D₂.outcome)
    (hintU₁ : D₁.toBayesianGame.HasIntegrableUtility (fun _ => id))
    (hintP₁ : D₁.HasIntegrableInterimPayment (fun _ => id))
    (hT₁ : D₁.InterimTruthful)
    (hintU₂ : D₂.toBayesianGame.HasIntegrableUtility (fun _ => id))
    (hintP₂ : D₂.HasIntegrableInterimPayment (fun _ => id))
    (hT₂ : D₂.InterimTruthful)
    {i : ι} (hconv : Convex ℝ (Set.range (D₁.valuation i))) (t₀ t₁ : T i) :
    D₁.interimPayment (fun _ => id) i t₁ - D₂.interimPayment (fun _ => id) i t₁ =
      D₁.interimPayment (fun _ => id) i t₀ - D₂.interimPayment (fun _ => id) i t₀ := by
  classical
  set v₀ : Ω → ℝ := D₁.valuation i t₀
  set v₁ : Ω → ℝ := D₁.valuation i t₁
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, ∃ τ : T i, D₁.valuation i τ = (1 - r) • v₀ + r • v₁ :=
    fun r hr => hconv ⟨t₀, rfl⟩ ⟨t₁, rfl⟩ (sub_nonneg.2 hr.2) hr.1 (by ring)
  let γ : ℝ → T i := fun r =>
    if r = 0 then t₀
    else if r = 1 then t₁
    else if h : r ∈ Icc (0 : ℝ) 1 then (hseg r h).choose else t₀
  have hγ_val : ∀ r ∈ Icc (0 : ℝ) 1, D₁.valuation i (γ r) = (1 - r) • v₀ + r • v₁ := fun r hr => by
    dsimp only [γ]
    split_ifs with h0 h1
    · subst h0; simp only [v₀, sub_zero, one_smul, zero_smul, add_zero]
    · subst h1; simp only [v₁, sub_self, zero_smul, one_smul, zero_add]
    · exact (hseg r hr).choose_spec
  let A₀ : ℝ → ℝ := fun r =>
    ∫ t, v₀ (D₁.outcome (Function.update t i (γ r))) ∂Measure.pi D₁.prior
  let A₁ : ℝ → ℝ := fun r =>
    ∫ t, v₁ (D₁.outcome (Function.update t i (γ r))) ∂Measure.pi D₁.prior
  have hintV : ∀ (ti τ : T i),
      Integrable (fun t => D₁.valuation i ti (D₁.outcome (Function.update t i τ)))
        (Measure.pi D₁.prior) := fun ti τ => by
    have hU := hintU₁ i ti trivial τ
    have hP := hintP₁ i τ
    simp only [toBayesianGame_prior, id_eq] at hU hP
    exact (hU.add hP).congr (Filter.Eventually.of_forall fun t => by
      simp only [Pi.add_apply, toBayesianGame_utility, sub_add_cancel])
  have hval_split : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      ∫ t, D₁.valuation i (γ r) (D₁.outcome (Function.update t i (γ s))) ∂Measure.pi D₁.prior =
        A₀ s + r * (A₁ s - A₀ s) := fun r hr s => by
    simp_rw [hγ_val r hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hintV t₀ (γ s)).const_mul _) ((hintV t₁ (γ s)).const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hT_one : ∀ (D : BayesianMechanism ι T T Ω),
      D.prior = D₁.prior → D.valuation = D₁.valuation → D.outcome = D₁.outcome →
      D.toBayesianGame.HasIntegrableUtility (fun _ => id) →
      D.HasIntegrableInterimPayment (fun _ => id) → D.InterimTruthful →
      SingleParameter.IsTruthfulOn (fun s => A₁ s - A₀ s)
        (fun s => D.interimPayment (fun _ => id) i (γ s) - A₀ s) (Icc 0 1) := by
    intro D hpr hv ho hU hP hT r hr s _
    have hbic := (D.toBayesianGame.interimOptimal_iff (fun _ => id)).1 hT i (γ r) (γ s)
    simp only [id_eq] at hbic
    rw [D.interimUtility_eq_sub_interimPayment
        (by simpa only [toBayesianGame_prior] using hU i (γ r) trivial (γ s))
        (by simpa only [id_eq] using hP i (γ s)),
      D.interimUtility_eq_sub_interimPayment
        (by simpa only [toBayesianGame_prior] using hU i (γ r) trivial (γ r))
        (by simpa only [id_eq] using hP i (γ r))]
      at hbic
    simp only [hpr, hv, ho, id_eq] at hbic
    rw [hval_split r hr s, hval_split r hr r] at hbic
    linarith
  have h1 := (hT_one D₁ rfl rfl rfl hintU₁ hintP₁ hT₁).payment_eq (v := 1) ⟨zero_le_one, le_rfl⟩
  have h2 := (hT_one D₂ hprior.symm hval.symm hout.symm hintU₂ hintP₂ hT₂).payment_eq (v := 1)
    ⟨zero_le_one, le_rfl⟩
  simp only [show γ 0 = t₀ by simp [γ], show γ 1 = t₁ by simp [γ]] at h1 h2
  linarith

private theorem interimPayment_sub_eq_of_implementsInBayesNash
    {M₁ : BayesianMechanism ι T X₁ Ω} {M₂ : BayesianMechanism ι T X₂ Ω}
    {s₁ : ∀ i, T i → X₁ i} {s₂ : ∀ i, T i → X₂ i}
    (hprior : M₁.prior = M₂.prior) (hval : M₁.valuation = M₂.valuation)
    (hout : ∀ t : ∀ i, T i, M₁.outcome (fun j => s₁ j (t j)) = M₂.outcome (fun j => s₂ j (t j)))
    (hintU₁ : M₁.toBayesianGame.HasIntegrableUtility s₁)
    (hintP₁ : M₁.HasIntegrableInterimPayment s₁)
    (hs₁ : M₁.toBayesianGame.InterimOptimal s₁)
    (hintU₂ : M₂.toBayesianGame.HasIntegrableUtility s₂)
    (hintP₂ : M₂.HasIntegrableInterimPayment s₂)
    (hs₂ : M₂.toBayesianGame.InterimOptimal s₂)
    {i : ι} (hconv : Convex ℝ (Set.range (M₁.valuation i))) (t₀ t : T i) :
    M₁.interimPayment s₁ i (s₁ i t) - M₂.interimPayment s₂ i (s₂ i t) =
      M₁.interimPayment s₁ i (s₁ i t₀) - M₂.interimPayment s₂ i (s₂ i t₀) := by
  simpa only [revelation_interimPayment_eq] using
    interimPayment_sub_eq_of_interimTruthful (D₁ := M₁.revelation s₁) (D₂ := M₂.revelation s₂)
      (by simp only [revelation_prior, hprior])
      (by simp only [revelation_valuation, hval])
      (funext fun u => by
        simp only [revelation_toIndirectMechanism, IndirectMechanism.revelation_outcome]
        exact hout u)
      (revelation_hasIntegrableUtility hintU₁)
      ((revelation_hasIntegrableInterimPayment_iff M₁ s₁).2 hintP₁)
      (revelation_interimTruthful hs₁)
      (revelation_hasIntegrableUtility hintU₂)
      ((revelation_hasIntegrableInterimPayment_iff M₂ s₂).2 hintP₂)
      (revelation_interimTruthful hs₂)
      (by simpa only [revelation_valuation] using hconv) t₀ t

/-- **Theorem 9.46 (Multi-parameter Revenue Equivalence Principle — interim payment form)**
([Nisan2007], §9.6.3, pp. 236–237): for any two indirect Bayesian mechanisms `M₁, M₂` sharing
arbitrary prior measures (without assuming `IsProbabilityMeasure`) and valuations, with
`InterimOptimal` strategies `s₁, s₂` realizing the same social choice function, integrable interim
utilities (`HasIntegrableUtility`), and integrable interim payment slices
(`HasIntegrableInterimPayment`), if player `i`'s valuation space `Set.range (M₁.valuation i)` is
convex and the two mechanisms agree on player `i`'s raw interim payment integral at some reference
type `t₀ : T i`, then they have identical raw interim payment integrals for player `i` at every
type `t : T i` (and hence identical interim expected payments under probability priors). -/
theorem interimPayment_eq_of_implementsInBayesNash
    {M₁ : BayesianMechanism ι T X₁ Ω} {M₂ : BayesianMechanism ι T X₂ Ω}
    {s₁ : ∀ i, T i → X₁ i} {s₂ : ∀ i, T i → X₂ i}
    (hprior : M₁.prior = M₂.prior) (hval : M₁.valuation = M₂.valuation)
    (hout : ∀ t : ∀ i, T i, M₁.outcome (fun j => s₁ j (t j)) = M₂.outcome (fun j => s₂ j (t j)))
    (hintU₁ : M₁.toBayesianGame.HasIntegrableUtility s₁)
    (hintP₁ : M₁.HasIntegrableInterimPayment s₁)
    (hs₁ : M₁.toBayesianGame.InterimOptimal s₁)
    (hintU₂ : M₂.toBayesianGame.HasIntegrableUtility s₂)
    (hintP₂ : M₂.HasIntegrableInterimPayment s₂)
    (hs₂ : M₂.toBayesianGame.InterimOptimal s₂)
    {i : ι} (hconv : Convex ℝ (Set.range (M₁.valuation i)))
    {t₀ : T i} (hmatch : M₁.interimPayment s₁ i (s₁ i t₀) = M₂.interimPayment s₂ i (s₂ i t₀))
    (t : T i) :
    M₁.interimPayment s₁ i (s₁ i t) = M₂.interimPayment s₂ i (s₂ i t) := by
  linarith [interimPayment_sub_eq_of_implementsInBayesNash hprior hval hout hintU₁ hintP₁ hs₁
    hintU₂ hintP₂ hs₂ hconv t₀ t]

/-- **Theorem 9.46 (Multi-parameter Revenue Equivalence Principle — ex-ante player payment)**
([Nisan2007], §9.6.3, pp. 236–237): under independent probability priors
`[∀ i, IsProbabilityMeasure (M₁.prior i)]`, `InterimOptimal` strategies realizing the same social
choice function, integrable interim utilities and payment slices, and product-measure integrable
equilibrium payments against `Measure.pi M₁.prior` and `Measure.pi M₂.prior`, matching interim
expected payment at one type `t₀ : T i` on a convex valuation space forces identical ex-ante
expected payment from player `i`. -/
theorem integral_payment_eq_of_implementsInBayesNash
    {M₁ : BayesianMechanism ι T X₁ Ω} {M₂ : BayesianMechanism ι T X₂ Ω}
    [∀ i, IsProbabilityMeasure (M₁.prior i)]
    {s₁ : ∀ i, T i → X₁ i} {s₂ : ∀ i, T i → X₂ i}
    (hprior : M₁.prior = M₂.prior) (hval : M₁.valuation = M₂.valuation)
    (hout : ∀ t : ∀ i, T i, M₁.outcome (fun j => s₁ j (t j)) = M₂.outcome (fun j => s₂ j (t j)))
    (hintU₁ : M₁.toBayesianGame.HasIntegrableUtility s₁)
    (hintP₁ : M₁.HasIntegrableInterimPayment s₁)
    (hs₁ : M₁.toBayesianGame.InterimOptimal s₁)
    (hintU₂ : M₂.toBayesianGame.HasIntegrableUtility s₂)
    (hintP₂ : M₂.HasIntegrableInterimPayment s₂)
    (hs₂ : M₂.toBayesianGame.InterimOptimal s₂)
    {i : ι} (hconv : Convex ℝ (Set.range (M₁.valuation i)))
    {t₀ : T i} (hmatch : M₁.interimPayment s₁ i (s₁ i t₀) = M₂.interimPayment s₂ i (s₂ i t₀))
    (hp₁ : Integrable (fun t => M₁.payment (fun j => s₁ j (t j)) i) (Measure.pi M₁.prior))
    (hp₂ : Integrable (fun t => M₂.payment (fun j => s₂ j (t j)) i) (Measure.pi M₂.prior)) :
    ∫ t, M₁.payment (fun j => s₁ j (t j)) i ∂Measure.pi M₁.prior =
      ∫ t, M₂.payment (fun j => s₂ j (t j)) i ∂Measure.pi M₂.prior := by
  have : ∀ j, IsProbabilityMeasure (M₂.prior j) := fun j => hprior ▸ inferInstance
  rw [M₁.integral_payment_eq_integral_interimPayment s₁ i hp₁,
    M₂.integral_payment_eq_integral_interimPayment s₂ i hp₂, hprior]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ti =>
    interimPayment_eq_of_implementsInBayesNash hprior hval hout hintU₁ hintP₁ hs₁
      hintU₂ hintP₂ hs₂ hconv hmatch ti)

/-- **Theorem 9.46 (Multi-parameter Revenue Equivalence Principle — total expected revenue)**
([Nisan2007], §9.6.3, pp. 236–237): under independent probability priors
`[∀ i, IsProbabilityMeasure (M₁.prior i)]`, `InterimOptimal` strategies realizing the same social
choice function, integrable interim utilities and payment slices, and product-measure integrable
equilibrium payments for every player `i`, if every player has a convex valuation space and some
reference type `t₀ : T i` with matching interim expected payments, then the two implementations
generate the exact same expected total seller revenue. -/
theorem integral_sum_payment_eq_of_implementsInBayesNash
    {M₁ : BayesianMechanism ι T X₁ Ω} {M₂ : BayesianMechanism ι T X₂ Ω}
    [∀ i, IsProbabilityMeasure (M₁.prior i)]
    {s₁ : ∀ i, T i → X₁ i} {s₂ : ∀ i, T i → X₂ i}
    (hprior : M₁.prior = M₂.prior) (hval : M₁.valuation = M₂.valuation)
    (hout : ∀ t : ∀ i, T i, M₁.outcome (fun j => s₁ j (t j)) = M₂.outcome (fun j => s₂ j (t j)))
    (hintU₁ : M₁.toBayesianGame.HasIntegrableUtility s₁)
    (hintP₁ : M₁.HasIntegrableInterimPayment s₁)
    (hs₁ : M₁.toBayesianGame.InterimOptimal s₁)
    (hintU₂ : M₂.toBayesianGame.HasIntegrableUtility s₂)
    (hintP₂ : M₂.HasIntegrableInterimPayment s₂)
    (hs₂ : M₂.toBayesianGame.InterimOptimal s₂)
    (hconv : ∀ i, Convex ℝ (Set.range (M₁.valuation i)))
    (hmatch : ∀ i, ∃ t₀ : T i, M₁.interimPayment s₁ i (s₁ i t₀) = M₂.interimPayment s₂ i (s₂ i t₀))
    (hp₁ : ∀ i, Integrable (fun t => M₁.payment (fun j => s₁ j (t j)) i) (Measure.pi M₁.prior))
    (hp₂ : ∀ i, Integrable (fun t => M₂.payment (fun j => s₂ j (t j)) i) (Measure.pi M₂.prior)) :
    ∫ t, (∑ i, M₁.payment (fun j => s₁ j (t j)) i) ∂Measure.pi M₁.prior =
      ∫ t, (∑ i, M₂.payment (fun j => s₂ j (t j)) i) ∂Measure.pi M₂.prior := by
  rw [integral_finsetSum _ fun i _ => hp₁ i, integral_finsetSum _ fun i _ => hp₂ i]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨t₀, ht₀⟩ := hmatch i
  exact integral_payment_eq_of_implementsInBayesNash hprior hval hout hintU₁ hintP₁ hs₁
    hintU₂ hintP₂ hs₂ (hconv i) ht₀ (hp₁ i) (hp₂ i)

/-! ### 5. Bayesian public-project budget deficit corollary (Nisan 2007, §9.6.3, p. 237) -/

/-- Direct Bayesian wrapper around `Mechanism.publicProjectVCG C f` for citizen types `T i` with
nonnegative valuations `val i ti = twoOutcomeVal (θ i ti)` (`0 ≤ θ i ti`). -/
@[expose] noncomputable def publicProjectVCGBayesian (C : ℝ) (prior : ∀ i, Measure (T i))
    (θ : ∀ i, T i → ℝ) (f : (∀ i, T i) → Bool) : BayesianMechanism ι T T Bool where
  outcome := f
  payment t i :=
    if f t then max (C - ∑ j ∈ Finset.univ.erase i, θ j (t j)) 0
    else max ((∑ j ∈ Finset.univ.erase i, θ j (t j)) - C) 0
  prior := prior
  valuation i ti := Mechanism.twoOutcomeVal (θ i ti)

private theorem publicProjectVCGBayesian_interimTruthful {C : ℝ} {prior : ∀ i, Measure (T i)}
    {θ : ∀ i, T i → ℝ} {f : (∀ i, T i) → Bool}
    (heff : ∀ (t : ∀ i, T i) (ω : Bool),
      (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) ω) - (if ω then C else 0) ≤
        (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) (f t)) - (if f t then C else 0))
    (hintU : (publicProjectVCGBayesian C prior θ f).toBayesianGame.HasIntegrableUtility
      (fun _ => id)) :
    (publicProjectVCGBayesian C prior θ f).InterimTruthful := by
  refine BayesianGame.interimOptimal_of_isExPostNash (fun i t ti' => ?_)
    (fun i ti ti' => hintU i ti trivial ti')
  have hopt := heff t (f (Function.update t i ti'))
  have hsum := Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ) θ t ti'
  have hsplit := (Finset.add_sum_erase Finset.univ (fun j => θ j (t j)) (Finset.mem_univ i)).symm
  simp only [toBayesianGame_utility, publicProjectVCGBayesian, id_eq, hsum, Mechanism.twoOutcomeVal]
  refine Mechanism.publicProject_pay_step ?_
  cases h1 : f (Function.update t i ti') <;> cases h2 : f t <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Mechanism.twoOutcomeVal,
      Finset.sum_const_zero, sub_zero, hsplit] at hopt ⊢ <;>
    exact hopt

private theorem publicProjectVCGBayesian_payment_zero {C : ℝ} {prior : ∀ i, Measure (T i)}
    {θ : ∀ i, T i → ℝ} {f : (∀ i, T i) → Bool}
    (heff : ∀ (t : ∀ i, T i) (ω : Bool),
      (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) ω) - (if ω then C else 0) ≤
        (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) (f t)) - (if f t then C else 0))
    {i : ι} {t₀ : T i} (ht₀ : θ i t₀ = 0) (t : ∀ j, T j) :
    (publicProjectVCGBayesian C prior θ f).payment (Function.update t i t₀) i = 0 := by
  have hsum := Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ) θ t t₀
  have hsplit : ∑ j, θ j (Function.update t i t₀ j) = ∑ j ∈ Finset.univ.erase i, θ j (t j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, ht₀, zero_add, hsum]
  have hopt := heff (Function.update t i t₀) (!f (Function.update t i t₀))
  simp only [publicProjectVCGBayesian, hsum]
  cases h : f (Function.update t i t₀) <;>
    simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Mechanism.twoOutcomeVal, Finset.sum_const_zero, sub_zero, hsplit] at hopt ⊢ <;>
    exact max_eq_right (by linarith)

/-- **Bayesian public-project interim payment bound** ([Nisan2007], §9.6.3, p. 237): for any
Bayesian–Nash implementation `(M, s)` of a socially efficient public-project rule on convex
nonnegative valuation spaces containing a zero type `t₀` with `θ i t₀ = 0`, interim individual
rationality at `t₀` implies that every type `t : T i` has interim expected payment at most its
interim Clarke-pivot VCG payment. -/
theorem publicProject_interimPayment_le_vcg {C : ℝ} {θ : ∀ i, T i → ℝ}
    {M : BayesianMechanism ι T X₁ Bool} {s : ∀ i, T i → X₁ i}
    (hval : M.valuation = fun i ti => Mechanism.twoOutcomeVal (θ i ti))
    (heff : ∀ (t : ∀ i, T i) (ω : Bool),
      (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) ω) - (if ω then C else 0) ≤
        (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) (M.outcome fun j => s j (t j))) -
          (if M.outcome (fun j => s j (t j)) then C else 0))
    (hintU : M.toBayesianGame.HasIntegrableUtility s)
    (hintP : M.HasIntegrableInterimPayment s)
    (hs : M.toBayesianGame.InterimOptimal s)
    (hintU_vcg : (publicProjectVCGBayesian C M.prior θ
      (fun t => M.outcome fun j => s j (t j))).toBayesianGame.HasIntegrableUtility (fun _ => id))
    (hintP_vcg : (publicProjectVCGBayesian C M.prior θ
      (fun t => M.outcome fun j => s j (t j))).HasIntegrableInterimPayment (fun _ => id))
    {i : ι} (hconv : Convex ℝ (Set.range (M.valuation i)))
    {t₀ : T i} (ht₀ : θ i t₀ = 0) (hir₀ : 0 ≤ M.toBayesianGame.interimUtility s i t₀ (s i t₀))
    (t : T i) :
    M.interimPayment s i (s i t) ≤
      (publicProjectVCGBayesian C M.prior θ
        (fun u => M.outcome fun j => s j (u j))).interimPayment (fun _ => id) i t := by
  let VCG := publicProjectVCGBayesian C M.prior θ (fun u => M.outcome fun j => s j (u j))
  have hsub := interimPayment_sub_eq_of_implementsInBayesNash (M₁ := M) (M₂ := VCG)
    (s₁ := s) (s₂ := fun _ => id) rfl hval (fun _ => rfl) hintU hintP hs
    hintU_vcg hintP_vcg (publicProjectVCGBayesian_interimTruthful heff hintU_vcg) hconv t₀ t
  have hvcg0 : VCG.interimPayment (fun _ => id) i t₀ = 0 := by
    rw [interimPayment_def]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u =>
      publicProjectVCGBayesian_payment_zero heff ht₀ u)
  have hp0_le : M.interimPayment s i (s i t₀) ≤ 0 := by
    have hsplit := M.interimUtility_eq_sub_interimPayment
      (by simpa only [toBayesianGame_prior] using hintU i t₀ trivial (s i t₀)) (hintP i t₀)
    have hval0 : ∫ u, M.valuation i t₀ (M.outcome (Function.update (fun j => s j (u j)) i (s i t₀)))
        ∂Measure.pi M.prior = 0 :=
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => by
        rw [hval]
        cases M.outcome (Function.update (fun j => s j (u j)) i (s i t₀)) <;>
          simp [Mechanism.twoOutcomeVal, ht₀])
    linarith
  simp only [id_eq] at hsub
  linarith

private theorem integrable_interimPayment {X : ι → Type*} (M : BayesianMechanism ι T X Ω)
    [∀ i, IsProbabilityMeasure (M.prior i)] (s : ∀ i, T i → X i) (i : ι)
    (hp : Integrable (fun t => M.payment (fun j => s j (t j)) i) (Measure.pi M.prior)) :
    Integrable (fun ti => M.interimPayment s i (s i ti)) (M.prior i) := by
  refine ((measurePreserving_update M.prior i).integrable_comp_of_integrable
    hp).integral_prod_right.congr (Filter.Eventually.of_forall fun ti => ?_)
  dsimp only [Function.comp_apply]
  rw [interimPayment_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [funext (Function.apply_update s u i ti)])

/-- **Bayesian public-project expected revenue bound** ([Nisan2007], §9.6.3, p. 237): under
independent probability priors, every interim-IR Bayesian–Nash implementation of a socially
efficient public-project rule collects expected total revenue at most that of Clarke-pivot VCG
(which itself is at most `C` pointwise on every built profile by `publicProjectVCG_sum_payment_le`,
and strictly less than `C` whenever at least two citizens have positive valuation). -/
theorem publicProject_expected_revenue_le_vcg {C : ℝ} {θ : ∀ i, T i → ℝ}
    {M : BayesianMechanism ι T X₁ Bool} [∀ i, IsProbabilityMeasure (M.prior i)]
    {s : ∀ i, T i → X₁ i}
    (hval : M.valuation = fun i ti => Mechanism.twoOutcomeVal (θ i ti))
    (heff : ∀ (t : ∀ i, T i) (ω : Bool),
      (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) ω) - (if ω then C else 0) ≤
        (∑ i, Mechanism.twoOutcomeVal (θ i (t i)) (M.outcome fun j => s j (t j))) -
          (if M.outcome (fun j => s j (t j)) then C else 0))
    (hintU : M.toBayesianGame.HasIntegrableUtility s)
    (hintP : M.HasIntegrableInterimPayment s)
    (hs : M.toBayesianGame.InterimOptimal s)
    (hintU_vcg : (publicProjectVCGBayesian C M.prior θ
      (fun t => M.outcome fun j => s j (t j))).toBayesianGame.HasIntegrableUtility (fun _ => id))
    (hintP_vcg : (publicProjectVCGBayesian C M.prior θ
      (fun t => M.outcome fun j => s j (t j))).HasIntegrableInterimPayment (fun _ => id))
    (hconv : ∀ i, Convex ℝ (Set.range (M.valuation i)))
    (hzero : ∀ i, ∃ t₀ : T i, θ i t₀ = 0 ∧ 0 ≤ M.toBayesianGame.interimUtility s i t₀ (s i t₀))
    (hpM : ∀ i, Integrable (fun t => M.payment (fun j => s j (t j)) i) (Measure.pi M.prior))
    (hpV : ∀ i, Integrable (fun t => (publicProjectVCGBayesian C M.prior θ
      (fun u => M.outcome fun j => s j (u j))).payment t i) (Measure.pi M.prior)) :
    ∫ t, (∑ i, M.payment (fun j => s j (t j)) i) ∂Measure.pi M.prior ≤
      ∫ t, (∑ i, (publicProjectVCGBayesian C M.prior θ
        (fun u => M.outcome fun j => s j (u j))).payment t i) ∂Measure.pi M.prior := by
  let VCG := publicProjectVCGBayesian C M.prior θ (fun u => M.outcome fun j => s j (u j))
  have : ∀ j, IsProbabilityMeasure (VCG.prior j) := fun j =>
    inferInstanceAs (IsProbabilityMeasure (M.prior j))
  rw [integral_finsetSum _ fun i _ => hpM i, integral_finsetSum _ fun i _ => hpV i]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨t₀, ht₀, hir₀⟩ := hzero i
  have hVeq := VCG.integral_payment_eq_integral_interimPayment (fun _ => id) i (hpV i)
  simp only [id_eq] at hVeq
  rw [M.integral_payment_eq_integral_interimPayment s i (hpM i)]
  change ∫ ti, M.interimPayment s i (s i ti) ∂M.prior i ≤
    ∫ t, VCG.payment (fun j => t j) i ∂Measure.pi VCG.prior
  rw [hVeq]
  exact integral_mono (integrable_interimPayment M s i (hpM i))
    (integrable_interimPayment VCG (fun _ => id) i (hpV i)) fun ti =>
    publicProject_interimPayment_le_vcg hval heff hintU hintP hs hintU_vcg hintP_vcg
      (hconv i) ht₀ hir₀ ti

end BayesianMechanism

end Cslib.GameTheory
