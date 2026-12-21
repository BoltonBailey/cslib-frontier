/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.DensityBounds

/-!
# Bayesian semantics of pure differential privacy

This module proves the forward and converse Bayesian characterizations of pure differential privacy
for discrete mechanisms `M : D → PMF R` [Vadhan2016, §1.6, Propositions 1.6 and 1.7;
KasiviswanathanSmith2014].

Let `prior : PMF (D × D)` couple a real dataset `X` and an adjacent counterfactual dataset `X'`,
so every pair `(x, x') ∈ prior.support` satisfies `Adj x x'`. Write
`prior.bind fun p => (M p.1).map (·, p.1)` for the joint law of `(M X, X)` and
`prior.bind fun p => (M p.2).map (·, p.1)` for the joint law of `(M X', X)`.

* If `Adj` is symmetric and `M` is `(ε, 0)`-differentially private, then `M X` and `M X'` have the
  same support (`DifferentiallyPrivate.support_fst_bind_eq`), the posterior masses satisfy
  `Pr[X = x | M X = y] ≤ exp (2 * ε) * Pr[X = x | M X' = y]`
  (`DifferentiallyPrivate.conditionalSnd_apply_le`), and the two posteriors lie within statistical
  distance `1 - exp (-(2 * ε))` (hence at most `2 * ε`)
  (`DifferentiallyPrivate.closeTo_conditionalSnd`) [Vadhan2016, Proposition 1.6]. Fixing the second
  dataset to a constant `x₀` yields closeness of the posterior `X | M X = y` to the prior `μ`
  (`DifferentiallyPrivate.closeTo_conditionalSnd_prior`).
* Conversely, under `twoPointPrior x₀ x₁` (putting mass `1 / 2` each on `(x₀, x₀)` and `(x₁, x₀)`),
  if the real and counterfactual posteriors at `y ∈ (M x₀).support` lie within statistical distance
  `ε` for `0 ≤ ε < 1 / 2`, then `M x₀ y` and `M x₁ y` agree within the factor
  `(1 + 2 * ε) / (1 - 2 * ε)` (`apply_le_of_closeTo_conditionalSnd`). For `0 ≤ ε ≤ 1 / 4`,
  `(1 + 2 * ε) / (1 - 2 * ε) ≤ 1 + 8 * ε ≤ exp (8 * ε)`, giving an explicit constant `8` for the
  `O(ε)` pure-privacy conclusion (`differentiallyPrivate_of_closeTo_conditionalSnd`)
  [Vadhan2016, Proposition 1.7]. The support hypothesis of the source is derived rather than
  assumed (`(M x₀).support ⊆ (M x₁).support`, giving equality when `Adj` is symmetric). Because
  `(x₀, x₀) ∈ (twoPointPrior x₀ x₁).support`, instantiating the converse from a universal
  Proposition 1.6 bound uses reflexivity of `Adj` (as in `HammingAdjacent`), though the converse
  theorems themselves require neither reflexivity nor symmetry.

As a direct building block, pure `(ε, 0)`-differential privacy implies statistical closeness
`1 - exp (-ε)` (at most `ε`) on adjacent datasets (`DifferentiallyPrivate.closeTo`)
[Vadhan2016, §1.6].

## Main definitions

* `Cslib.Privacy.twoPointPrior`: uniform coupling on `{(x₀, x₀), (x₁, x₀)}`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.closeTo`: pure `ε`-DP implies statistical distance at most
  `1 - exp (-ε)` on adjacent datasets.
* `Cslib.Privacy.DifferentiallyPrivate.support_fst_bind_eq`: `M X` and `M X'` share support under
  an adjacency-supported coupling.
* `Cslib.Privacy.DifferentiallyPrivate.conditionalSnd_apply_le`: pointwise `exp (2 * ε)` posterior
  likelihood-ratio bound.
* `Cslib.Privacy.DifferentiallyPrivate.closeTo_conditionalSnd`: pure `ε`-DP implies Bayesian
  privacy with statistical distance at most `1 - exp (-(2 * ε)) ≤ 2 * ε`
  [Vadhan2016, Proposition 1.6].
* `Cslib.Privacy.DifferentiallyPrivate.closeTo_conditionalSnd_prior`: posterior-to-prior closeness
  when the reference dataset is fixed.
* `Cslib.Privacy.apply_le_of_closeTo_conditionalSnd`,
  `Cslib.Privacy.differentiallyPrivate_of_closeTo_conditionalSnd`: converse from two-point
  Bayesian privacy to pure differential privacy [Vadhan2016, Proposition 1.7].

## References

* [KasiviswanathanSmith2014]
* [Vadhan2016]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v

variable {D : Type u} {R : Type v}

private theorem closeTo_of_apply_le_exp_mul {α : Type*} {p q : PMF α} {ε : ℝ}
    (h : ∀ a, p a ≤ ENNReal.ofReal (Real.exp ε) * q a) :
    Probability.CloseTo p q (ENNReal.ofReal (1 - Real.exp (-ε))) := by
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul h
  have hbound : 0 ≤ 1 - Real.exp (-ε) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
  refine (Probability.CloseTo.of_le_apply hbound fun a => ?_).symm
  rw [sub_sub_cancel]
  calc ENNReal.ofReal (Real.exp (-ε)) * p a
      ≤ ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * q a) :=
        mul_le_mul_right (h a) _
    _ = q a := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

private theorem bind_map_snd_le_exp_mul {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (prior : PMF (D × D))
    (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) (y : R) (x : D) :
    (prior.bind fun p => (M p.1).map (·, p.1)) (y, x) ≤
      ENNReal.ofReal (Real.exp ε) * (prior.bind fun p => (M p.2).map (·, p.1)) (y, x) :=
  Probability.PMF.bind_apply_le_mul_bind_apply_on_support prior fun p hp =>
    Probability.PMF.map_apply_le_mul (DifferentiallyPrivate.iff_apply_le.mp hM (hprior p hp))
      (·, p.1) (y, x)

private theorem map_fst_bind_le_exp_mul {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (prior : PMF (D × D))
    (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) (y : R) :
    ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst) y ≤
      ENNReal.ofReal (Real.exp ε) *
        ((prior.bind fun p => (M p.2).map (·, p.1)).map Prod.fst) y :=
  Probability.PMF.map_apply_le_mul
    (fun q => bind_map_snd_le_exp_mul hM prior hprior q.1 q.2) Prod.fst y

private theorem map_fst_bind_le_exp_mul_symm {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (prior : PMF (D × D)) (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) (y : R) :
    ((prior.bind fun p => (M p.2).map (·, p.1)).map Prod.fst) y ≤
      ENNReal.ofReal (Real.exp ε) *
        ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst) y := by
  have hbwd := map_fst_bind_le_exp_mul hM (prior.map Prod.swap)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact hAdj (hprior q hq)) y
  have heq (f g : D × D → D) :
      ((prior.bind fun p => (M (f p)).map (·, g p)).map Prod.fst) y =
        (prior.bind fun p => M (f p)) y := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [PMF.bind_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap] at hbwd
  simpa only [heq] using hbwd

private theorem bind_map_const_snd (μ : PMF D) (q : PMF R) :
    (μ.bind fun x => q.map (·, x)) = q.bind fun r => μ.map (r, ·) := by
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm μ q _

namespace DifferentiallyPrivate

/-- Pure `(ε, 0)`-differential privacy implies that output distributions on adjacent datasets are
within statistical distance `1 - exp (-ε)` (which is at most `ε`) [Vadhan2016, §1.6]. -/
theorem closeTo {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) {x y : D} (hxy : Adj x y) :
    Probability.CloseTo (M x) (M y) (ENNReal.ofReal (1 - Real.exp (-ε))) :=
  closeTo_of_apply_le_exp_mul (DifferentiallyPrivate.iff_apply_le.mp hM hxy)

/-- Under a coupling supported on a symmetric adjacency relation, a pure differentially private
mechanism has the same observation support on both coordinates [Vadhan2016, Proposition 1.6]. -/
theorem support_fst_bind_eq {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (prior : PMF (D × D)) (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) :
    ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst).support =
      ((prior.bind fun p => (M p.2).map (·, p.1)).map Prod.fst).support := by
  ext y
  have hfwd := map_fst_bind_le_exp_mul hM prior hprior y
  have hbwd := map_fst_bind_le_exp_mul_symm hM hAdj prior hprior y
  simp only [PMF.mem_support_iff]
  constructor <;> intro hy h0
  · rw [h0, mul_zero] at hfwd
    exact hy (le_antisymm hfwd zero_le)
  · rw [h0, mul_zero] at hbwd
    exact hy (le_antisymm hbwd zero_le)

/-- Pointwise Bayes likelihood-ratio bound for pure `(ε, 0)`-differential privacy under a coupling
supported on a symmetric adjacency relation:
`Pr[X = x | M X = y] ≤ exp (2 * ε) * Pr[X = x | M X' = y]`
[Vadhan2016, Proposition 1.6, proof]. -/
theorem conditionalSnd_apply_le {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (prior : PMF (D × D)) (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) {y : R}
    (hy : y ∈ ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst).support) (x : D) :
    Probability.PMF.conditionalSnd (prior.bind fun p => (M p.1).map (·, p.1)) y x ≤
      ENNReal.ofReal (Real.exp (2 * ε)) *
        Probability.PMF.conditionalSnd (prior.bind fun p => (M p.2).map (·, p.1)) y x := by
  have hy' : y ∈ ((prior.bind fun p => (M p.2).map (·, p.1)).map Prod.fst).support :=
    hM.support_fst_bind_eq hAdj prior hprior ▸ hy
  rw [Probability.PMF.conditionalSnd_apply _ y hy, Probability.PMF.conditionalSnd_apply _ y hy']
  set pR := ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst) y
  set pI := ((prior.bind fun p => (M p.2).map (·, p.1)).map Prod.fst) y
  have hnum := bind_map_snd_le_exp_mul hM prior hprior y x
  have hden := map_fst_bind_le_exp_mul_symm hM hAdj prior hprior y
  have hRt : pR ≠ ⊤ := PMF.apply_ne_top _ y
  have hIt : pI ≠ ⊤ := PMF.apply_ne_top _ y
  have hR0 : pR ≠ 0 := hy
  have hI0 : pI ≠ 0 := hy'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hR0) (Or.inl hRt)]
  refine (ENNReal.mul_le_mul_iff_right hI0 hIt).mp ?_
  calc pI * (prior.bind fun p => (M p.1).map (·, p.1)) (y, x)
      ≤ (ENNReal.ofReal (Real.exp ε) * pR) *
          (ENNReal.ofReal (Real.exp ε) * (prior.bind fun p => (M p.2).map (·, p.1)) (y, x)) :=
        mul_le_mul' hden hnum
    _ = pI * (ENNReal.ofReal (Real.exp (2 * ε)) *
          ((prior.bind fun p => (M p.2).map (·, p.1)) (y, x) / pI) * pR) := by
        rw [two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.div_eq_inv_mul]
        calc _ = (pI * pI⁻¹) * (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ε) *
              (prior.bind fun p => (M p.2).map (·, p.1)) (y, x) * pR) := by
              rw [ENNReal.mul_inv_cancel hI0 hIt, one_mul]; ring
          _ = _ := by ring

/-- **Differential privacy implies Bayesian privacy** [Vadhan2016, Proposition 1.6;
KasiviswanathanSmith2014]: if `Adj` is symmetric, `M` is `(ε, 0)`-differentially private, and
`prior` is supported on `Adj`, then for every observable output `y ∈ Supp(M X) = Supp(M X')`,
the posterior distributions `X | M X = y` and `X | M X' = y` lie within statistical distance
`1 - exp (-(2 * ε))` (hence at most `2 * ε`). -/
theorem closeTo_conditionalSnd {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (prior : PMF (D × D)) (hprior : ∀ p ∈ prior.support, Adj p.1 p.2) {y : R}
    (hy : y ∈ ((prior.bind fun p => (M p.1).map (·, p.1)).map Prod.fst).support) :
    Probability.CloseTo
      (Probability.PMF.conditionalSnd (prior.bind fun p => (M p.1).map (·, p.1)) y)
      (Probability.PMF.conditionalSnd (prior.bind fun p => (M p.2).map (·, p.1)) y)
      (ENNReal.ofReal (1 - Real.exp (-(2 * ε)))) :=
  closeTo_of_apply_le_exp_mul (hM.conditionalSnd_apply_le hAdj prior hprior hy)

/-- Constant-counterfactual specialization of `closeTo_conditionalSnd` [Vadhan2016, §1.6]: if every
dataset in the support of the prior `μ` is adjacent to a fixed dataset `x₀`, then conditioning on
any observable output `y` moves the distribution on `X` by at most `1 - exp (-(2 * ε))` in
statistical distance. -/
theorem closeTo_conditionalSnd_prior {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}
    (hM : DifferentiallyPrivate Adj M ε 0) (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (μ : PMF D) {x₀ : D} (hμ : ∀ x ∈ μ.support, Adj x x₀) {y : R}
    (hy : y ∈ ((μ.bind fun x => (M x).map (·, x)).map Prod.fst).support) :
    Probability.CloseTo
      (Probability.PMF.conditionalSnd (μ.bind fun x => (M x).map (·, x)) y) μ
      (ENNReal.ofReal (1 - Real.exp (-(2 * ε)))) := by
  have hprior : ∀ p ∈ (μ.map (·, x₀)).support, Adj p.1 p.2 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hμ x hx
  have hreal : (μ.map (·, x₀)).bind (fun p => (M p.1).map (·, p.1)) =
      μ.bind fun x => (M x).map (·, x) := by
    simp [PMF.bind_map, Function.comp_def]
  have hideal : (μ.map (·, x₀)).bind (fun p => (M p.2).map (·, p.1)) =
      (M x₀).bind fun r => μ.map (r, ·) := by
    simpa only [PMF.bind_map, Function.comp_def] using bind_map_const_snd μ (M x₀)
  have hy₀ : y ∈ (M x₀).support := by
    have hsupp := hM.support_fst_bind_eq hAdj (μ.map (·, x₀)) hprior
    rw [hreal, hideal] at hsupp
    have hy' : y ∈ (((M x₀).bind fun r => μ.map (r, ·)).map Prod.fst).support := hsupp ▸ hy
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hy'
  have hcond := hM.closeTo_conditionalSnd hAdj (μ.map (·, x₀)) hprior (by rwa [hreal])
  rwa [hreal, hideal, Probability.PMF.conditionalSnd_bind_pair _ _ y hy₀] at hcond

end DifferentiallyPrivate

/-- The uniform coupling assigning mass `1 / 2` to `(x₀, x₀)` and `1 / 2` to `(x₁, x₀)`, keeping
the counterfactual dataset fixed at `x₀` (collapsing to `PMF.pure (x₀, x₀)` when `x₀ = x₁`)
[Vadhan2016, Proposition 1.7]. -/
@[expose] noncomputable def twoPointPrior (x₀ x₁ : D) : PMF (D × D) :=
  (Probability.PMF.uniformOfFintype Bool).map fun b => (cond b x₁ x₀, x₀)

private theorem mul_le_ratio_mul_of_closeTo {p q : PMF D} {m a b : ℝ≥0∞} {x₀ x₁ : D} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (hclose : Probability.CloseTo p q (ENNReal.ofReal ε))
    (hq₀ : q x₀ = 2⁻¹) (hq₁ : q x₁ = 2⁻¹) (ha : m * p x₀ = 2⁻¹ * a) (hb : m * p x₁ = 2⁻¹ * b) :
    a ≤ ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * b := by
  have hden : 0 < 1 - 2 * ε := by linarith
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hp₀ : p x₀ ≤ ENNReal.ofReal (1 / 2 + ε) := by
    have h := hclose {x₀}
    simpa only [PMF.toOuterMeasure_apply_singleton, hq₀, hhalf,
      ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by linarith) hε₀] using h
  have hp₁ : ENNReal.ofReal (1 / 2 - ε) ≤ p x₁ := by
    have h := hclose.symm {x₁}
    simp only [PMF.toOuterMeasure_apply_singleton, hq₁, hhalf] at h
    rw [ENNReal.ofReal_sub _ hε₀]
    exact tsub_le_iff_right.mpr h
  have hratio : ENNReal.ofReal (1 / 2 + ε) =
      ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * ENNReal.ofReal (1 / 2 - ε) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hden.le)]
    congr 1
    field_simp
  have hmul : 2⁻¹ * a ≤ 2⁻¹ * (ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * b) := by
    calc 2⁻¹ * a = m * p x₀ := ha.symm
      _ ≤ m * ENNReal.ofReal (1 / 2 + ε) := by gcongr
      _ = ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * (m * ENNReal.ofReal (1 / 2 - ε)) := by
          rw [hratio]; ring
      _ ≤ ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * (m * p x₁) := by gcongr
      _ = 2⁻¹ * (ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * b) := by rw [hb]; ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp hmul

/-- **Bayesian privacy implies differential privacy** (pointwise ratio)
[Vadhan2016, Proposition 1.7]: if `0 ≤ ε < 1 / 2`, `y ∈ (M x₀).support`, and under
`twoPointPrior x₀ x₁` the real and counterfactual posteriors at `y` lie within statistical distance
`ε`, then `M x₀ y` and `M x₁ y` agree within the multiplicative factor
`(1 + 2 * ε) / (1 - 2 * ε)`. -/
theorem apply_le_of_closeTo_conditionalSnd {M : D → PMF R} {x₀ x₁ : D} {y : R} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (hy₀ : y ∈ (M x₀).support)
    (hclose : Probability.CloseTo
      (Probability.PMF.conditionalSnd ((twoPointPrior x₀ x₁).bind fun p => (M p.1).map (·, p.1)) y)
      (Probability.PMF.conditionalSnd ((twoPointPrior x₀ x₁).bind fun p => (M p.2).map (·, p.1)) y)
      (ENNReal.ofReal ε)) :
    M x₀ y ≤ ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * M x₁ y ∧
      M x₁ y ≤ ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) * M x₀ y := by
  have hden : 0 < 1 - 2 * ε := by linarith
  by_cases hne : x₀ = x₁
  · subst hne
    have hge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * ε) / (1 - 2 * ε)) :=
      ENNReal.one_le_ofReal.mpr ((one_le_div hden).mpr (by linarith))
    exact ⟨le_mul_of_one_le_left zero_le hge, le_mul_of_one_le_left zero_le hge⟩
  classical
  set μ : PMF D := (Probability.PMF.uniformOfFintype Bool).map fun b => cond b x₁ x₀
  set jR := (twoPointPrior x₀ x₁).bind fun p => (M p.1).map (·, p.1)
  set jI := (twoPointPrior x₀ x₁).bind fun p => (M p.2).map (·, p.1)
  have hjR (b : Bool) : jR (y, cond b x₁ x₀) = 2⁻¹ * M (cond b x₁ x₀) y := by
    cases b <;> simp [jR, twoPointPrior, PMF.bind_map, PMF.bind_apply, PMF.map_apply,
      Probability.PMF.uniformOfFintype_apply, tsum_fintype, hne, Ne.symm hne]
  have hcondI : Probability.PMF.conditionalSnd jI y = μ := by
    have hideal : jI = (M x₀).bind fun r => μ.map (r, ·) := by
      simpa only [jI, μ, twoPointPrior, PMF.bind_map, Function.comp_def] using
        bind_map_const_snd μ (M x₀)
    rw [hideal, Probability.PMF.conditionalSnd_bind_pair _ _ y hy₀]
  have hμ (b : Bool) : μ (cond b x₁ x₀) = 2⁻¹ := by
    cases b <;> simp [μ, PMF.map_apply, Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      hne, Ne.symm hne]
  exact ⟨mul_le_ratio_mul_of_closeTo hε₀ hε hclose (hcondI ▸ hμ false) (hcondI ▸ hμ true)
      ((Probability.PMF.marginal_mul_conditionalSnd jR y x₀).trans (hjR false))
      ((Probability.PMF.marginal_mul_conditionalSnd jR y x₁).trans (hjR true)),
    mul_le_ratio_mul_of_closeTo hε₀ hε hclose (hcondI ▸ hμ true) (hcondI ▸ hμ false)
      ((Probability.PMF.marginal_mul_conditionalSnd jR y x₁).trans (hjR true))
      ((Probability.PMF.marginal_mul_conditionalSnd jR y x₀).trans (hjR false))⟩

/-- **Bayesian privacy implies differential privacy** [Vadhan2016, Proposition 1.7]: if
`0 ≤ ε ≤ 1 / 4` and for every adjacent pair `x₀`, `x₁` and every `y ∈ (M x₀).support`, the real and
counterfactual posteriors under `twoPointPrior x₀ x₁` are within statistical distance `ε`, then `M`
is `(8 * ε, 0)`-differentially private (requiring neither reflexivity nor symmetry of `Adj`). -/
theorem differentiallyPrivate_of_closeTo_conditionalSnd {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hclose : ∀ ⦃x₀ x₁⦄, Adj x₀ x₁ → ∀ y ∈ (M x₀).support,
      Probability.CloseTo
        (Probability.PMF.conditionalSnd
          ((twoPointPrior x₀ x₁).bind fun p => (M p.1).map (·, p.1)) y)
        (Probability.PMF.conditionalSnd
          ((twoPointPrior x₀ x₁).bind fun p => (M p.2).map (·, p.1)) y)
        (ENNReal.ofReal ε)) :
    DifferentiallyPrivate Adj M (8 * ε) 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x₀ x₁ hxy y => ?_
  by_cases hy₀ : y ∈ (M x₀).support
  · have hratio := (apply_le_of_closeTo_conditionalSnd hε₀ (by linarith) hy₀ (hclose hxy y hy₀)).1
    have hden : 0 < 1 - 2 * ε := by linarith
    have hlin : (1 + 2 * ε) / (1 - 2 * ε) ≤ 1 + 8 * ε := (div_le_iff₀ hden).mpr (by nlinarith)
    exact hratio.trans (by gcongr; exact hlin.trans (by linarith [Real.add_one_le_exp (8 * ε)]))
  · rw [PMF.mem_support_iff, not_not] at hy₀
    simp [hy₀]

end Cslib.Privacy
