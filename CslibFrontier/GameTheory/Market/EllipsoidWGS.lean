/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.GameTheory.Market.Tatonnement
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Walrasian tâtonnement and the ellipsoid method for WGS exchange economies

Building on `CslibFrontier.GameTheory.Market.GrossSubstitutes`,
`CslibFrontier.GameTheory.Market.Tatonnement`, and `CslibFrontier.Algorithms.Ellipsoid.Basic`, this
module formalizes two remaining algorithmic and dynamical results from [CodenottiVaradarajan2007]:

1. **Continuous Walrasian tâtonnement ODE and WGS Lyapunov stability (`Section 6.1.2`,
   Equation `(6.1)`, pp. 137–138; `Section 6.3.1`, pp. 143–144):**
   a price trajectory `p : ℝ → G → ℝ` satisfies continuous tâtonnement on `s : Set ℝ`
   (`IsContinuousTatonnementOn`) with adjustment speeds `Gfn : G → ℝ → ℝ` when
   `HasDerivAt (fun τ => p τ g) (Gfn g (Z (p t) g)) t` for every `t ∈ s` and `g`. For positive
   linear speeds `Gfn g z = α g * z` (`α g > 0`), the weighted squared Euclidean distance
   `tatonnementLyapunov α pHat p = (1/2) ∑ g, (p g - pHat g)^2 / α g` to any positive Walrasian
   equilibrium `pHat` has exact derivative `- expenditure pHat (Z (p t))`
   (`hasDerivAt_tatonnementLyapunov`), which under degree-`0` homogeneity, Walras's law, and weak
   gross substitutability (Lemma 6.4) is nonpositive everywhere and strictly negative at every
   non-equilibrium price (`tatonnementLyapunov_antitone`,
   `tatonnementLyapunov_strictAnti_of_not_isWalrasianEquilibrium`).
2. **Ellipsoid method for WGS exchange markets (`Section 6.7`, p. 156; Codenotti, McCune, and
   Varadarajan 2005):**
   pairing the quantitative separating hyperplane of **Lemma 6.7**
   (`expenditure_phantomExcessDemand_ge_delta`) and the `ℓ_2` norm bound of **Lemma 6.8**
   (`sum_sq_phantomExcessDemand_le`) with the central-cut ellipsoid method
   (`Cslib.Algorithms.Ellipsoid.run`) reduces the iteration dependence on accuracy from
   `poly(|G|, 1 / ε)` (projected discrete tâtonnement, Theorems 6.9–6.10) to
   **`O(|G|^2 log(|G| / ε))`** exact-arithmetic ellipsoid iterations:
   around any regularized equilibrium `pStar ∈ Δ`, the Euclidean ball of radius
   `r = min(δ / (2 L), ε η / (20 |G|))` (`wgsEllipsoidRadius`) is strictly separated from every
   non-approximate-equilibrium query `p ∈ Δ⁺` by `- Z p` and from every `p ∉ Δ⁺` by a violated
   box-constraint normal (`wgsEllipsoidOracle`, which queries only the regularized excess demand
   `Z` and returns `none` solely when `Z p = 0`), so
   `Cslib.Algorithms.Ellipsoid.exists_center_mem_of_inner_ball_subset` certifies that some iterate
   `k ≤ N` hits a weak `(1 + ε)`-approximate equilibrium for any
   `N > 2 |G| (|G| + 1) log (√|G| / r)`
   (`exists_ellipsoid_isWeakApproxEquilibrium_phantom`,
   `exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle`, and the direct Cobb–Douglas
   instantiation `CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium`).
   As in `CslibFrontier.Algorithms.Ellipsoid.Basic`, ellipsoid arithmetic is exact over `ℝ`;
   finite-precision rounding and bit complexity are outside this module.

## Main definitions

* `Cslib.GameTheory.Market.IsContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.tatonnementLyapunov`: continuous Walrasian tâtonnement ODE `(6.1)`
  and weighted Euclidean Lyapunov potential ([CodenottiVaradarajan2007], Section 6.1.2,
  pp. 137–138).
* `Cslib.GameTheory.Market.wgsEllipsoidRadius`,
  `Cslib.GameTheory.Market.wgsEllipsoidOracle`: inner-ball radius and pure excess-demand
  separation oracle combining box cuts on `Δ⁺` with excess-demand cuts `- Z p`
  ([CodenottiVaradarajan2007], Section 6.7, p. 156).

## Main results

* `Cslib.GameTheory.Market.hasDerivAt_tatonnementLyapunov`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_antitone`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_strictAnti_of_not_isWalrasianEquilibrium`: exact
  Lyapunov derivative and monotone/strict decay along continuous WGS tâtonnement trajectories.
* `Cslib.GameTheory.Market.exists_ellipsoid_isWeakApproxEquilibrium_phantom`,
  `Cslib.GameTheory.Market.exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle`,
  `Cslib.GameTheory.Market.CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium`:
  `O(|G|^2 log(|G| / ε))`-iteration exact-arithmetic ellipsoid computation of weak
  `(1 + ε)`-approximate equilibria for WGS exchange economies ([CodenottiVaradarajan2007],
  Section 6.7, p. 156).

## References

* [CodenottiVaradarajan2007], Section 6.1.2, Equation `(6.1)`, pp. 137–138; Section 6.3.1,
  pp. 143–148; Section 6.7, p. 156
-/

public section

namespace Cslib.GameTheory.Market

open Cslib.Algorithms Finset Matrix Set
open scoped BigOperators

/-! ### Continuous Walrasian tâtonnement ODE (`§6.1.2`, Eq. `(6.1)`) and WGS Lyapunov decay -/

section ContinuousTatonnement

variable {G : Type*}

/-- **Continuous Walrasian tâtonnement ODE (Equation `(6.1)`) on `s : Set ℝ`**
([CodenottiVaradarajan2007], Section 6.1.2, pp. 137–138): price trajectory `p : ℝ → G → ℝ`
satisfies `d(p_g)/dt = Gfn g (Z (p t) g)` for every `t ∈ s` and good `g`. -/
@[expose] def IsContinuousTatonnementOn (Z : (G → ℝ) → G → ℝ) (Gfn : G → ℝ → ℝ)
    (s : Set ℝ) (p : ℝ → G → ℝ) : Prop :=
  ∀ t ∈ s, ∀ g : G, HasDerivAt (fun τ => p τ g) (Gfn g (Z (p t) g)) t

/-- Weighted squared Euclidean Lyapunov potential `(1/2) ∑ g, (p g - pHat g)^2 / α g` relative to
equilibrium `pHat` and speed weights `α`. -/
noncomputable def tatonnementLyapunov [Fintype G] (α pHat p : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ g : G, (p g - pHat g) ^ 2 / α g

/-- **Exact Lyapunov time-derivative along continuous linear tâtonnement**
([CodenottiVaradarajan2007], Section 6.1.2, Eq. `(6.1)`, p. 137; Section 6.3.1, p. 143):
for positive speeds `α g > 0` and Walras's law `hW`,
`d/dt V(p(t)) = - expenditure pHat (Z (p t))`. -/
theorem hasDerivAt_tatonnementLyapunov [Fintype G] {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    {s : Set ℝ} {p : ℝ → G → ℝ} (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) s p)
    (hα : ∀ g, 0 < α g) (hW : SatisfiesWalrasLaw Z) {t : ℝ} (ht : t ∈ s)
    (hp : ∀ g, 0 < p t g) :
    HasDerivAt (fun τ => tatonnementLyapunov α pHat (p τ))
      (-expenditure pHat (Z (p t))) t := by
  have hterm : ∀ g : G, HasDerivAt (fun τ => (p τ g - pHat g) ^ 2 / α g)
      (2 * ((p t g - pHat g) * Z (p t) g)) t := fun g => by
    have hsub : HasDerivAt (fun τ => p τ g - pHat g) (α g * Z (p t) g) t :=
      (hode t ht g).sub_const (pHat g)
    have hsq : HasDerivAt (fun τ => (p τ g - pHat g) ^ 2)
        (2 * (p t g - pHat g) ^ (2 - 1) * (α g * Z (p t) g)) t := hsub.pow 2
    have hdiv := hsq.div_const (α g)
    convert hdiv using 1
    simp only [Nat.reduceSub, pow_one]
    field_simp [(hα g).ne']
  have hsum : HasDerivAt (fun τ => ∑ g : G, (p τ g - pHat g) ^ 2 / α g)
      (∑ g : G, 2 * ((p t g - pHat g) * Z (p t) g)) t :=
    HasDerivAt.fun_sum fun g _ => hterm g
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ∑ g : G, 2 * ((p t g - pHat g) * Z (p t) g) =
      -expenditure pHat (Z (p t)) := by
    have hsum2 : ∑ g : G, 2 * ((p t g - pHat g) * Z (p t) g) =
        2 * (expenditure (p t) (Z (p t)) - expenditure pHat (Z (p t))) := by
      rw [← mul_sum]; congr 1
      simp only [sub_mul, sum_sub_distrib, expenditure_eq_sum]
    rw [hsum2, hW hp, zero_sub]; ring
  simpa only [tatonnementLyapunov, hval] using hhalf

/-- **Lyapunov monotonicity under WGS continuous tâtonnement** ([CodenottiVaradarajan2007],
Section 6.3.1, pp. 143–144): along any positive trajectory of `dπ_g/dt = α_g Z_g(π)` on `[a, b]`
in a WGS economy, `tatonnementLyapunov α pHat (p b) ≤ tatonnementLyapunov α pHat (p a)`. -/
theorem tatonnementLyapunov_antitone [Fintype G] {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    {p : ℝ → G → ℝ} (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    {a b : ℝ} (hab : a ≤ b)
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Icc a b) p)
    (hα : ∀ g, 0 < α g)
    (hp : ∀ t ∈ Icc a b, ∀ g, 0 < p t g) :
    tatonnementLyapunov α pHat (p b) ≤ tatonnementLyapunov α pHat (p a) := by
  have hanti : AntitoneOn (fun τ => tatonnementLyapunov α pHat (p τ)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht =>
        (hasDerivAt_tatonnementLyapunov hode hα hW ht (hp t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hasDerivAt_tatonnementLyapunov hode hα hW (interior_subset ht)
        (hp t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hasDerivAt_tatonnementLyapunov hode hα hW (interior_subset ht)
        (hp t (interior_subset ht))).deriv]
      linarith [hWGS.expenditure_nonneg_of_isWalrasianEquilibrium hH hW heq
        (hp t (interior_subset ht))]
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Strict Lyapunov decay away from equilibrium under WGS continuous tâtonnement**
([CodenottiVaradarajan2007], Section 6.3.1, pp. 143–144): if `a < b` and the positive trajectory
`p` does not visit an equilibrium on `(a, b)`, then
`tatonnementLyapunov α pHat (p b) < tatonnementLyapunov α pHat (p a)`. -/
theorem tatonnementLyapunov_strictAnti_of_not_isWalrasianEquilibrium [Fintype G]
    {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ} {p : ℝ → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    {a b : ℝ} (hab : a < b)
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Icc a b) p)
    (hα : ∀ g, 0 < α g)
    (hp : ∀ t ∈ Icc a b, ∀ g, 0 < p t g)
    (hnot : ∀ t ∈ Ioo a b, ¬ IsWalrasianEquilibrium Z (p t)) :
    tatonnementLyapunov α pHat (p b) < tatonnementLyapunov α pHat (p a) := by
  have hstrict : StrictAntiOn (fun τ => tatonnementLyapunov α pHat (p τ)) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) ?_ ?_
    · exact fun t ht =>
        (hasDerivAt_tatonnementLyapunov hode hα hW ht (hp t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_tatonnementLyapunov hode hα hW (Ioo_subset_Icc_self ht)
        (hp t (Ioo_subset_Icc_self ht))).deriv]
      linarith [hWGS.expenditure_pos_of_not_isWalrasianEquilibrium hH hW heq
        (hp t (Ioo_subset_Icc_self ht)) (hnot t ht)]
  exact hstrict ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

end ContinuousTatonnement

/-! ### Ellipsoid method for WGS exchange economies (`§6.7`, p. 156) -/

section EllipsoidWGS

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

/-- Inner-ball radius `r = min (δ / (2 L), ε η / (20 |G|))` around a regularized equilibrium
`pStar ∈ Δ` used in the ellipsoid method for WGS economies ([CodenottiVaradarajan2007],
Section 6.7, p. 156). -/
noncomputable def wgsEllipsoidRadius (n : ℕ) (ε η : ℝ) : ℝ :=
  min (tatonnementDelta n ε η / (2 * tatonnementBoundL n η)) (ε * η / (20 * (n : ℝ)))

theorem wgsEllipsoidRadius_pos {n : ℕ} (hn : 0 < n) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    0 < wgsEllipsoidRadius n ε η := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [wgsEllipsoidRadius, tatonnementDelta_eq, tatonnementBoundL_eq]
  exact lt_min (by positivity) (by positivity)

/-- Explicit polynomial lower bound `ε^2 η^3 / (3456 n^6) ≤ wgsEllipsoidRadius n ε η` for
`1 ≤ n`, `0 < ε ≤ 1`, and `0 < η ≤ 1`, certifying `log (R / r) = O(log (n / (ε η)))`. -/
theorem wgsEllipsoidRadius_ge {n : ℕ} (hn : 0 < n) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ε ^ 2 * η ^ 3 / (3456 * (n : ℝ) ^ 6) ≤ wgsEllipsoidRadius n ε η := by
  have hnr : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hnr_pos : (0 : ℝ) < n := by linarith
  rw [wgsEllipsoidRadius, tatonnementDelta_eq, tatonnementBoundL_eq]
  refine le_min ?_ ?_
  · have heq : ε ^ 2 * η ^ 2 / (144 * (n : ℝ) ^ 4) / (2 * (12 * (n : ℝ) ^ 2 / η)) =
        ε ^ 2 * η ^ 3 / (3456 * (n : ℝ) ^ 6) := by
      field_simp [hnr_pos.ne', hη0.ne']; ring
    exact heq.ge
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hη3 : η ^ 3 ≤ η := by nlinarith [sq_nonneg η]
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hnr
    have hmul : ε ^ 2 * η ^ 3 ≤ ε * η := mul_le_mul hε2 hη3 (by positivity) hε0.le
    have h20 : 20 * (ε ^ 2 * η ^ 3) * (n : ℝ) ≤ 3456 * (ε * η) * (n : ℝ) ^ 6 := by
      have h1 : 20 * (ε ^ 2 * η ^ 3) ≤ 3456 * (ε * η) := by nlinarith [mul_pos hε0 hη0]
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hn5 hnr_pos.le
          _ = (n : ℝ) ^ 6 := by ring
      exact mul_le_mul h1 h2 hnr_pos.le (by positivity)
    linarith

/-- **Pure excess-demand separation oracle for the WGS ellipsoid method**
([CodenottiVaradarajan2007], Section 6.7, p. 156): returns a violated box-constraint normal
outside `Δ⁺ = tatonnementOuterBox G η`; inside `Δ⁺`, queries only the regularized excess-demand
map `phantomExcessDemand Z' η p`, returning `none` when it vanishes and returning the
excess-demand cut `- phantomExcessDemand Z' η p` otherwise. -/
noncomputable def wgsEllipsoidOracle (Z' : (G → ℝ) → G → ℝ) (η : ℝ) (p : G → ℝ) :
    Option (G → ℝ) :=
  open Classical in
  if hlow : ∃ g : G, p g < η / (4 * (Fintype.card G : ℝ)) then
    some (-Pi.single (Classical.choose hlow) (1 : ℝ))
  else if hhigh : ∃ g : G, 1 + η / (4 * (Fintype.card G : ℝ)) < p g then
    some (Pi.single (Classical.choose hhigh) (1 : ℝ))
  else if phantomExcessDemand Z' η p = 0 then
    none
  else
    some (-phantomExcessDemand Z' η p)

omit [DecidableEq G] in
/-- Cauchy–Schwarz inequality on `G → ℝ` in dot-product form:
`(u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)`. -/
private theorem sq_dotProduct_le (u v : G → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ u v

/-- **Ellipsoid method on the regularized WGS market `M̂`** ([CodenottiVaradarajan2007],
Section 6.7, p. 156): for a unit-supply WGS exchange economy `E` with continuous Marshallian
demands, `0 < η ≤ 1`, `0 < ε ≤ 1`, initial center `c₀ = fun _ => 1 / 2`, initial radius
`R = √|G|`, and inner radius `r = wgsEllipsoidRadius |G| ε η`, for any
`N > 2 |G| (|G| + 1) log (R / r)` some exact-arithmetic ellipsoid iterate `k ≤ N` under the pure
excess-demand oracle `wgsEllipsoidOracle Z' η` lies in `Δ⁺` and is a weak `(1 + ε)`-approximate
equilibrium of `E.withPhantomTrader η hη0.le`. -/
theorem exists_ellipsoid_isWeakApproxEquilibrium_phantom [Nonempty G]
    {E : ExchangeMarket I G} (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z' : (G → ℝ) → G → ℝ}
    (hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g,
      Z' q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hsup : ∀ g, E.totalSupply g = 1)
    (hH' : IsHomogeneousDegZero Z') (hW' : SatisfiesWalrasLaw Z')
    (hWGS' : IsWeakGrossSubstitutes Z')
    (hcont' : ContinuousOn Z' {q : G → ℝ | ∀ g, 0 < q g})
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) / wgsEllipsoidRadius (Fintype.card G) ε η) < N) :
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    let c₀ : G → ℝ := fun _ => 1 / 2
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) c₀ k).center
      pk ∈ tatonnementOuterBox G η ∧
        (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) pk := by
  intro R c₀
  set n : ℕ := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  set r : ℝ := wgsEllipsoidRadius n ε η
  have hr_pos : 0 < r := wgsEllipsoidRadius_pos hn_pos hε0 hη0
  have hR_pos : 0 < R := Real.sqrt_pos.2 hnr_pos
  have hX_nn : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, -1 ≤ Z' q g := fun q hq g => by
    rw [hZ'_eq hq g, hsup g]
    have : 0 ≤ ∑ i : I, d i q g := sum_nonneg fun i _ =>
      (Market.mem_demandSet.1 ((E.mem_demandSet).1 (hd hq i))).1.1 g
    linarith
  obtain ⟨pStar, hpStar_box, hpStar_eq⟩ :=
    exists_mem_tatonnementBox_isWalrasianEquilibrium hη0 hη1 hH' hW' hX_nn hcont'
  set Z := phantomExcessDemand Z' η
  have hWZ : SatisfiesWalrasLaw Z := satisfiesWalrasLaw_phantomExcessDemand hW' η
  set δ : ℝ := tatonnementDelta n ε η
  set L : ℝ := tatonnementBoundL n η
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [tatonnementDelta_eq]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; rw [tatonnementBoundL_eq]; positivity
  have hr_le_sep : r ≤ δ / (2 * L) := min_le_left _ _
  have hr_le_box : r ≤ ε * η / (20 * (n : ℝ)) := min_le_right _ _
  have hr_lt_quarter : r < η / (4 * (n : ℝ)) := by
    have h1 : ε * η / (20 * (n : ℝ)) ≤ η / (20 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : η / (20 * (n : ℝ)) < η / (4 * (n : ℝ)) :=
      div_lt_div_of_pos_left hη0 (by positivity) (by linarith)
    exact hr_le_box.trans_lt (h1.trans_lt h2)
  let Ball : Set (G → ℝ) := {x : G → ℝ | (x - pStar) ⬝ᵥ (x - pStar) ≤ r ^ 2}
  let Target : Set (G → ℝ) :=
    {p : G → ℝ | p ∈ tatonnementOuterBox G η ∧
      (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) p}
  have hcoord_dist : ∀ {x : G → ℝ}, x ∈ Ball → ∀ g : G, |x g - pStar g| ≤ r := by
    intro x hx g
    have hsq : (x g - pStar g) ^ 2 ≤ (x - pStar) ⬝ᵥ (x - pStar) := by
      rw [dotProduct]
      simpa only [Pi.sub_apply, sq] using
        single_le_sum (f := fun k => (x k - pStar k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ g)
    have hsq_le : (x g - pStar g) ^ 2 ≤ r ^ 2 := hsq.trans hx
    nlinarith [sq_abs (x g - pStar g), abs_nonneg (x g - pStar g)]
  have hBall_outer : ∀ {x : G → ℝ}, x ∈ Ball → x ∈ tatonnementOuterBox G η := fun hx =>
    mem_tatonnementOuterBox.2 fun g => by
      have hd := abs_le.1 (hcoord_dist hx g)
      have ⟨hlow, hhigh⟩ := mem_tatonnementBox.1 hpStar_box g
      have hhalf_eq : η / (2 * (n : ℝ)) - η / (4 * (n : ℝ)) = η / (4 * (n : ℝ)) := by ring
      exact ⟨by linarith, by linarith⟩
  have hBall_in_R : Ball ⊆ {x : G → ℝ | (x - c₀) ⬝ᵥ (x - c₀) ≤ R ^ 2} := by
    intro x hx
    have hbox := mem_tatonnementOuterBox.1 (hBall_outer hx)
    have hR2 : R ^ 2 = (n : ℝ) := Real.sq_sqrt hnr_pos.le
    change ∑ g : G, (x - c₀) g * (x - c₀) g ≤ R ^ 2
    rw [hR2]
    calc ∑ g : G, (x - c₀) g * (x - c₀) g
        ≤ ∑ _g : G, (1 : ℝ) := sum_le_sum fun g _ => by
          have ⟨hlo, hhi⟩ := hbox g
          have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn_pos
          have hq : η / (4 * (n : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hq_nn : 0 ≤ η / (4 * (n : ℝ)) := by positivity
          simp only [Pi.sub_apply, c₀]
          nlinarith
      _ = (n : ℝ) := by simp [n]
  refine Ellipsoid.exists_center_mem_of_inner_ball_subset (Target := Target) (Inner := Ball)
    (sep := wgsEllipsoidOracle Z' η) ?_ ?_ ?_ hr_pos hR_pos Subset.rfl hBall_in_R hN
  · intro z hz
    dsimp only [wgsEllipsoidOracle] at hz
    split_ifs at hz with hlow hhigh hZ0
    have hz_box : z ∈ tatonnementOuterBox G η :=
      mem_tatonnementOuterBox.2 fun g =>
        ⟨not_lt.1 fun h => hlow ⟨g, h⟩, not_lt.1 fun h => hhigh ⟨g, h⟩⟩
    refine ⟨hz_box, ?_⟩
    by_contra hnot
    have hsep := expenditure_phantomExcessDemand_ge_delta hray hu_nn hd hZ'_eq hH' hW' hWGS'
      hη0 hε0 hε1 hpStar_box hpStar_eq hz_box hnot
    rw [hZ0, expenditure_zero_right] at hsep
    linarith
  · intro z a _ hz
    dsimp only [wgsEllipsoidOracle] at hz
    split_ifs at hz with hlow hhigh hZ0
    · cases hz
      intro h0
      have := congrFun h0 (Classical.choose hlow)
      simp at this
    · cases hz
      intro h0
      have := congrFun h0 (Classical.choose hhigh)
      simp at this
    · cases hz
      exact neg_ne_zero.2 hZ0
  · intro z a hz_not hz x hx
    dsimp only [wgsEllipsoidOracle] at hz
    split_ifs at hz with hlow hhigh hZ0
    · cases hz
      set g₀ := Classical.choose hlow
      have hzg₀ : z g₀ < η / (4 * (n : ℝ)) := Classical.choose_spec hlow
      have hxg₀ : η / (4 * (n : ℝ)) < x g₀ := by
        have hd := (abs_le.1 (hcoord_dist hx g₀)).1
        have hps : η / (2 * (n : ℝ)) ≤ pStar g₀ := (mem_tatonnementBox.1 hpStar_box g₀).1
        have hhalf : η / (2 * (n : ℝ)) - η / (4 * (n : ℝ)) = η / (4 * (n : ℝ)) := by ring
        linarith
      have hdot : ∀ v : G → ℝ, (-Pi.single (M := fun _ => ℝ) g₀ (1 : ℝ)) ⬝ᵥ v = -v g₀ := fun v => by
        rw [dotProduct, Finset.sum_eq_single g₀ (fun g _ hg => by simp [Pi.single_eq_of_ne hg])
          (fun h => (h (mem_univ g₀)).elim)]
        simp
      rw [hdot x, hdot z]; linarith
    · cases hz
      set g₀ := Classical.choose hhigh
      have hzg₀ : 1 + η / (4 * (n : ℝ)) < z g₀ := Classical.choose_spec hhigh
      have hxg₀ : x g₀ < 1 + η / (4 * (n : ℝ)) := by
        have hd := (abs_le.1 (hcoord_dist hx g₀)).2
        have hps := (mem_tatonnementBox.1 hpStar_box g₀).2
        linarith
      have hdot : ∀ v : G → ℝ, (Pi.single (M := fun _ => ℝ) g₀ (1 : ℝ)) ⬝ᵥ v = v g₀ := fun v => by
        rw [dotProduct, Finset.sum_eq_single g₀ (fun g _ hg => by simp [Pi.single_eq_of_ne hg])
          (fun h => (h (mem_univ g₀)).elim)]
        simp
      rw [hdot x, hdot z]; linarith
    · cases hz
      have hz_box : z ∈ tatonnementOuterBox G η :=
        mem_tatonnementOuterBox.2 fun g =>
          ⟨not_lt.1 fun h => hlow ⟨g, h⟩, not_lt.1 fun h => hhigh ⟨g, h⟩⟩
      have hwk : ¬ (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) z :=
        fun h => hz_not ⟨hz_box, h⟩
      have hz_pos : ∀ g, 0 < z g := fun g =>
        (by positivity : 0 < η / (4 * (n : ℝ))).trans_le (mem_tatonnementOuterBox.1 hz_box g).1
      have hsep := expenditure_phantomExcessDemand_ge_delta hray hu_nn hd hZ'_eq hH' hW' hWGS'
        hη0 hε0 hε1 hpStar_box hpStar_eq hz_box hwk
      have hnorm := sum_sq_phantomExcessDemand_le hη0 hη1 hW' hX_nn hz_box
      have hZdot : Z z ⬝ᵥ Z z ≤ L ^ 2 := by
        simpa only [dotProduct, sq] using hnorm
      have hcs := sq_dotProduct_le (x - pStar) (Z z)
      have hprod_le : ((x - pStar) ⬝ᵥ Z z) ^ 2 ≤ (r * L) ^ 2 := by
        have hZ_nn : 0 ≤ Z z ⬝ᵥ Z z := sum_nonneg fun g _ => mul_self_nonneg (Z z g)
        have h1 := mul_le_mul hx hZdot hZ_nn (sq_nonneg r)
        calc ((x - pStar) ⬝ᵥ Z z) ^ 2 ≤ ((x - pStar) ⬝ᵥ (x - pStar)) * (Z z ⬝ᵥ Z z) := hcs
          _ ≤ r ^ 2 * L ^ 2 := h1
          _ = (r * L) ^ 2 := by ring
      have habs_le : |(x - pStar) ⬝ᵥ Z z| ≤ r * L := by
        nlinarith [sq_abs ((x - pStar) ⬝ᵥ Z z), abs_nonneg ((x - pStar) ⬝ᵥ Z z),
          mul_pos hr_pos hL_pos]
      have hrL_le : r * L ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hr_le_sep hL_pos.le
        have h2 : δ / (2 * L) * L = δ / 2 := by field_simp [hL_pos.ne']
        linarith
      have hxz : (-Z z) ⬝ᵥ z = 0 := by
        have hwal : expenditure z (Z z) = 0 := hWZ hz_pos
        rw [expenditure_eq_sum] at hwal
        simp only [dotProduct, Pi.neg_apply, neg_mul, sum_neg_distrib]
        have hcomm : ∑ g : G, Z z g * z g = ∑ g : G, z g * Z z g :=
          sum_congr rfl fun g _ => mul_comm _ _
        linarith
      have hxx : (-Z z) ⬝ᵥ x = -expenditure pStar (Z z) - (x - pStar) ⬝ᵥ Z z := by
        simp only [dotProduct, expenditure_eq_sum, Pi.neg_apply, Pi.sub_apply, ← sum_sub_distrib,
          ← sum_neg_distrib]
        exact sum_congr rfl fun g _ => by ring
      have hdiff_ge : -(r * L) ≤ (x - pStar) ⬝ᵥ Z z := (abs_le.1 habs_le).1
      rw [hxx, hxz]
      linarith

/-- **End-to-end `O(|G|^2 log(|G| / ε))` ellipsoid computation of weak `(1 + ε)`-approximate
equilibria for WGS exchange markets** ([CodenottiVaradarajan2007], Section 6.7, p. 156):
for any positively supplied WGS exchange economy `E` with continuous Marshallian demands and
`0 < ε ≤ 1`, rescaling by total supplies (`Lemma 6.5`) and regularizing with `η = ε / 3`
(`Lemma 6.6`), for any `N > 2 |G| (|G| + 1) log (√|G| / r)`
(`r = wgsEllipsoidRadius |G| (ε / 3) (ε / 3)`), some iterate `k ≤ N` of `Ellipsoid.run` with the
pure excess-demand oracle `wgsEllipsoidOracle Z' η` un-rescales to a weak `(1 + ε)`-approximate
equilibrium of `E`. -/
theorem exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle [Nonempty G]
    {E : ExchangeMarket I G} (hW : ∀ g, 0 < E.totalSupply g)
    (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z : (G → ℝ) → G → ℝ}
    (hZ_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hH : IsHomogeneousDegZero Z) (hWalras : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z)
    (hcont : ContinuousOn Z {q : G → ℝ | ∀ g, 0 < q g})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) /
        wgsEllipsoidRadius (Fintype.card G) (ε / 3) (ε / 3)) < N) :
    let Z' : (G → ℝ) → G → ℝ := fun p g => Z (fun l => p l / E.totalSupply l) g / E.totalSupply g
    let η : ℝ := ε / 3
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) (fun _ => 1 / 2) k).center
      E.IsWeakApproxEquilibrium (1 + ε) (fun g => pk g / E.totalSupply g) := by
  intro Z' η R
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  obtain ⟨hray', hu_nn', hd', hZ'_eq, hsup', hH', hW', hWGS', hcont'⟩ :=
    E.unitRescale_wgs_transfer hW hray hu_nn hd hZ_eq hH hWalras hWGS hcont
  obtain ⟨k, hk_le, -, hk_approx⟩ := exists_ellipsoid_isWeakApproxEquilibrium_phantom
    hray' hu_nn' hd' hZ'_eq hsup' hH' hW' hWGS' hcont' hη0 hη1 hη0 hη1 hN
  refine ⟨k, hk_le, ?_⟩
  have hM' := E.unitRescale.isWeakApproxEquilibrium_of_withPhantomTrader hsup' hu_nn' hη0.le
    hk_approx
  exact ((E.isWeakApproxEquilibrium_unitRescale_iff hW ((1 + η) * (1 + η)) _).1 hM').mono
    (by dsimp only [η]; nlinarith) hu_nn

/-- Direct instantiation of the `O(|G|^2 log(|G| / ε))` ellipsoid solver for any positively
supplied `CobbDouglasExchangeMarket` ([CodenottiVaradarajan2007], Section 6.7, p. 156). -/
theorem CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hW : ∀ g, 0 < E.toExchangeMarket.totalSupply g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) /
        wgsEllipsoidRadius (Fintype.card G) (ε / 3) (ε / 3)) < N) :
    let W := E.toExchangeMarket.totalSupply
    let Z' : (G → ℝ) → G → ℝ := fun p g => E.excessDemandFn (fun l => p l / W l) g / W g
    let η : ℝ := ε / 3
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) (fun _ => 1 / 2) k).center
      E.toExchangeMarket.IsWeakApproxEquilibrium (1 + ε) (fun g => pk g / W g) :=
  exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle hW
    E.isRayConcave_toExchangeMarket_utility
    (fun i _ hb => E.toExchangeMarket_utility_nonneg i hb)
    (fun _ hq i => E.cobbDouglasDemand_mem_toExchangeMarket_demandSet hq i)
    (fun _ _ g => by simp only [E.excessDemandFn_eq, cobbDouglasDemand_apply])
    E.isHomogeneousDegZero_excessDemandFn E.satisfiesWalrasLaw_excessDemandFn
    E.isWeakGrossSubstitutes_excessDemandFn E.continuousOn_excessDemandFn hε0 hε1 hN

end EllipsoidWGS

end Cslib.GameTheory.Market
