/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Fiber splitting, quotients, and exact multiplicities of divisor canonical products

For a divisor-indexed canonical product `divisorCanonicalProduct m f U` (defined in
`CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct`), this file isolates the
finite fiber over any point `z₀ : ℂ`, splits the product into its finite fiber factor and a
complementary canonical product, proves locally uniform quotient convergence away from `z₀`,
establishes a global entire factorization `Φ z = (z - z₀) ^ k * (complement z * u z)` (yielding the
removable-singularity holomorphic extension across `z₀` with nonzero limit), and characterizes the
analytic order of `divisorCanonicalProduct m f U` at `z₀ : ℂ` as `(divisorFiber f U z₀).card`.
Because `DivisorZeroIndex₀` uses `.toNat` (dropping negative divisor orders at meromorphic poles),
matching `analyticOrderAt` with `f` requires `AnalyticOnNhd ℂ f U`, `z₀ ∈ U \ {0}`, and
`analyticOrderAt f z₀ ≠ ⊤`; when `f` vanishes identically near `z₀`, only the `.toNat`-valued
`analyticOrderNatAt` agrees (both giving `0`), while global vanishing `f ≡ 0` on `U` makes the
canonical product `1`. These local quotient and
multiplicity results, together with sphere zero-avoidance (which takes a positive radius missing
all indexed norms rather than asserting existence of such circles), do not construct the global
quotient `F / Φ` or its growth bound (corresponding to the local setup
`Φ(x) = ∏ (1 - x / x_p) e^{Q_E(x / x_p)}` in [Hadamard1893] Part II §28 eq. (35), pp. 203–204,
supporting the zero-free quotient step `F / Φ` in Part II §28 p. 204 and §32 pp. 208–209).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.LocallyUniformLimit`, `DivisorUnits`,
`DivisorFiber`, `DivisorComplement`, `DivisorPartialProductFactor`, `DivisorQuotientConvergence`,
`DivisorQuotientRemovable`, and `Divisor`), simplifying the multiplicity and removable-singularity
proofs via the global fiber–complement factorization and the explicit elementary-factor quotient
`E_m(z / z₀) = (z - z₀) * (-z₀⁻¹ * exp (partialLogSum m (z / z₀)))`.

## Main definitions

* `Cslib.ForMathlib.Complex.divisorFiber`: the `Finset` of `DivisorZeroIndex₀ f U` indices lying
  over `z₀`.
* `Cslib.ForMathlib.Complex.divisorPartialProduct`: finite partial product of Weierstrass factors
  over a `Finset` of divisor indices.
* `Cslib.ForMathlib.Complex.divisorComplementCanonicalProduct`: the canonical product with all
  factors on the fiber over `z₀` replaced by `1`.

## Main results

* `Cslib.ForMathlib.Complex.card_divisorFiber_eq_analyticOrderNatAt`: for `z₀ ∈ U \ {0}`, the
  fiber cardinality equals `analyticOrderNatAt f z₀`.
* `Cslib.ForMathlib.Complex.divisorCanonicalProduct_eq_fiber_mul_complement`: global splitting of
  `divisorCanonicalProduct` into its fiber product and complement canonical product.
* `Cslib.ForMathlib.Complex.exists_differentiable_divisorCanonicalProduct_eq_pow_mul`: global
  entire factorization factoring out `(z - z₀) ^ (divisorFiber f U z₀).card` with a nonzero
  remaining factor at `z₀`.
* `Cslib.ForMathlib.Complex.tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub`: locally
  uniform convergence of partial-product quotients on `{z₀}ᶜ`.
* `Cslib.ForMathlib.Complex.differentiable_update_limUnder_divisorCanonicalProduct_div_pow`:
  updating `divisorCanonicalProduct m f U z / (z - z₀) ^ k` at `z₀` by its punctured limit yields
  an entire function (nonzero at `z₀` by
  `Cslib.ForMathlib.Complex.limUnder_divisorCanonicalProduct_div_pow_ne_zero`).
* `Cslib.ForMathlib.Complex.analyticOrderAt_divisorCanonicalProduct` and
  `Cslib.ForMathlib.Complex.analyticOrderAt_divisorCanonicalProduct_eq`: under summability `h_sum`,
  exact zero-multiplicity matching with `divisorFiber` (for arbitrary `f`, `U`, `z₀`) and with `f`
  (assuming `AnalyticOnNhd ℂ f U`, `z₀ ∈ U \ {0}`, and `analyticOrderAt f z₀ ≠ ⊤`), while
  `Cslib.ForMathlib.Complex.analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt` (also
  assuming `h_sum`) drops the finite-order guard via `.toNat`, so when `f` vanishes identically
  near `z₀` only `analyticOrderNatAt` agrees (and global vanishing `f ≡ 0` on `U` gives canonical
  product `1`).
* `Cslib.ForMathlib.Complex.no_zero_on_sphere_of_forall_val_norm_ne`: a nontrivial entire function
  has no zeros on a given positive-radius sphere avoiding all norms of
  `DivisorZeroIndex₀ f Set.univ` (without asserting existence of such circles).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Cslib.ForMathlib.Complex

/-! ## Fiber over a point -/

/-- The finite set of nonzero divisor indices of `f` on `U` lying over `z₀`. -/
def divisorFiber (f : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Finset (DivisorZeroIndex₀ f U) :=
  open scoped Classical in
  if hz₀ : z₀ = 0 then ∅
  else (Finset.range (MeromorphicOn.divisor f U z₀).toNat).attach.map
    ⟨fun i => ⟨z₀, hz₀, i.val, Finset.mem_range.mp i.property⟩,
      fun _ _ h => Subtype.ext (congrArg DivisorZeroIndex₀.idx h)⟩

/-- Membership in `divisorFiber f U z₀` characterizes indices with underlying point `z₀`. -/
@[simp]
theorem mem_divisorFiber (f : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) (p : DivisorZeroIndex₀ f U) :
    p ∈ divisorFiber f U z₀ ↔ p.val = z₀ := by
  classical
  unfold divisorFiber
  split_ifs with hz₀
  · simp [hz₀, p.ne_zero]
  · simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun ⟨_, _, h⟩ => (congrArg DivisorZeroIndex₀.val h).symm,
      fun hp => ⟨p.idx, hp ▸ p.idx_lt, DivisorZeroIndex₀.ext hp.symm rfl⟩⟩

/-- The fiber over `0` is empty because `DivisorZeroIndex₀` excludes the origin. -/
@[simp]
theorem divisorFiber_zero (f : ℂ → ℂ) (U : Set ℂ) : divisorFiber f U 0 = ∅ := by
  simp [divisorFiber]

/-- For `z₀ ≠ 0`, the cardinality of `divisorFiber f U z₀` equals
`(MeromorphicOn.divisor f U z₀).toNat`. -/
theorem card_divisorFiber (f : ℂ → ℂ) (U : Set ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorFiber f U z₀).card = (MeromorphicOn.divisor f U z₀).toNat := by
  simp [divisorFiber, hz₀]

/-- For `f` analytic on `U` and `z₀ ∈ U \ {0}`, the fiber cardinality equals
`analyticOrderNatAt f z₀` (both are `0` if `f` vanishes identically near `z₀`). -/
theorem card_divisorFiber_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : z₀ ≠ 0) :
    (divisorFiber f U z₀).card = analyticOrderNatAt f z₀ := by
  rw [card_divisorFiber f U hz₀, divisor_eq_analyticOrderNatAt hf hz₀U, Int.toNat_natCast]

/-! ## Partial products and complement canonical product -/

/-- Finite partial product of Weierstrass factors indexed by `s : Finset (DivisorZeroIndex₀ f U)`.
-/
def divisorPartialProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (s : Finset (DivisorZeroIndex₀ f U)) (z : ℂ) : ℂ :=
  ∏ p ∈ s, weierstrassFactor m (z / p.val)

/-- Defining formula for `divisorPartialProduct`. -/
theorem divisorPartialProduct_def (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (s : Finset (DivisorZeroIndex₀ f U)) (z : ℂ) :
    divisorPartialProduct m f U s z = ∏ p ∈ s, weierstrassFactor m (z / p.val) := by
  simp only [divisorPartialProduct]

/-- Every partial product of divisor-indexed Weierstrass factors is entire. -/
@[fun_prop]
theorem differentiable_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (s : Finset (DivisorZeroIndex₀ f U)) :
    Differentiable ℂ (divisorPartialProduct m f U s) := by
  exact (by fun_prop : Differentiable ℂ fun z => ∏ p ∈ s, weierstrassFactor m (z / p.val))

/-- The partial product over `divisorFiber f U z₀` collapses to a power of a single elementary
factor. -/
theorem divisorPartialProduct_fiber_eq_pow (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z₀ z : ℂ) :
    divisorPartialProduct m f U (divisorFiber f U z₀) z =
      weierstrassFactor m (z / z₀) ^ (divisorFiber f U z₀).card := by
  rw [divisorPartialProduct_def, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun p hp => by rw [(mem_divisorFiber f U z₀ p).mp hp]

/-- The divisor-indexed canonical product with all indices in the fiber over `z₀` replaced by `1`.
-/
def divisorComplementCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z₀ z : ℂ) : ℂ :=
  open scoped Classical in
  ∏' p : DivisorZeroIndex₀ f U, if p.val = z₀ then 1 else weierstrassFactor m (z / p.val)

/-- Defining infinite-product formula for `divisorComplementCanonicalProduct`. -/
theorem divisorComplementCanonicalProduct_def (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z₀ z : ℂ)
    [DecidablePred fun p : DivisorZeroIndex₀ f U => p.val = z₀] :
    divisorComplementCanonicalProduct m f U z₀ z =
      ∏' p : DivisorZeroIndex₀ f U, if p.val = z₀ then 1 else weierstrassFactor m (z / p.val) := by
  unfold divisorComplementCanonicalProduct
  exact tprod_congr fun _ => by split_ifs <;> rfl

/-- Uniform convergence on compact sets of `divisorComplementCanonicalProduct`. -/
theorem hasProdUniformlyOn_divisorComplementCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U K : Set ℂ}
    (z₀ : ℂ) (hK : IsCompact K)
    [DecidablePred fun p : DivisorZeroIndex₀ f U => p.val = z₀]
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : DivisorZeroIndex₀ f U) z =>
        if p.val = z₀ then 1 else weierstrassFactor m (z / p.val))
      (divisorComplementCanonicalProduct m f U z₀) K := by
  rw [funext fun z => divisorComplementCanonicalProduct_def m f U z₀ z]
  refine hasProdUniformlyOn_weierstrassFactor_of_eventually_eq hK h_sum (·.ne_zero) (fun p => by
    split_ifs
    · exact continuousOn_const
    · exact (by fun_prop : Differentiable ℂ fun z =>
        weierstrassFactor m (z / p.val)).continuous.continuousOn) ?_
  filter_upwards [(divisorFiber f U z₀).finite_toSet.eventually_cofinite_notMem] with p hp z _
  simp [mt (mem_divisorFiber f U z₀ p).mpr hp]

/-- Locally uniform convergence on `ℂ` of `divisorComplementCanonicalProduct`. -/
theorem hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct {m : ℕ} {f : ℂ → ℂ}
    {U : Set ℂ} (z₀ : ℂ) [DecidablePred fun p : DivisorZeroIndex₀ f U => p.val = z₀]
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : DivisorZeroIndex₀ f U) z =>
        if p.val = z₀ then 1 else weierstrassFactor m (z / p.val))
      (divisorComplementCanonicalProduct m f U z₀) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK =>
    hasProdUniformlyOn_divisorComplementCanonicalProduct z₀ hK h_sum

/-- The complement canonical product is entire under inverse-power summability. -/
@[fun_prop]
theorem differentiable_divisorComplementCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (z₀ : ℂ) (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (divisorComplementCanonicalProduct m f U z₀) := by
  classical
  refine differentiableOn_univ.mp <|
    (hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct z₀ h_sum).differentiableOn
      (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => ?_) isOpen_univ
  split_ifs
  · exact differentiableOn_const 1
  · fun_prop

/-- Under inverse-power summability, `divisorComplementCanonicalProduct m f U z₀` vanishes at `z`
if and only if `z ≠ z₀` and some `DivisorZeroIndex₀ f U` lies over `z` (in particular, it never
vanishes at `z₀`). -/
theorem divisorComplementCanonicalProduct_eq_zero_iff {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ} {z₀ z : ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    divisorComplementCanonicalProduct m f U z₀ z = 0 ↔
      z ≠ z₀ ∧ ∃ p : DivisorZeroIndex₀ f U, p.val = z := by
  classical
  rw [divisorComplementCanonicalProduct_def]
  refine ⟨fun hz0 => by_contra fun h =>
    tprod_ne_zero_of_eventually_eq_weierstrassFactor h_sum (·.ne_zero) z (fun p => by
      split_ifs with hp
      · exact one_ne_zero
      · exact (weierstrassFactor_div_eq_zero_iff m p.ne_zero).not.2 fun hzp =>
          h ⟨hzp ▸ hp, p, hzp.symm⟩) (by
      filter_upwards [(divisorFiber f U z₀).finite_toSet.eventually_cofinite_notMem] with p hp
      simp [mt (mem_divisorFiber f U z₀ p).mpr hp]) hz0,
    fun ⟨hzne, p, hp⟩ => tprod_of_exists_eq_zero ⟨p, by simp [hp, hzne, hp ▸ p.ne_zero]⟩⟩

/-- Global fiber–complement splitting of `divisorCanonicalProduct`. -/
theorem divisorCanonicalProduct_eq_fiber_mul_complement {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) (z₀ z : ℂ) :
    divisorCanonicalProduct m f U z =
      divisorPartialProduct m f U (divisorFiber f U z₀) z *
        divisorComplementCanonicalProduct m f U z₀ z := by
  classical
  have hfib : HasProd
      (fun p : DivisorZeroIndex₀ f U => if p.val = z₀ then weierstrassFactor m (z / p.val) else 1)
      (divisorPartialProduct m f U (divisorFiber f U z₀) z) := by
    rw [divisorPartialProduct_def, ← Finset.prod_congr rfl fun p hp =>
      ite_eq_left ((mem_divisorFiber f U z₀ p).mp hp)]
    exact hasProd_prod_of_ne_finset_one fun p hp =>
      ite_eq_right (mt (mem_divisorFiber f U z₀ p).mpr hp)
  have hcomp := (hasProdUniformlyOn_divisorComplementCanonicalProduct z₀ isCompact_singleton
    h_sum).hasProd (mem_singleton z)
  rw [divisorCanonicalProduct_def]
  refine HasProd.tprod_eq ?_
  convert hfib.mul hcomp using 1
  ext p
  split_ifs <;> simp

/-! ## Global factorization, quotient convergence, and removable singularity -/

/-- Factoring out `(z - z₀) ^ (divisorFiber f U z₀).card` globally from `divisorCanonicalProduct`:
there is a zero-free-at-`z₀` entire function `u` with
`divisorCanonicalProduct m f U z =`
`(z - z₀) ^ k * (divisorComplementCanonicalProduct m f U z₀ z * u z)` for all `z : ℂ`. -/
theorem exists_differentiable_divisorCanonicalProduct_eq_pow_mul {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) (z₀ : ℂ) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ u z₀ ≠ 0 ∧ ∀ z : ℂ,
      divisorCanonicalProduct m f U z =
        (z - z₀) ^ (divisorFiber f U z₀).card *
          (divisorComplementCanonicalProduct m f U z₀ z * u z) := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    refine ⟨fun _ => 1, differentiable_const 1, one_ne_zero, fun z => ?_⟩
    simp [divisorCanonicalProduct_eq_fiber_mul_complement h_sum 0 z, divisorPartialProduct_def]
  · refine ⟨fun z => (-z₀⁻¹ * Complex.exp (partialLogSum m (z / z₀))) ^ (divisorFiber f U z₀).card,
      by fun_prop,
      pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz₀)) (Complex.exp_ne_zero _)),
      fun z => ?_⟩
    rw [divisorCanonicalProduct_eq_fiber_mul_complement h_sum z₀ z,
      divisorPartialProduct_fiber_eq_pow,
      show weierstrassFactor m (z / z₀) =
          (z - z₀) * (-z₀⁻¹ * Complex.exp (partialLogSum m (z / z₀))) by
        rw [weierstrassFactor_def]
        field_simp [hz₀]
        ring,
      mul_pow]
    ring

/-- On any compact set avoiding `z₀`, the partial-product quotients
`divisorPartialProduct m f U s z / (z - z₀) ^ k` converge uniformly to
`divisorCanonicalProduct m f U z / (z - z₀) ^ k`. -/
theorem tendstoUniformlyOn_divisorPartialProduct_div_pow_sub {m : ℕ} {f : ℂ → ℂ} {U K : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) (hK : IsCompact K) (hKz : z₀ ∉ K) :
    TendstoUniformlyOn
      (fun s z => divisorPartialProduct m f U s z / (z - z₀) ^ k)
      (fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ k) Filter.atTop K := by
  have hunif := Metric.tendstoUniformlyOn_iff.1 <| hasProdUniformlyOn_iff_tendstoUniformlyOn.1
    (hasProdUniformlyOn_divisorCanonicalProduct hK h_sum)
  have hcont : ContinuousOn (fun z : ℂ => ((z - z₀) ^ k)⁻¹) K :=
    (by fun_prop : ContinuousOn (fun z : ℂ => (z - z₀) ^ k) K).inv₀ fun z hz =>
      pow_ne_zero k (sub_ne_zero.mpr fun h => hKz (h ▸ hz))
  obtain ⟨C, hCpos, hC⟩ := (hK.image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hunif (ε / C) (div_pos hε hCpos)] with s hs z hz
  rw [dist_eq_norm, ← sub_div, norm_div, div_eq_mul_inv, ← norm_inv]
  refine (mul_le_mul_of_nonneg_left (hC _ ⟨z, hz, rfl⟩) (norm_nonneg (_ : ℂ))).trans_lt ?_
  exact (mul_lt_mul_of_pos_right
    (dist_eq_norm (divisorCanonicalProduct m f U z) (divisorPartialProduct m f U s z) ▸ hs z hz)
    hCpos).trans_eq (div_mul_cancel₀ ε hCpos.ne')

/-- Locally uniform convergence of partial-product quotients on the punctured plane `{z₀}ᶜ`. -/
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub {m : ℕ} {f : ℂ → ℂ}
    {U : Set ℂ} (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s z => divisorPartialProduct m f U s z / (z - z₀) ^ k)
      (fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ k) Filter.atTop ({z₀}ᶜ) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isClosed_singleton.isOpen_compl).2
    fun _ hKsub hK =>
    tendstoUniformlyOn_divisorPartialProduct_div_pow_sub h_sum z₀ k hK fun hz => hKsub hz rfl

private lemma exists_update_limUnder_eq_entire {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) (z₀ : ℂ) :
    let q₀ : ℂ → ℂ :=
      fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q z₀ ≠ 0 ∧
      limUnder (𝓝[≠] z₀) q₀ = q z₀ ∧ Function.update q₀ z₀ (limUnder (𝓝[≠] z₀) q₀) = q := by
  intro q₀
  obtain ⟨u, hu_diff, hu0, hfac⟩ :=
    exists_differentiable_divisorCanonicalProduct_eq_pow_mul h_sum z₀
  let q : ℂ → ℂ := fun z => divisorComplementCanonicalProduct m f U z₀ z * u z
  have hq_diff : Differentiable ℂ q :=
    (differentiable_divisorComplementCanonicalProduct z₀ h_sum).mul hu_diff
  have hne : ∀ z ≠ z₀, q₀ z = q z := fun z hz => by
    dsimp only [q₀, q]
    rw [hfac z, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  have hlim : limUnder (𝓝[≠] z₀) q₀ = q z₀ :=
    (hq_diff.continuous.continuousAt.continuousWithinAt.tendsto.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => (hne z hz).symm)).limUnder_eq
  exact ⟨q, hq_diff,
    mul_ne_zero ((divisorComplementCanonicalProduct_eq_zero_iff h_sum).not.2 fun h => h.1 rfl) hu0,
    hlim, funext fun z => by
      by_cases hz : z = z₀
      · simp [hz, hlim]
      · rw [Function.update_of_ne hz, hne z hz]⟩

/-- Removable singularity: updating
`divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card` at `z₀` by its
punctured limit produces an entire function. -/
theorem differentiable_update_limUnder_divisorCanonicalProduct_div_pow {m : ℕ} {f : ℂ → ℂ}
    {U : Set ℂ} (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    Differentiable ℂ (Function.update
      (fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card) z₀
      (limUnder (𝓝[≠] z₀)
        (fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card))) := by
  obtain ⟨_, hq_diff, _, _, heq⟩ := exists_update_limUnder_eq_entire h_sum z₀
  rwa [heq]

/-- The punctured limit at `z₀` of
`divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card` is nonzero. -/
theorem limUnder_divisorCanonicalProduct_div_pow_ne_zero {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) (z₀ : ℂ) :
    limUnder (𝓝[≠] z₀)
      (fun z => divisorCanonicalProduct m f U z / (z - z₀) ^ (divisorFiber f U z₀).card) ≠ 0 := by
  obtain ⟨_, _, hq0, hlim, _⟩ := exists_update_limUnder_eq_entire h_sum z₀
  rwa [hlim]

/-! ## Exact zero multiplicity and sphere avoidance -/

/-- The analytic order of a finite partial product at `z₀` counts the indices in `s` lying over
`z₀`. -/
theorem analyticOrderAt_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (s : Finset (DivisorZeroIndex₀ f U)) (z₀ : ℂ)
    [DecidablePred fun p : DivisorZeroIndex₀ f U => p.val = z₀] :
    analyticOrderAt (divisorPartialProduct m f U s) z₀ =
      ((s.filter fun p => p.val = z₀).card : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [(funext fun _ => by simp [divisorPartialProduct_def] :
      divisorPartialProduct m f U ∅ = fun _ => 1)]
  | insert p s hp ih =>
    have hfp : AnalyticAt ℂ (fun z => weierstrassFactor m (z / p.val)) z₀ :=
      (by fun_prop : Differentiable ℂ _).analyticAt z₀
    rw [show divisorPartialProduct m f U (insert p s) =
          (fun z => weierstrassFactor m (z / p.val)) * divisorPartialProduct m f U s from
        funext fun z => by simp [divisorPartialProduct_def, Finset.prod_insert hp],
      analyticOrderAt_mul hfp ((differentiable_divisorPartialProduct m f U s).analyticAt z₀),
      ih, Finset.filter_insert]
    split_ifs with heq
    · subst heq
      rw [analyticOrderAt_weierstrassFactor_div_self m p.ne_zero,
        Finset.card_insert_of_notMem fun h => hp (Finset.mem_filter.mp h).1, Nat.cast_add,
        Nat.cast_one, add_comm]
    · rw [hfp.analyticOrderAt_eq_zero.2
        ((weierstrassFactor_div_eq_zero_iff m p.ne_zero).not.2 (Ne.symm heq)), zero_add]

/-- The analytic order of `divisorCanonicalProduct m f U` at any `z₀ : ℂ` equals the cardinality of
`divisorFiber f U z₀`. -/
theorem analyticOrderAt_divisorCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) (z₀ : ℂ) :
    analyticOrderAt (divisorCanonicalProduct m f U) z₀ = ((divisorFiber f U z₀).card : ℕ∞) := by
  classical
  have hcomp := (differentiable_divisorComplementCanonicalProduct z₀ h_sum).analyticAt z₀
  rw [show divisorCanonicalProduct m f U =
        divisorPartialProduct m f U (divisorFiber f U z₀) *
          divisorComplementCanonicalProduct m f U z₀ from
      funext (divisorCanonicalProduct_eq_fiber_mul_complement h_sum z₀),
    analyticOrderAt_mul
      ((differentiable_divisorPartialProduct m f U (divisorFiber f U z₀)).analyticAt z₀) hcomp,
    analyticOrderAt_divisorPartialProduct,
    Finset.filter_true_of_mem fun p hp => (mem_divisorFiber f U z₀ p).mp hp,
    hcomp.analyticOrderAt_eq_zero.2
      ((divisorComplementCanonicalProduct_eq_zero_iff h_sum).not.2 fun h => h.1 rfl),
    add_zero]

/-- On `U \ {0}`, `analyticOrderNatAt` of `divisorCanonicalProduct m f U` agrees with
`analyticOrderNatAt f` (note that `analyticOrderNatAt` maps `⊤` to `0`; see
`analyticOrderAt_divisorCanonicalProduct_eq` for the `ℕ∞`-valued statement). -/
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt {m : ℕ} {f : ℂ → ℂ}
    {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : z₀ ≠ 0) :
    analyticOrderNatAt (divisorCanonicalProduct m f U) z₀ = analyticOrderNatAt f z₀ := by
  rw [analyticOrderNatAt, analyticOrderAt_divisorCanonicalProduct h_sum z₀, ENat.toNat_natCast,
    card_divisorFiber_eq_analyticOrderNatAt hf hz₀U hz₀]

/-- At any `z₀ ∈ U \ {0}` where `f` is not locally identically zero, `divisorCanonicalProduct` has
the exact same `ℕ∞`-valued analytic order as `f`. -/
theorem analyticOrderAt_divisorCanonicalProduct_eq {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : z₀ ≠ 0) (hne : analyticOrderAt f z₀ ≠ ⊤) :
    analyticOrderAt (divisorCanonicalProduct m f U) z₀ = analyticOrderAt f z₀ := by
  rw [analyticOrderAt_divisorCanonicalProduct h_sum z₀,
    card_divisorFiber_eq_analyticOrderNatAt hf hz₀U hz₀, Nat.cast_analyticOrderNatAt hne]

/-- An analytic function on a preconnected domain that does not vanish identically there has finite
analytic order at every point of the domain. -/
theorem analyticOrderAt_ne_top_of_exists_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U)
    (hnot : ∃ z ∈ U, f z ≠ 0) {z : 𝕜} (hz : z ∈ U) :
    analyticOrderAt f z ≠ ⊤ :=
  let ⟨z₁, hz₁U, hz₁⟩ := hnot
  hf.analyticOrderAt_ne_top_of_isPreconnected hU hz₁U hz
    ((hf z₁ hz₁U).analyticOrderAt_eq_zero.2 hz₁ ▸ ENat.zero_ne_top)

/-- Every nonzero zero of finite analytic order of an analytic function `f` on `U` is witnessed by
an element of `DivisorZeroIndex₀ f U`. -/
theorem exists_divisorZeroIndex₀_of_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {u : ℂ} (huU : u ∈ U) (hu0 : u ≠ 0) (hne : analyticOrderAt f u ≠ ⊤) (hfu : f u = 0) :
    ∃ p : DivisorZeroIndex₀ f U, p.val = u := by
  refine ⟨⟨u, hu0, 0, ?_⟩, rfl⟩
  rw [divisor_eq_analyticOrderNatAt hf huU, Int.toNat_natCast]
  exact Nat.pos_of_ne_zero fun h0 => ((hf u huU).analyticOrderAt_eq_zero.1 <| by
    rw [← Nat.cast_analyticOrderNatAt hne, h0, Nat.cast_zero]) hfu

/-- A nontrivial entire function has no zeros on a positive-radius sphere whose radius avoids the
norms of all indices in `DivisorZeroIndex₀ f Set.univ`. -/
theorem no_zero_on_sphere_of_forall_val_norm_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) {r : ℝ} (hr : 0 < r)
    (havoid : ∀ p : DivisorZeroIndex₀ f Set.univ, r ≠ ‖p.val‖) {u : ℂ} (hu : ‖u‖ = r) :
    f u ≠ 0 := by
  intro hfu
  have hfan := hf.differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨p, hp⟩ := exists_divisorZeroIndex₀_of_eq_zero hfan (mem_univ u)
    (fun h => hr.ne' (by simpa [h] using hu.symm))
    (analyticOrderAt_ne_top_of_exists_ne_zero hfan isPreconnected_univ
      (hnot.imp fun _ hz => ⟨mem_univ _, hz⟩) (mem_univ u)) hfu
  exact havoid p (hp ▸ hu.symm)

private example : (divisorFiber (fun z : ℂ => (z - 1) ^ 2) Set.univ 1).card = 2 := by
  have hm : MeromorphicOn (fun z : ℂ => z - 1) Set.univ :=
    ((differentiable_id.sub_const 1).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  rw [card_divisorFiber _ _ one_ne_zero]
  have h1 := congrArg (fun d => d (1 : ℂ)) (MeromorphicOn.divisor_pow hm 2)
  have hdiv : MeromorphicOn.divisor (fun z : ℂ => (z - 1) ^ 2) Set.univ 1 = 2 := by
    simpa [Pi.pow_def, MeromorphicOn.divisor_sub_const_self (mem_univ (1 : ℂ))] using h1
  simp [hdiv]

private example :
    analyticOrderAt (divisorCanonicalProduct 0 (fun z : ℂ => (z - 1) ^ 2) Set.univ) 1 = 2 := by
  have hm : MeromorphicOn (fun z : ℂ => z - 1) Set.univ :=
    ((differentiable_id.sub_const 1).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hdiv : ∀ z : ℂ, MeromorphicOn.divisor (fun w : ℂ => (w - 1) ^ 2) Set.univ z =
      if z = 1 then 2 else 0 := fun z => by
    have hz := congrArg (fun d => d z) (MeromorphicOn.divisor_pow hm 2)
    split_ifs with h1
    · subst h1
      simpa [Pi.pow_def, MeromorphicOn.divisor_sub_const_self (mem_univ (1 : ℂ))] using hz
    · simpa [Pi.pow_def, MeromorphicOn.divisor_sub_const_of_ne (U := Set.univ) h1] using hz
  have hsum : Summable (fun p : DivisorZeroIndex₀ (fun z : ℂ => (z - 1) ^ 2) Set.univ =>
      ‖p.val‖⁻¹ ^ (0 + 1)) := by
    have huniv : (Set.univ : Set (DivisorZeroIndex₀ (fun z : ℂ => (z - 1) ^ 2) Set.univ)).Finite :=
      (DivisorZeroIndex₀.finite_norm_le (f := fun z : ℂ => (z - 1) ^ 2) (B := 1)
        (subset_univ _)).subset fun p _ => by
        by_cases hp : p.val = 1
        · simp [hp]
        · exact False.elim (p.divisor_ne_zero (by simp [hdiv, hp]))
    have : Finite (DivisorZeroIndex₀ (fun z : ℂ => (z - 1) ^ 2) Set.univ) :=
      Set.finite_univ_iff.mp huniv
    exact Summable.of_finite
  rw [analyticOrderAt_divisorCanonicalProduct hsum 1, card_divisorFiber _ _ one_ne_zero, hdiv 1]
  norm_num

end Cslib.ForMathlib.Complex
