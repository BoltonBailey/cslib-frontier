/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenZeroPatterns.RealComponents
import CslibFrontier.Foundations.AlgebraicGeometry.AlgebraicSard
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Zero-Log Warren Real Polynomial Strict Sign-Pattern Bounds

Upper bounds on the number of strict sign patterns realized by `m` real multivariate polynomials of
total degree at most `d` in `n` variables, following H. E. Warren (*Trans. AMS* 1968).

## Main results

* `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_le`: exact truncated binomial bound
  `#𝒮 ≤ 1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k`
  for all `n, m, d : ℕ`.
* `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_closed_le`: closed-form zero-log
  bound `(#𝒮 : ℝ) ≤ 2 * (2 * exp 1 * (2 * d + 1) * m / n) ^ n` for `1 ≤ n ≤ m` and `2 ≤ d`.

## Implementation notes

The proof combines three ingredients from sibling submodules without homology or Morse theory:

1. **Regular shifts (`MvPolynomial.exists_regular_shift`):** perturbing each `±P i` by tiny regular
   constants `εp i, εm i ∈ (δ / 4, 3 * δ / 8)` and choosing a regular ball radius `R` guarantees
   transversality on every intersection of shifted walls and the sphere `∂B_R`.
2. **Compact critical loci and first-order descent (`IsCritInt`, `IsCritBdry`,
   `exists_zero_in_connectedComponentIn_tube`):** compactness of the interior and boundary
   gradient-dependence loci yields a uniform tube width `τ > 0` such that every connected component
   of a `k`-wall tube (`1 ≤ k ≤ n`) descends to a common zero in `B_R`, bounding its components via
   `compBound_variety_inter_ball`.
3. **Pascal double-tube induction (`compBound_warren_pascal`):** iterating `doubleTube_compBound`
   over the `m` walls accumulates the truncated binomial sum via `pascal_warren_sum`.

## Scope

**REFEREE WATCH:** AI-agent assisted formalization, NOT human peer review; human mathematician
referee review REQUIRED before external citation; internal literature locators not verified
offline.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open Finset WarrenZeroPatterns
open scoped BigOperators

/-! ### Linear algebra, calculus, and Pascal-sum helpers -/

section LinearAndCalculusHelpers

/-- If the rows `w : ι → Fin n → ℝ` are linearly independent over `ℝ`, then the linear map
`v ↦ (a ↦ ∑ j, w a j * v j)` is surjective. -/
private lemma exists_dot_eq_of_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Fin n → ℝ)
    (hli : ∀ c : ι → ℝ, (∀ j : Fin n, ∑ a : ι, c a * w a j = 0) → ∀ a : ι, c a = 0)
    (rhs : ι → ℝ) :
    ∃ v : Fin n → ℝ, ∀ a : ι, ∑ j : Fin n, w a j * v j = rhs a := by
  let M : Matrix ι (Fin n) ℝ := Matrix.of w
  have hinj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    funext a
    refine hli c (fun j => ?_) a
    have hj := congrFun hc j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hj
    have hcomm : (∑ b : ι, c b * w b j) = ∑ b : ι, w b j * c b :=
      Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hcomm]
    exact hj
  have hrankT : M.transpose.rank = Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hrank : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (ι → ℝ) := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose M, hrankT, Module.finrank_pi]
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  have hmem : rhs ∈ LinearMap.range M.mulVecLin := by
    rw [htop]
    trivial
  obtain ⟨v, hv⟩ := hmem
  refine ⟨v, fun a => ?_⟩
  have ha := congrFun hv a
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M] using ha

/-- Normalizing a nonzero finite real vector by its `ℓ∞`-norm yields a positive scale `Lmax`
achieving `|coeff a₁ / Lmax| = 1` and `|coeff a / Lmax| ≤ 1` everywhere. -/
private lemma exists_unit_norm_scaling {ι : Type*} [Finite ι] (coeff : ι → ℝ)
    (hne : ¬ ∀ a : ι, coeff a = 0) :
    ∃ (Lmax : ℝ) (a₁ : ι), 0 < Lmax ∧ |coeff a₁ / Lmax| = 1 ∧
      ∀ a : ι, |coeff a / Lmax| ≤ 1 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  push Not at hne
  obtain ⟨a₀, ha₀⟩ := hne
  have huniv : (Finset.univ : Finset ι).Nonempty := ⟨a₀, Finset.mem_univ a₀⟩
  let Lmax : ℝ := Finset.univ.sup' huniv fun a : ι => |coeff a|
  have hLmax_pos : 0 < Lmax :=
    lt_of_lt_of_le (abs_pos.mpr ha₀)
      (Finset.le_sup' (fun a : ι => |coeff a|) (Finset.mem_univ a₀))
  obtain ⟨a₁, _, ha₁_eq⟩ := Finset.exists_mem_eq_sup' huniv (fun a : ι => |coeff a|)
  refine ⟨Lmax, a₁, hLmax_pos, ?_, fun a => ?_⟩
  · rw [abs_div, abs_of_pos hLmax_pos, ← ha₁_eq, div_self (ne_of_gt hLmax_pos)]
  · rw [abs_div, abs_of_pos hLmax_pos, div_le_one hLmax_pos]
    exact Finset.le_sup' (fun b : ι => |coeff b|) (Finset.mem_univ a)

/-- A continuous real function satisfying `f 0 < c` stays strictly below `c` on some `[0, t]`. -/
private lemma exists_pos_forall_Icc_lt {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hf0 : f 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, f u < c := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hf continuous_const).mem_nhds hf0)
  refine ⟨r / 2, by linarith, fun u ⟨hu0, hur⟩ => hr ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu0]
  linarith

/-- The closed Euclidean ball `{x : Fin n → ℝ | ∑ j, x j ^ 2 ≤ R}` is convex. -/
private lemma convex_closedBall_sq {n : ℕ} (R : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 ≤ R} := by
  intro x hx y hy a b ha hb hab
  change ∑ j : Fin n, (a * x j + b * y j) ^ 2 ≤ R
  have hterm : ∀ j : Fin n, (a * x j + b * y j) ^ 2 ≤ a * x j ^ 2 + b * y j ^ 2 := by
    intro j
    have hsq : 0 ≤ a * b * (x j - y j) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * x j ^ 2 + b * y j ^ 2 - (a * x j + b * y j) ^ 2 =
        a * b * (x j - y j) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    linarith
  calc ∑ j : Fin n, (a * x j + b * y j) ^ 2
      ≤ ∑ j : Fin n, (a * x j ^ 2 + b * y j ^ 2) := Finset.sum_le_sum fun j _ => hterm j
    _ = a * (∑ j : Fin n, x j ^ 2) + b * (∑ j : Fin n, y j ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

/-- The closed Euclidean ball `{x : Fin n → ℝ // ∑ j, x j ^ 2 ≤ R}` is locally connected. -/
private lemma locallyConnectedSpace_closedBall_sq {n : ℕ} (R : ℝ) :
    LocallyConnectedSpace {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} :=
  letI : LocallyPathConnectedSpace {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} :=
    (convex_closedBall_sq R).locallyPathConnectedSpace
  inferInstance

/-- A function with negative derivative at `0` decreases strictly on some interval `(0, t]`. -/
private lemma exists_pos_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hneg : f' < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, 0 < u → u ≤ t → f u < f 0 := by
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hmem : Set.Iio (0 : ℝ) ∈ nhds f' := Iio_mem_nhds hneg
  have hev := htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨r / 2, by linarith, fun u hu0 hur => ?_⟩
  have hdist : dist u 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    linarith
  have hslope : u⁻¹ * (f u - f 0) < 0 := by
    simpa [smul_eq_mul] using hr hdist (ne_of_gt hu0)
  have hsub : f u - f 0 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hslope hu0
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hu0), one_mul] at hmul
    exact hmul
  linarith

/-- Pascal-type recurrence used in the double-tube induction step. -/
private lemma pascal_warren_sum (β : ℕ → ℕ) (ℓ c : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + j)) +
      2 * (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + 1 + j)) =
    ∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (c + j) := by
  have hsplit_rhs :
      (∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (c + j)) =
      β c + ∑ j ∈ Finset.range (ℓ + 1),
        2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_lhs1 :
      (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + j)) =
      β c + ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose (j + 1) * β (c + (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_rhs2 :
      (∑ j ∈ Finset.range (ℓ + 1),
        2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1))) =
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1))) +
        2 ^ (ℓ + 1) * 1 * β (c + (ℓ + 1)) := by
    rw [Finset.sum_range_succ]
    simp
  have hsplit_lhs2 :
      2 * (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + 1 + j)) =
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose j * β (c + (j + 1))) +
        2 ^ (ℓ + 1) * 1 * β (c + (ℓ + 1)) := by
    have hidx : ∀ j, c + 1 + j = c + (j + 1) := fun j => by omega
    rw [Finset.sum_range_succ]
    sum_ring [hidx, Nat.choose_self, pow_succ']
  rw [hsplit_rhs, hsplit_rhs2, hsplit_lhs1, hsplit_lhs2]
  have hmid :
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose (j + 1) * β (c + (j + 1))) +
        (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose j * β (c + (j + 1))) =
      ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1)) := by
    sum_ring [Nat.choose_succ_succ]
  omega

end LinearAndCalculusHelpers

/-! ### Compact critical loci and uniform tube width -/

section CriticalLoci

/-- Maximum absolute value `max_{r ∈ S} |eval x (hPoly r (s r))|`, or `0` if `S = ∅`. -/
private def maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun r => |eval x (hPoly r (s r))| else 0

private lemma continuous_maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    Continuous (maxAbsPoly hPoly S s) := by
  by_cases hS : S.Nonempty
  · have hfun : maxAbsPoly hPoly S s = fun x => S.sup' hS fun r => |eval x (hPoly r (s r))| :=
      funext fun _ => dite_eq_left hS
    rw [hfun]
    exact Continuous.finset_sup'_apply hS fun r _ => (continuous_eval (hPoly r (s r))).abs
  · have hfun : maxAbsPoly hPoly S s = fun _ => 0 :=
      funext fun _ => dite_eq_right hS
    rw [hfun]
    exact continuous_const

/-- Witness that `x ∈ X` is an interior critical point where the gradients of `{hPoly r (s r)}`
(`r ∈ S`) are linearly dependent with an `ℓ∞`-normalized multiplier vector `lam`. -/
private structure IsCritInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (S : Finset (Fin m)) (s : Fin m → Bool) (x : Fin n → ℝ) : Prop where
  mem_set : x ∈ X
  exists_lam : ∃ lam : Fin m → ℝ,
    (∃ r ∈ S, |lam r| = 1) ∧
    (∀ r ∈ S, |lam r| ≤ 1) ∧
    (∀ r ∉ S, lam r = 0) ∧
    ∀ j : Fin n, ∑ r ∈ S, lam r * eval x (pderiv j (hPoly r (s r))) = 0

/-- Witness that `x ∈ X` lies on the sphere `∑ x_j^2 = R` and is a boundary critical point where
the gradients of `{hPoly r (s r)}` (`r ∈ S`) and the sphere normal `2 x` are linearly dependent
with an `ℓ∞`-normalized multiplier pair `(lam, μ)`. -/
private structure IsCritBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (R : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool)
    (x : Fin n → ℝ) : Prop where
  mem_set : x ∈ X
  on_sphere : ∑ j : Fin n, x j ^ 2 = R
  exists_mult : ∃ (lam : Fin m → ℝ) (μ : ℝ),
    ((∃ r ∈ S, |lam r| = 1) ∨ |μ| = 1) ∧
    (∀ r ∈ S, |lam r| ≤ 1) ∧
    |μ| ≤ 1 ∧
    (∀ r ∉ S, lam r = 0) ∧
    ∀ j : Fin n, (∑ r ∈ S, lam r * eval x (pderiv j (hPoly r (s r)))) + 2 * μ * x j = 0

private def critInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (S : Finset (Fin m)) (s : Fin m → Bool) :
    Set (Fin n → ℝ) :=
  {x | IsCritInt hPoly X S s x}

private def critBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (R : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    Set (Fin n → ℝ) :=
  {x | IsCritBdry hPoly X R S s x}

/-- Closedness of `{p | ∃ r ∈ S, |f p r| = 1}` for a continuous family `f : α → Fin m → ℝ`. -/
private lemma isClosed_exists_abs_eq_one {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Fin m → ℝ} (hf : Continuous f) (S : Finset (Fin m)) :
    IsClosed {p : α | ∃ r ∈ S, |f p r| = 1} := by
  have hset : {p : α | ∃ r ∈ S, |f p r| = 1} = ⋃ r ∈ S, {p | |f p r| = 1} := by
    ext p
    simp
  rw [hset]
  exact S.finite_toSet.isClosed_biUnion fun r _ =>
    isClosed_eq ((continuous_apply r).comp hf).abs continuous_const

/-- Closedness of `{p | ∀ r ∉ S, f p r = 0}` for a continuous family `f : α → Fin m → ℝ`. -/
private lemma isClosed_forall_notMem_eq_zero {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Fin m → ℝ} (hf : Continuous f) (S : Finset (Fin m)) :
    IsClosed {p : α | ∀ r ∉ S, f p r = 0} := by
  have hset : {p : α | ∀ r ∉ S, f p r = 0} = ⋂ r ∈ (Finset.univ \ S), {p | f p r = 0} := by
    ext p
    simp
  rw [hset]
  exact isClosed_biInter fun r _ => isClosed_eq ((continuous_apply r).comp hf) continuous_const

private lemma isCompact_critInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    IsCompact (critInt hPoly X S s) := by
  let Qlam : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  have hprod_comp : IsCompact (X ×ˢ Qlam) :=
    hX.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let Kpair : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    {p ∈ X ×ˢ Qlam |
      (∃ r ∈ S, |p.2 r| = 1) ∧ (∀ r ∉ S, p.2 r = 0) ∧
      ∀ j : Fin n, ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0}
  have hKpair_closed : IsClosed Kpair := by
    have h2 := isClosed_exists_abs_eq_one
      (f := (Prod.snd : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ)) continuous_snd S
    have h3 := isClosed_forall_notMem_eq_zero
      (f := (Prod.snd : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ)) continuous_snd S
    have h4 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) |
        ∀ j : Fin n, ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum S fun r _ =>
        ((continuous_apply r).comp continuous_snd).mul
          ((continuous_eval (pderiv j (hPoly r (s r)))).comp continuous_fst)
    exact hprod_comp.isClosed.inter (h2.inter (h3.inter h4))
  have hKpair_comp : IsCompact Kpair :=
    hprod_comp.of_isClosed_subset hKpair_closed fun _ hp => hp.1
  have himg : Prod.fst '' Kpair = critInt hPoly X S s := by
    ext x
    constructor
    · rintro ⟨⟨x', lam⟩, ⟨⟨hxX, hlamQ⟩, hr1, hnot, hgrad⟩, rfl⟩
      exact ⟨hxX, lam, hr1, fun r _ => abs_le.mpr (hlamQ r (Set.mem_univ r)), hnot, hgrad⟩
    · rintro ⟨hxX, lam, hr1, hlam_b, hnot, hgrad⟩
      refine ⟨(x, lam), ⟨⟨hxX, fun r _ => ?_⟩, hr1, hnot, hgrad⟩, rfl⟩
      change lam r ∈ Set.Icc (-1 : ℝ) 1
      by_cases hr : r ∈ S
      · exact abs_le.mp (hlam_b r hr)
      · rw [hnot r hr]
        norm_num
  rw [← himg]
  exact hKpair_comp.image continuous_fst

private lemma isCompact_critBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    (R : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    IsCompact (critBdry hPoly X R S s) := by
  let Qlam : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  let Qμ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hprod_comp : IsCompact (X ×ˢ (Qlam ×ˢ Qμ)) :=
    hX.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
  let getLam : (Fin n → ℝ) × (Fin m → ℝ) × ℝ → Fin m → ℝ := Prod.fst ∘ Prod.snd
  let getMu : (Fin n → ℝ) × (Fin m → ℝ) × ℝ → ℝ := Prod.snd ∘ Prod.snd
  have hgetLam_cont : Continuous getLam := continuous_fst.comp continuous_snd
  have hgetMu_cont : Continuous getMu := continuous_snd.comp continuous_snd
  let Ktrip : Set ((Fin n → ℝ) × (Fin m → ℝ) × ℝ) :=
    {p ∈ X ×ˢ (Qlam ×ˢ Qμ) |
      (∑ j : Fin n, p.1 j ^ 2 = R) ∧
      ((∃ r ∈ S, |getLam p r| = 1) ∨ |getMu p| = 1) ∧
      (∀ r ∉ S, getLam p r = 0) ∧
      ∀ j : Fin n,
        (∑ r ∈ S, getLam p r * eval p.1 (pderiv j (hPoly r (s r)))) + 2 * getMu p * p.1 j = 0}
  have hKtrip_closed : IsClosed Ktrip := by
    have h2 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∑ j : Fin n, p.1 j ^ 2 = R} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_fst).pow 2) continuous_const
    have h3 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
        (∃ r ∈ S, |getLam p r| = 1) ∨ |getMu p| = 1} :=
      (isClosed_exists_abs_eq_one hgetLam_cont S).union
        (isClosed_eq hgetMu_cont.abs continuous_const)
    have h4 := isClosed_forall_notMem_eq_zero hgetLam_cont S
    have h5 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
        ∀ j : Fin n, (∑ r ∈ S, getLam p r * eval p.1 (pderiv j (hPoly r (s r)))) +
          2 * getMu p * p.1 j = 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      exact (continuous_finsetSum S fun r _ =>
          ((continuous_apply r).comp hgetLam_cont).mul
            ((continuous_eval (pderiv j (hPoly r (s r)))).comp continuous_fst)).add
        ((continuous_const.mul hgetMu_cont).mul ((continuous_apply j).comp continuous_fst))
    exact hprod_comp.isClosed.inter (h2.inter (h3.inter (h4.inter h5)))
  have hKtrip_comp : IsCompact Ktrip :=
    hprod_comp.of_isClosed_subset hKtrip_closed fun _ hp => hp.1
  have himg : Prod.fst '' Ktrip = critBdry hPoly X R S s := by
    ext x
    constructor
    · rintro ⟨⟨x', lam, μ⟩, ⟨⟨hxX, hlamQ, hμQ⟩, hsq, hor1, hnot, hgrad⟩, rfl⟩
      exact ⟨hxX, hsq, lam, μ, hor1,
        fun r _ => abs_le.mpr (hlamQ r (Set.mem_univ r)), abs_le.mpr hμQ, hnot, hgrad⟩
    · rintro ⟨hxX, hsq, lam, μ, hor1, hlam_b, hμ_b, hnot, hgrad⟩
      refine ⟨(x, lam, μ), ⟨⟨hxX, fun r _ => ?_, abs_le.mp hμ_b⟩, hsq, hor1, hnot, hgrad⟩, rfl⟩
      by_cases hr : r ∈ S
      · exact abs_le.mp (hlam_b r hr)
      · change lam r ∈ Set.Icc (-1 : ℝ) 1
        rw [hnot r hr]
        norm_num
  rw [← himg]
  exact hKtrip_comp.image continuous_fst

/-- The tube component-bound profile: `1` for the full ball (`k = 0`),
`2 * (2 * max d 2 + 1) ^ n` for `1 ≤ k ≤ n`, and `0` for `k > n`. -/
private def warrenTubeBound (n d k : ℕ) : ℕ :=
  if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0

/-- Under transversality on `B_R` and `∂B_R`, compactness of the critical loci yields a uniform
tube width `0 < τ < δ / 8` separating every `(n + 1)`-wall intersection and every critical locus
from `0`. -/
private lemma exists_good_tube_width {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {R δ : ℝ} (hδ : 0 < δ)
    (hT1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT2 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT3 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ < δ / 8 ∧
      (∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
        ∀ x ∈ ({x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 ≤ R}), τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
        (∀ x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s, τ ≤ maxAbsPoly hPoly S s x) ∧
        (∀ x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s,
          τ ≤ maxAbsPoly hPoly S s x)) := by
  classical
  let X : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  have hX_compact : IsCompact X := by
    simpa [X] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl R
  have hpos_on : ∀ (S : Finset (Fin m)) (s : Fin m → Bool) (K : Set (Fin n → ℝ)),
      IsCompact K → (∀ x ∈ K, 0 < maxAbsPoly hPoly S s x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, t ≤ maxAbsPoly hPoly S s x := by
    intro S s K hKc hKpos
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hKc.exists_isMinOn hKne (continuous_maxAbsPoly hPoly S s).continuousOn
      exact ⟨maxAbsPoly hPoly S s x₀, hKpos x₀ hx₀, fun x hx => hmin hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun _ hx => absurd (hKne ▸ hx) (Set.notMem_empty _)⟩
  -- Obtain a positive lower bound on `maxAbsPoly` for each of the three compact families.
  have h1 : ∀ idx : {S : Finset (Fin m) // #S = n + 1} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS⟩, s⟩
    refine hpos_on S s X hX_compact fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrS, hrne⟩ := hT1 S hS s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  have h2 : ∀ idx : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ critInt hPoly X idx.1.val idx.2,
        t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS1, hSn⟩, s⟩
    refine hpos_on S s (critInt hPoly X S s) (isCompact_critInt hPoly hX_compact S s) fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp hS1
    obtain ⟨r, hrS, hrne⟩ := hT2 S hS1 hSn s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  have h3 : ∀ idx : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ critBdry hPoly X R idx.1.val idx.2,
        t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS1, hSn⟩, s⟩
    refine hpos_on S s (critBdry hPoly X R S s)
      (isCompact_critBdry hPoly hX_compact R S s) fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp hS1
    obtain ⟨r, hrS, hrne⟩ := hT3 S hS1 hSn s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  -- Take the minimum over all finitely many compact families and `δ / 16`.
  let Tset : Finset ℝ :=
    insert (δ / 16)
      ((Finset.univ.image fun idx => (h1 idx).choose) ∪
       (Finset.univ.image fun idx => (h2 idx).choose) ∪
       (Finset.univ.image fun idx => (h3 idx).choose))
  have hTset_ne : Tset.Nonempty := Finset.insert_nonempty _ _
  let τ : ℝ := Tset.inf' hTset_ne id
  have hτ_pos : 0 < τ := by
    rw [Finset.lt_inf'_iff]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · dsimp only [id]
      linarith
    · rcases Finset.mem_union.mp ht' with ht12 | ht3
      · rcases Finset.mem_union.mp ht12 with ht1 | ht2
        · rcases Finset.mem_image.mp ht1 with ⟨idx, _, rfl⟩
          exact (h1 idx).choose_spec.1
        · rcases Finset.mem_image.mp ht2 with ⟨idx, _, rfl⟩
          exact (h2 idx).choose_spec.1
      · rcases Finset.mem_image.mp ht3 with ⟨idx, _, rfl⟩
        exact (h3 idx).choose_spec.1
  have hτ_lt : τ < δ / 8 := by
    have hle : τ ≤ δ / 16 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    linarith
  refine ⟨τ, hτ_pos, hτ_lt, fun S hS s x hx => ?_,
    fun S hS1 hSn s => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hle : τ ≤ (h1 (⟨S, hS⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    exact hle.trans ((h1 (⟨S, hS⟩, s)).choose_spec.2 x hx)
  · have hle : τ ≤ (h2 (⟨S, hS1, hSn⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    exact hle.trans ((h2 (⟨S, hS1, hSn⟩, s)).choose_spec.2 x hx)
  · have hle : τ ≤ (h3 (⟨S, hS1, hSn⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    exact hle.trans ((h3 (⟨S, hS1, hSn⟩, s)).choose_spec.2 x hx)

end CriticalLoci

/-! ### First-order descent and tube base component bound -/

section TubeDescent

/-- At any point `x₀ ∈ B_R` outside both `critInt` and `critBdry`, there is a tangent direction `v`
giving first-order decay `-eval x₀ (hPoly r (s r))` for every `r ∈ S`, and pointing strictly inward
(`∑ 2 * x₀ j * v j = -1`) when `x₀` lies on the boundary sphere `∑ x₀ j ^ 2 = R`. -/
private lemma exists_descent_dir {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {R : ℝ} (S : Finset (Fin m)) (s : Fin m → Bool)
    {x₀ : Fin n → ℝ} (hx₀_X : ∑ j : Fin n, x₀ j ^ 2 ≤ R)
    (hnot_Cint : x₀ ∉ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s)
    (hnot_Cbdry : x₀ ∉ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s) :
    ∃ v : Fin n → ℝ,
      (∀ r ∈ S, ∑ j : Fin n, eval x₀ (pderiv j (hPoly r (s r))) * v j =
        -eval x₀ (hPoly r (s r))) ∧
      (∑ j : Fin n, x₀ j ^ 2 = R → ∑ j : Fin n, 2 * x₀ j * v j = -1) := by
  classical
  by_cases hbdry : ∑ j : Fin n, x₀ j ^ 2 = R
  · -- Boundary case: include the sphere normal `2 * x₀` in the linear system.
    let ιv := {r // r ∈ S} ⊕ Unit
    let w : ιv → Fin n → ℝ := fun a j => match a with
      | Sum.inl r => eval x₀ (pderiv j (hPoly r.val (s r.val)))
      | Sum.inr _ => 2 * x₀ j
    let rhs : ιv → ℝ := fun a => match a with
      | Sum.inl r => -eval x₀ (hPoly r.val (s r.val))
      | Sum.inr _ => -1
    have hli : ∀ coeff : ιv → ℝ, (∀ j : Fin n, ∑ a : ιv, coeff a * w a j = 0) →
        ∀ a : ιv, coeff a = 0 := by
      intro coeff hlin
      by_contra hne
      obtain ⟨Lmax, a₁, _, ha₁_eq, ha_le⟩ := exists_unit_norm_scaling coeff hne
      let lam : Fin m → ℝ := fun r =>
        if hr : r ∈ S then coeff (Sum.inl ⟨r, hr⟩) / Lmax else 0
      let μ : ℝ := coeff (Sum.inr ()) / Lmax
      have hlam_le : ∀ r ∈ S, |lam r| ≤ 1 := fun r hr => by
        simpa only [lam, dite_eq_left hr] using ha_le (Sum.inl ⟨r, hr⟩)
      have hor1 : (∃ r ∈ S, |lam r| = 1) ∨ |μ| = 1 := by
        rcases a₁ with r₁ | ⟨⟩
        · exact Or.inl ⟨r₁.val, r₁.property, by simpa only [lam, dite_eq_left r₁.property]⟩
        · exact Or.inr ha₁_eq
      have hgrad0 : ∀ j : Fin n,
          (∑ r ∈ S, lam r * eval x₀ (pderiv j (hPoly r (s r)))) + 2 * μ * x₀ j = 0 := by
        intro j
        have hj := hlin j
        dsimp only [ιv] at hj
        rw [Fintype.sum_sum_type] at hj
        have hunit : (∑ a₂ : Unit, coeff (Sum.inr a₂) * w (Sum.inr a₂) j) =
            coeff (Sum.inr ()) * w (Sum.inr ()) j :=
          Fintype.sum_unique fun a₂ : Unit => coeff (Sum.inr a₂) * w (Sum.inr a₂) j
        rw [hunit] at hj
        rw [← Finset.sum_coe_sort S]
        have hd (r : {r // r ∈ S}) : lam r.val = coeff (Sum.inl r) / Lmax := dite_eq_left r.property
        have heq : (∑ r : {r // r ∈ S}, lam r.val * eval x₀ (pderiv j (hPoly r.val (s r.val)))) +
              2 * μ * x₀ j =
            ((∑ r : {r // r ∈ S}, coeff (Sum.inl r) * w (Sum.inl r) j) +
              coeff (Sum.inr ()) * w (Sum.inr ()) j) * Lmax⁻¹ := by
          sum_ring [hd, μ, w, div_eq_mul_inv]
        rw [heq, hj, zero_mul]
      exact hnot_Cbdry ⟨hx₀_X, hbdry, lam, μ, hor1, hlam_le, ha_le (Sum.inr ()),
        fun r hr => dite_eq_right hr, hgrad0⟩
    obtain ⟨v, hv⟩ := exists_dot_eq_of_linearIndependent w hli rhs
    exact ⟨v, fun r hr => hv (Sum.inl ⟨r, hr⟩), fun _ => hv (Sum.inr ())⟩
  · -- Interior case: only the gradients of `{hPoly r (s r)}` (`r ∈ S`) are needed.
    let w : {r // r ∈ S} → Fin n → ℝ := fun r j => eval x₀ (pderiv j (hPoly r.val (s r.val)))
    let rhs : {r // r ∈ S} → ℝ := fun r => -eval x₀ (hPoly r.val (s r.val))
    have hli : ∀ coeff : {r // r ∈ S} → ℝ,
        (∀ j : Fin n, ∑ r : {r // r ∈ S}, coeff r * w r j = 0) →
        ∀ r : {r // r ∈ S}, coeff r = 0 := by
      intro coeff hlin
      by_contra hne
      obtain ⟨Lmax, r₁, _, hr₁_eq, hr_le⟩ := exists_unit_norm_scaling coeff hne
      let lam : Fin m → ℝ := fun r => if hr : r ∈ S then coeff ⟨r, hr⟩ / Lmax else 0
      have hlam_r1 : |lam r₁.val| = 1 := by
        simpa only [lam, dite_eq_left r₁.property] using hr₁_eq
      have hlam_le : ∀ r ∈ S, |lam r| ≤ 1 := fun r hr => by
        simpa only [lam, dite_eq_left hr] using hr_le ⟨r, hr⟩
      have hgrad0 : ∀ j : Fin n, ∑ r ∈ S, lam r * eval x₀ (pderiv j (hPoly r (s r))) = 0 := by
        intro j
        have hj := hlin j
        rw [← Finset.sum_coe_sort S]
        have hd (r : {r // r ∈ S}) : lam r.val = coeff r / Lmax := dite_eq_left r.property
        have heq : (∑ r : {r // r ∈ S}, lam r.val * eval x₀ (pderiv j (hPoly r.val (s r.val)))) =
            (∑ r : {r // r ∈ S}, coeff r * w r j) * Lmax⁻¹ := by
          sum_ring [hd, w, div_eq_mul_inv]
        rw [heq, hj, zero_mul]
      exact hnot_Cint ⟨hx₀_X, lam, ⟨r₁.val, r₁.property, hlam_r1⟩, hlam_le,
        fun r hr => dite_eq_right hr, hgrad0⟩
    obtain ⟨v, hv⟩ := exists_dot_eq_of_linearIndependent w hli rhs
    exact ⟨v, fun r hr => hv ⟨r, hr⟩, fun h => absurd h hbdry⟩

/-- First-order descent: when `maxAbsPoly ≥ τ` on both critical loci, every connected component of
the open tube `{x ∈ B_R | ∀ r ∈ S, |hPoly r (s r) x| < τ}` contains a common zero in `B_R`. -/
private lemma exists_zero_in_connectedComponentIn_tube {n m : ℕ}
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ) {R τ : ℝ}
    (S : Finset (Fin m)) (hSne : S.Nonempty) (s : Fin m → Bool)
    (hτ_int : ∀ x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s, τ ≤ maxAbsPoly hPoly S s x)
    (hτ_bdry : ∀ x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s,
      τ ≤ maxAbsPoly hPoly S s x)
    {y : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R}}
    (hyT : y ∈ {x : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} |
      ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ}) :
    ∃ xstar : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R},
      xstar ∈ connectedComponentIn
        {x : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} |
          ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} y ∧
      ∀ r ∈ S, eval xstar.val (hPoly r (s r)) = 0 := by
  classical
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let Ttube : Set BX := {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ}
  have hX_compact : IsCompact BX := by
    simpa [BX] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl R
  have : LocallyConnectedSpace BX := locallyConnectedSpace_closedBall_sq R
  have hTtube_open : IsOpen Ttube := by
    have hT_eq : Ttube = ⋂ r ∈ S, {x : BX | |eval x.val (hPoly r (s r))| < τ} := by
      ext x
      simp [Ttube]
    rw [hT_eq]
    exact isOpen_biInter_finset fun r _ =>
      isOpen_lt ((continuous_eval (hPoly r (s r))).comp continuous_subtypeVal).abs continuous_const
  -- Step 1: Minimize `maxAbsPoly` over the compact closure of `y`'s connected component.
  let Ey : Set (Fin n → ℝ) := Subtype.val '' connectedComponentIn Ttube y
  have hEy_sub_X : Ey ⊆ BX := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hcl_sub_X : closure Ey ⊆ BX := closure_minimal hEy_sub_X hX_compact.isClosed
  have hcl_comp : IsCompact (closure Ey) :=
    hX_compact.of_isClosed_subset isClosed_closure hcl_sub_X
  have hcl_ne : (closure Ey).Nonempty :=
    ⟨y.val, subset_closure ⟨y, mem_connectedComponentIn hyT, rfl⟩⟩
  obtain ⟨x0, hx0_cl, hx0_min⟩ :=
    hcl_comp.exists_isMinOn hcl_ne (continuous_maxAbsPoly hPoly S s).continuousOn
  have hx0_X : x0 ∈ BX := hcl_sub_X hx0_cl
  have hx0_lt_τ : maxAbsPoly hPoly S s x0 < τ := by
    have hy_mem : y.val ∈ closure Ey :=
      subset_closure ⟨y, mem_connectedComponentIn hyT, rfl⟩
    have hy_lt : maxAbsPoly hPoly S s y.val < τ := by
      simp only [maxAbsPoly, dite_eq_left hSne]
      rw [Finset.sup'_lt_iff]
      exact fun r hr => hyT r hr
    exact lt_of_le_of_lt (hx0_min hy_mem) hy_lt
  let xstar : BX := ⟨x0, hx0_X⟩
  have hxstar_T : xstar ∈ Ttube := fun r hr => by
    have hle : |eval x0 (hPoly r (s r))| ≤ maxAbsPoly hPoly S s x0 := by
      simp only [maxAbsPoly, dite_eq_left hSne]
      exact Finset.le_sup' (fun r => |eval x0 (hPoly r (s r))|) hr
    exact lt_of_le_of_lt hle hx0_lt_τ
  -- Because `Ttube` is open in a locally connected space, `xstar` lies in `y`'s component.
  have hxstar_cc : xstar ∈ connectedComponentIn Ttube y := by
    have hN_open : IsOpen (connectedComponentIn Ttube xstar) := hTtube_open.connectedComponentIn
    obtain ⟨ON, hON_open, hON_eq⟩ := isOpen_induced_iff.mp hN_open
    have hx0_ON : x0 ∈ ON := by
      have hmem : xstar ∈ Subtype.val ⁻¹' ON := hON_eq.symm ▸ mem_connectedComponentIn hxstar_T
      exact hmem
    obtain ⟨w, hwON, hwEy⟩ := mem_closure_iff.mp hx0_cl ON hON_open hx0_ON
    rcases hwEy with ⟨wX, hwX_cc, rfl⟩
    have hwX_N : wX ∈ connectedComponentIn Ttube xstar := hON_eq ▸ hwON
    have hcc_eq : connectedComponentIn Ttube y = connectedComponentIn Ttube xstar :=
      (connectedComponentIn_eq hwX_cc).trans (connectedComponentIn_eq hwX_N).symm
    rw [hcc_eq]
    exact mem_connectedComponentIn hxstar_T
  refine ⟨xstar, hxstar_cc, ?_⟩
  -- Step 2: Show the minimum `c = maxAbsPoly x0` is `0`, else descend along `x0 + t • v`.
  set c : ℝ := maxAbsPoly hPoly S s x0
  have hc_nonneg : 0 ≤ c := by
    have ⟨r0, hr0⟩ := hSne
    simp only [c, maxAbsPoly, dite_eq_left hSne]
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun r => |eval x0 (hPoly r (s r))|) hr0)
  have hc_eq0 : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
    have hnot_Cint : x0 ∉ critInt hPoly BX S s := fun hmem => by linarith [hτ_int x0 hmem]
    have hnot_Cbdry : x0 ∉ critBdry hPoly BX R S s := fun hmem => by linarith [hτ_bdry x0 hmem]
    obtain ⟨v, hv_h, hv_bdry⟩ := exists_descent_dir hPoly S s hx0_X hnot_Cint hnot_Cbdry
    -- Step 2a: Choose `t1 > 0` keeping `x0 + u • v ∈ BX` for `u ∈ [0, t1]`.
    have ht1_ex : ∃ t1 : ℝ, 0 < t1 ∧ ∀ u ∈ Set.Icc 0 t1, x0 + u • v ∈ BX := by
      by_cases hbdry : ∑ j : Fin n, x0 j ^ 2 = R
      · let Vnorm : ℝ := ∑ j : Fin n, v j ^ 2
        have hVn0 : 0 ≤ Vnorm := Finset.sum_nonneg fun j _ => sq_nonneg _
        refine ⟨(1 + Vnorm)⁻¹, by positivity, fun u ⟨hu0, hu1⟩ => ?_⟩
        change ∑ j : Fin n, (x0 j + u * v j) ^ 2 ≤ R
        have hexp : (∑ j : Fin n, (x0 j + u * v j) ^ 2) =
            (∑ j : Fin n, x0 j ^ 2) + u * (∑ j : Fin n, 2 * x0 j * v j) + u ^ 2 * Vnorm := by
          sum_ring [Vnorm]
        rw [hexp, hbdry, hv_bdry hbdry]
        have huVn : u * Vnorm ≤ 1 := by
          have hle : u * (1 + Vnorm) ≤ 1 := by
            calc u * (1 + Vnorm) ≤ (1 + Vnorm)⁻¹ * (1 + Vnorm) :=
                  mul_le_mul_of_nonneg_right hu1 (by linarith)
              _ = 1 := inv_mul_cancel₀ (by linarith)
          nlinarith
        nlinarith
      · have hlt : ∑ j : Fin n, x0 j ^ 2 < R := lt_of_le_of_ne hx0_X hbdry
        have hcont : Continuous fun u : ℝ => ∑ j : Fin n, (x0 + u • v) j ^ 2 :=
          continuous_finsetSum Finset.univ fun j _ =>
            (continuous_const.add (continuous_id.mul continuous_const)).pow 2
        obtain ⟨t1, ht1_pos, ht1⟩ := exists_pos_forall_Icc_lt hcont (by simpa using hlt)
        exact ⟨t1, ht1_pos, fun u hu => show ∑ j : Fin n, (x0 + u • v) j ^ 2 ≤ R from
          le_of_lt (ht1 u hu)⟩
    -- Step 2b: Choose `t2 > 0` keeping `x0 + u • v ∈ Ttube` for `u ∈ [0, t2]`.
    have ht2_ex : ∃ t2 : ℝ, 0 < t2 ∧ ∀ u ∈ Set.Icc 0 t2,
        ∀ r ∈ S, |eval (x0 + u • v) (hPoly r (s r))| < τ := by
      have hcont : Continuous fun u : ℝ => maxAbsPoly hPoly S s (x0 + u • v) :=
        (continuous_maxAbsPoly hPoly S s).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      obtain ⟨t2, ht2_pos, ht2⟩ := exists_pos_forall_Icc_lt hcont (by simpa using hx0_lt_τ)
      refine ⟨t2, ht2_pos, fun u hu r' hr' => ?_⟩
      have hle : |eval (x0 + u • v) (hPoly r' (s r'))| ≤ maxAbsPoly hPoly S s (x0 + u • v) := by
        simp only [maxAbsPoly, dite_eq_left hSne]
        exact Finset.le_sup' (fun r => |eval (x0 + u • v) (hPoly r (s r))|) hr'
      exact lt_of_le_of_lt hle (ht2 u hu)
    -- Step 2c: For each `r ∈ S`, choose `tr > 0` with `|eval (x0 + u • v) (hPoly r (s r))| < c`.
    have ht3_ex : ∀ r ∈ S, ∃ tr : ℝ, 0 < tr ∧ ∀ u : ℝ, 0 < u → u ≤ tr →
        |eval (x0 + u • v) (hPoly r (s r))| < c := by
      intro r hr
      have hle_c : |eval x0 (hPoly r (s r))| ≤ c := by
        simp only [c, maxAbsPoly, dite_eq_left hSne]
        exact Finset.le_sup' (fun r' => |eval x0 (hPoly r' (s r'))|) hr
      by_cases hlt_c : |eval x0 (hPoly r (s r))| < c
      · have hcont : Continuous fun u : ℝ => |eval (x0 + u • v) (hPoly r (s r))| :=
          (continuous_eval (hPoly r (s r))).comp
            (continuous_const.add (continuous_id.smul continuous_const)) |>.abs
        obtain ⟨tr, htr_pos, htr⟩ := exists_pos_forall_Icc_lt hcont (by simpa using hlt_c)
        exact ⟨tr, htr_pos, fun u hu0 hur => htr u ⟨le_of_lt hu0, hur⟩⟩
      · have heq_c : |eval x0 (hPoly r (s r))| = c := le_antisymm hle_c (not_lt.mp hlt_c)
        have hderiv_r : HasDerivAt (fun u : ℝ => eval (x0 + u • v) (hPoly r (s r)))
            (-eval x0 (hPoly r (s r))) 0 := by
          rw [← hv_h r hr]
          exact hasDerivAt_eval_add_smul x0 v (hPoly r (s r))
        have hderiv_sq : HasDerivAt (fun u : ℝ => eval (x0 + u • v) (hPoly r (s r)) ^ 2)
            (-2 * c ^ 2) 0 := by
          have hsqc : eval x0 (hPoly r (s r)) ^ 2 = c ^ 2 := by rw [← sq_abs, heq_c]
          have hmul : ((2 : ℕ) : ℝ) * eval (x0 + (0 : ℝ) • v) (hPoly r (s r)) ^ (2 - 1) *
              (-eval x0 (hPoly r (s r))) = -2 * c ^ 2 := by
            rw [Nat.cast_ofNat, zero_smul, add_zero, pow_one]
            nlinarith
          exact hmul ▸ hderiv_r.pow 2
        obtain ⟨tr, htr_pos, htr⟩ := exists_pos_lt_of_hasDerivAt_neg hderiv_sq (by nlinarith)
        refine ⟨tr, htr_pos, fun u hu0 hur => ?_⟩
        have hsq_lt := htr u hu0 hur
        simp only [zero_smul, add_zero] at hsq_lt
        rw [← sq_abs (eval x0 (hPoly r (s r))), heq_c] at hsq_lt
        nlinarith [sq_abs (eval (x0 + u • v) (hPoly r (s r))),
          abs_nonneg (eval (x0 + u • v) (hPoly r (s r)))]
    -- Step 2d: Follow the segment `[0, t]` inside `Ttube` to contradict minimality at `x0`.
    obtain ⟨t1, ht1_pos, ht1⟩ := ht1_ex
    obtain ⟨t2, ht2_pos, ht2⟩ := ht2_ex
    let t3 : ℝ := S.inf' hSne fun r => if hr : r ∈ S then (ht3_ex r hr).choose else 1
    have ht3_pos : 0 < t3 := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      simp only [dite_eq_left hr]
      exact (ht3_ex r hr).choose_spec.1
    let t : ℝ := min t1 (min t2 t3)
    have ht_pos : 0 < t := lt_min ht1_pos (lt_min ht2_pos ht3_pos)
    have ht_le1 : t ≤ t1 := min_le_left _ _
    have ht_le2 : t ≤ t2 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_le3 : t ≤ t3 := (min_le_right _ _).trans (min_le_right _ _)
    let seg : Set.Icc (0 : ℝ) t → BX := fun u =>
      ⟨x0 + u.val • v, ht1 u.val ⟨u.property.1, u.property.2.trans ht_le1⟩⟩
    have hseg_cont : Continuous seg :=
      (continuous_const.add (continuous_subtypeVal.smul continuous_const)).subtype_mk _
    have : ConnectedSpace (Set.Icc (0 : ℝ) t) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc (le_of_lt ht_pos))
    have hseg_conn : IsConnected (seg '' Set.univ) :=
      isConnected_univ.image seg hseg_cont.continuousOn
    have hseg_sub : seg '' Set.univ ⊆ Ttube := by
      rintro _ ⟨u, _, rfl⟩ r hr
      exact ht2 u.val ⟨u.property.1, u.property.2.trans ht_le2⟩ r hr
    have h0_mem : xstar ∈ seg '' Set.univ := by
      refine ⟨⟨0, le_rfl, le_of_lt ht_pos⟩, Set.mem_univ _, Subtype.ext ?_⟩
      simp [seg, xstar]
    have hseg_cc : seg '' Set.univ ⊆ connectedComponentIn Ttube xstar :=
      hseg_conn.isPreconnected.subset_connectedComponentIn h0_mem hseg_sub
    have hxt_cc : seg ⟨t, le_of_lt ht_pos, le_rfl⟩ ∈ connectedComponentIn Ttube y := by
      rw [connectedComponentIn_eq hxstar_cc]
      exact hseg_cc ⟨⟨t, le_of_lt ht_pos, le_rfl⟩, Set.mem_univ _, rfl⟩
    have hxt_cl : x0 + t • v ∈ closure Ey :=
      subset_closure ⟨seg ⟨t, le_of_lt ht_pos, le_rfl⟩, hxt_cc, rfl⟩
    have hxt_lt : maxAbsPoly hPoly S s (x0 + t • v) < c := by
      simp only [maxAbsPoly, dite_eq_left hSne]
      rw [Finset.sup'_lt_iff]
      intro r hr
      have ht_ler : t ≤ (ht3_ex r hr).choose := by
        have hinf := Finset.inf'_le
          (fun r' => if hr' : r' ∈ S then (ht3_ex r' hr').choose else 1) hr
        rw [dite_eq_left hr] at hinf
        exact ht_le3.trans hinf
      exact (ht3_ex r hr).choose_spec.2 t ht_pos ht_ler
    exact not_lt_of_ge (hx0_min hxt_cl) hxt_lt
  intro r hr
  have hle : |eval x0 (hPoly r (s r))| ≤ c := by
    simp only [c, maxAbsPoly, dite_eq_left hSne]
    exact Finset.le_sup' (fun r' => |eval x0 (hPoly r' (s r'))|) hr
  rw [hc_eq0] at hle
  exact abs_nonpos_iff.mp hle

/-- Component bound for a `|S|`-wall open tube `{x ∈ B_R | ∀ r ∈ S, |hPoly r (s r) x| < τ}`:
`1` when `|S| = 0`, `2 * (2 * max d 2 + 1) ^ n` when `1 ≤ |S| ≤ n`, and `0` when `|S| > n`. -/
private lemma compBound_tube_base {n m d : ℕ}
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (hh_deg : ∀ r b, (hPoly r b).totalDegree ≤ d)
    {R τ : ℝ} (hτ_pos : 0 < τ)
    (hτ1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
      ∀ x : Fin n → ℝ, (∑ j : Fin n, x j ^ 2 ≤ R) → τ ≤ maxAbsPoly hPoly S s x)
    (hτ23 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
      (∀ x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s, τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s,
        τ ≤ maxAbsPoly hPoly S s x))
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    CompBound
      ({x : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} |
        ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ})
      (warrenTubeBound n d #S) := by
  classical
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let β : ℕ → ℕ := warrenTubeBound n d
  let Ttube : Set BX := {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ}
  change CompBound Ttube (β #S)
  by_cases hS0 : #S = 0
  · -- Case 1: `S = ∅`; `Ttube = BX` is convex, hence connected.
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    simp only [Finset.card_empty, β, warrenTubeBound, ite_true]
    intro F hF
    have hX_conn : IsPreconnected (Set.univ : Set BX) := by
      have himg : Subtype.val '' (Set.univ : Set BX) = BX := by
        ext z
        simp
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact (convex_closedBall_sq R).isPreconnected
    by_cases hFe : F = ∅
    · subst hFe
      simp
    · obtain ⟨a₀, ha₀⟩ := Finset.ne_empty_iff_nonempty.mp hFe
      have hsub : F ⊆ {a₀} := fun b hb => by
        rw [Finset.mem_singleton]
        by_contra hne
        have hTuniv : Ttube = Set.univ := by
          ext x
          simp [Ttube]
        have hmem : b ∈ connectedComponentIn Ttube a₀ := by
          rw [hTuniv]
          exact hX_conn.subset_connectedComponentIn
            (Set.mem_univ a₀) Set.Subset.rfl (Set.mem_univ b)
        exact hF.separated a₀ ha₀ b hb (Ne.symm hne) hmem
      exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hSn : #S ≤ n
    · -- Case 2: `1 ≤ #S ≤ n`; descend each component to `V_{S, s} ∩ BX` and apply Milnor–Thom.
      have hS1 : 1 ≤ #S := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp hS1
      have hβS : β #S = 2 * (2 * max d 2 + 1) ^ n := by simp [β, warrenTubeBound, hS0, hSn]
      rw [hβS]
      have hmeet : ∀ y ∈ Ttube, ∃ xstar : BX, xstar ∈ connectedComponentIn Ttube y ∧
          ∀ r ∈ S, eval xstar.val (hPoly r (s r)) = 0 := fun y hy =>
        exists_zero_in_connectedComponentIn_tube hPoly S hSne s
          (hτ23 S hS1 hSn s).1 (hτ23 S hS1 hSn s).2 hy
      intro F hF
      let eS : Fin #S ≃ {r // r ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let hS_poly : Fin #S → MvPolynomial (Fin n) ℝ := fun i => hPoly (eS i).val (s (eS i).val)
      let VS : Set (Fin n → ℝ) := {x | ∀ i : Fin #S, eval x (hS_poly i) = 0}
      have hVS_iff : ∀ x, x ∈ VS ↔ ∀ r ∈ S, eval x (hPoly r (s r)) = 0 := by
        intro x
        constructor
        · intro hx r hr
          have hval := hx (eS.symm ⟨r, hr⟩)
          simpa [hS_poly] using hval
        · intro hx i
          exact hx (eS i).val (eS i).property
      let rep : {y // y ∈ F} → (Fin n → ℝ) := fun y =>
        (hmeet y.val (hF.subset y.val y.property)).choose.val
      have hrep_cc : ∀ y : {y // y ∈ F},
          (hmeet y.val (hF.subset y.val y.property)).choose ∈ connectedComponentIn Ttube y.val :=
        fun y => (hmeet y.val (hF.subset y.val y.property)).choose_spec.1
      have hrep_VX : ∀ y : {y // y ∈ F}, rep y ∈ VS ∩ BX := fun y =>
        ⟨(hVS_iff _).mpr (hmeet y.val (hF.subset y.val y.property)).choose_spec.2,
          (hmeet y.val (hF.subset y.val y.property)).choose.property⟩
      have hrep_sep_pair : ∀ y₁ y₂ : {y // y ∈ F}, y₁ ≠ y₂ →
          rep y₂ ∉ connectedComponentIn (VS ∩ BX) (rep y₁) := by
        intro y₁ y₂ hne hconn
        let C : Set BX := Subtype.val ⁻¹' connectedComponentIn (VS ∩ BX) (rep y₁)
        have hC_img : Subtype.val '' C = connectedComponentIn (VS ∩ BX) (rep y₁) := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact hw
          · intro hz
            exact ⟨⟨z, (connectedComponentIn_subset (VS ∩ BX) (rep y₁) hz).2⟩, hz, rfl⟩
        have hC_pre : IsPreconnected C :=
          Topology.IsInducing.subtypeVal.isPreconnected_image.mp
            (hC_img ▸ isPreconnected_connectedComponentIn)
        have hC_sub_T : C ⊆ Ttube := fun w hw r hr => by
          have hwV := (hVS_iff w.val).mp (connectedComponentIn_subset (VS ∩ BX) (rep y₁) hw).1 r hr
          rw [hwV, abs_zero]
          exact hτ_pos
        let x₁ : BX := (hmeet y₁.val (hF.subset y₁.val y₁.property)).choose
        let x₂ : BX := (hmeet y₂.val (hF.subset y₂.val y₂.property)).choose
        have hx₂_cc1 : x₂ ∈ connectedComponentIn Ttube x₁ :=
          hC_pre.subset_connectedComponentIn (mem_connectedComponentIn (hrep_VX y₁)) hC_sub_T hconn
        have hx₂_y1 : x₂ ∈ connectedComponentIn Ttube y₁.val := by
          rw [connectedComponentIn_eq (hrep_cc y₁)]
          exact hx₂_cc1
        exact hne (Subtype.ext
          (hF.eq_of_mem_connectedComponentIn y₁.property y₂.property hx₂_y1 (hrep_cc y₂)))
      have hrep_inj : Function.Injective rep := fun y₁ y₂ hEq => by
        by_contra hne
        exact hrep_sep_pair y₁ y₂ hne (hEq ▸ mem_connectedComponentIn (hrep_VX y₁))
      let Fimg : Finset (Fin n → ℝ) := Finset.univ.image rep
      have hFimg_sep : CompSeparated (VS ∩ BX) Fimg := by
        refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hne => ?_⟩
        · rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
          exact hrep_VX y
        · rcases Finset.mem_image.mp hz₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨y₂, _, rfl⟩
          exact hrep_sep_pair y₁ y₂ (fun h => hne (by rw [h]))
      have hbound := compBound_variety_inter_ball hS_poly
        (fun i => hh_deg (eS i).val (s (eS i).val)) R Fimg hFimg_sep
      have hcard : #Fimg = #F := by
        rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
      exact hcard ▸ hbound
    · -- Case 3: `#S > n`; the `(n + 1)`-wall separation `hτ1` forces `Ttube = ∅`.
      have hβ0 : β #S = 0 := by simp [β, warrenTubeBound, hS0, hSn]
      rw [hβ0]
      intro F hF
      have hTempty : Ttube = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxT
        have hge : n + 1 ≤ #S := by omega
        obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hge
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hge_τ := hτ1 S' hS'_card s x.val x.property
        have hlt_τ : maxAbsPoly hPoly S' s x.val < τ := by
          simp only [maxAbsPoly, dite_eq_left hS'_ne]
          rw [Finset.sup'_lt_iff]
          exact fun r hr => hxT r (hS'_sub hr)
        linarith
      have hFe : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
        have hmem : y ∈ Ttube := hF.subset y hy
        rw [hTempty] at hmem
        exact hmem
      simp [hFe]

end TubeDescent

/-! ### Double-tube Pascal induction and Warren sign-pattern theorems -/

section WarrenSignPatterns

/-- Iterated double-tube wall splitting over `m` polynomials accumulates the truncated binomial
component bound via `pascal_warren_sum`. -/
private lemma compBound_warren_pascal {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ)
    (εp εm : Fin m → ℝ) {R τ : ℝ} (hτ_pos : 0 < τ)
    (hbase : ∀ (S : Finset (Fin m)) (s : Fin m → Bool),
      CompBound ({x : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} | ∀ r ∈ S,
          |eval x.val (if s r then P r - C (εp r) else -P r - C (εm r))| < τ})
        (warrenTubeBound n d #S)) :
    CompBound ({x : {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} | ∀ i : Fin m,
        εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)})
      (1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k) := by
  classical
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  have : LocallyConnectedSpace BX := locallyConnectedSpace_closedBall_sq R
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    if b then P r - C (εp r) else -P r - C (εm r)
  let β : ℕ → ℕ := warrenTubeBound n d
  let U : ℕ → Finset (Fin m) → (Fin m → Bool) → Set BX := fun ℓ S s =>
    {x : BX | (∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ) ∧
      ∀ i : Fin m, i.val < ℓ → εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)}
  have hU_open : ∀ ℓ S s, IsOpen (U ℓ S s) := fun ℓ S s => by
    have h1 : IsOpen {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} := by
      simpa only [Set.ofPred_forall, Function.comp_def] using
        isOpen_biInter_finset (s := S) fun r _ =>
          isOpen_lt ((continuous_eval (hPoly r (s r))).comp continuous_subtypeVal).abs
            continuous_const
    have h2 : IsOpen {x : BX | ∀ i : Fin m, i.val < ℓ →
        εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)} := by
      simpa only [Set.ofPred_forall, Set.ofPred_or, Function.comp_def] using
        isOpen_iInter_of_finite fun i : Fin m => isOpen_iInter_of_finite fun (_ : i.val < ℓ) =>
          (isOpen_lt continuous_const ((continuous_eval (P i)).comp continuous_subtypeVal)).union
            (isOpen_lt ((continuous_eval (P i)).comp continuous_subtypeVal) continuous_const)
    exact h1.inter h2
  -- Induct on the number `ℓ` of split walls while holding the remaining tube walls `S` fixed.
  have hU_bound : ∀ ℓ : ℕ, ℓ ≤ m → ∀ (S : Finset (Fin m)), (∀ i ∈ S, ℓ ≤ i.val) →
      ∀ s : Fin m → Bool,
      CompBound (U ℓ S s) (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + j)) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ S _ s
      have hU0 : U 0 S s = {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} := by
        ext x
        simp [U]
      have hsum0 : (∑ j ∈ Finset.range 1, 2 ^ j * Nat.choose 0 j * β (#S + j)) = β #S := by simp
      rw [hU0, hsum0]
      exact hbase S s
    | succ ℓ ih =>
      intro hℓm S hSge s
      let i0 : Fin m := ⟨ℓ, by omega⟩
      have hi0_not : i0 ∉ S := fun h => by
        have hle := hSge i0 h
        simp only [i0] at hle
        omega
      have hSge' : ∀ i ∈ S, ℓ ≤ i.val := fun i hi => Nat.le_of_succ_le (hSge i hi)
      have hSins_ge : ∀ i ∈ insert i0 S, ℓ ≤ i.val := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [i0]
        · exact hSge' i hiS
      have hSins_card : #(insert i0 S) = #S + 1 := Finset.card_insert_of_notMem hi0_not
      let sp : Fin m → Bool := Function.update s i0 true
      let sm : Fin m → Bool := Function.update s i0 false
      have hins_eq (b : Bool) :
          {x ∈ U ℓ S s | |eval x.val (hPoly i0 b)| < τ} =
            U ℓ (insert i0 S) (Function.update s i0 b) := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨fun r hr => ?_, hxlt⟩
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · simpa only [Function.update_self] using hxi0
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hrS hi0_not)]
            exact hxS r hrS
        · rintro ⟨hxins, hxlt⟩
          refine ⟨⟨fun r hr => ?_, hxlt⟩, ?_⟩
          · have hmem := hxins r (Finset.mem_insert_of_mem hr)
            rwa [Function.update_of_ne (ne_of_mem_of_not_mem hr hi0_not)] at hmem
          · simpa only [Function.update_self] using hxins i0 (Finset.mem_insert_self i0 S)
      have hcp_eq : {x ∈ U ℓ S s | |eval x.val (P i0) - εp i0| < τ} =
          U ℓ (insert i0 S) sp := by
        simpa [hPoly, sp] using hins_eq true
      have hcm_eq : {x ∈ U ℓ S s | |-eval x.val (P i0) - εm i0| < τ} =
          U ℓ (insert i0 S) sm := by
        simpa [hPoly, sm] using hins_eq false
      have hnext_eq : {x ∈ U ℓ S s |
            εp i0 - τ < eval x.val (P i0) ∨ eval x.val (P i0) < -(εm i0 - τ)} =
          U (ℓ + 1) S s := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨hxS, fun i hi => ?_⟩
          by_cases hlt : i.val < ℓ
          · exact hxlt i hlt
          · have hieq : i = i0 := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (not_lt.mp hlt))
            rw [hieq]
            exact hxi0
        · rintro ⟨hxS, hxlt⟩
          exact ⟨⟨hxS, fun i hi => hxlt i (Nat.lt_succ_of_lt hi)⟩, hxlt i0 (by simp [i0])⟩
      have hstep := doubleTube_compBound (hU_open ℓ S s)
        ((continuous_eval (P i0)).comp continuous_subtypeVal) hτ_pos
        (ih (Nat.le_of_succ_le hℓm) S hSge' s)
        (hcp_eq.symm ▸ (hSins_card ▸ ih (Nat.le_of_succ_le hℓm) (insert i0 S) hSins_ge sp))
        (hcm_eq.symm ▸ (hSins_card ▸ ih (Nat.le_of_succ_le hℓm) (insert i0 S) hSins_ge sm))
      dsimp only [Function.comp_def] at hstep
      rw [hnext_eq] at hstep
      have hsum_eq :
          (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + j)) +
            (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + 1 + j)) +
            (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + 1 + j)) =
          ∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (#S + j) := by
        have hpas := pascal_warren_sum β ℓ #S
        omega
      exact hsum_eq ▸ hstep
  -- Specialize to `ℓ = m`, `S = ∅` and simplify the truncated binomial sum.
  have hraw := hU_bound m le_rfl ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ => true)
  have hU_eq : U m ∅ (fun _ => true) =
      {x : BX | ∀ i : Fin m, εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)} := by
    ext x
    simp only [U, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h2⟩ i => h2 i i.isLt, fun h => ⟨fun _ hr => absurd hr (Finset.notMem_empty _),
      fun i _ => h i⟩⟩
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1), 2 ^ j * m.choose j * β (0 + j)) =
      1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k := by
    rw [Finset.sum_range_succ', add_comm]
    have h0 : 2 ^ 0 * m.choose 0 * β (0 + 0) = 1 := by simp [β, warrenTubeBound]
    rw [h0]
    congr 1
    have h1 : (∑ k ∈ Finset.range m, 2 ^ (k + 1) * m.choose (k + 1) * β (0 + (k + 1))) =
        ∑ k ∈ Icc 1 m, 2 ^ k * m.choose k *
          (if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' (fun k =>
        2 ^ k * m.choose k * (if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0)) 0 m 1,
        Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [β, warrenTubeBound]
    rw [h1]
    have h2 : (∑ k ∈ Icc 1 m, 2 ^ k * m.choose k *
        (if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0)) =
        ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k * (2 * (2 * max d 2 + 1) ^ n) := by
      have hfilt : (Icc 1 m).filter (fun k => k ≤ n) = Icc 1 (min n m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkn : k ≤ n <;> simp [hkn]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hU_eq, Finset.card_empty, hsum_eq] at hraw
  exact hraw

/-- **4. Zero-log Warren real polynomial strict sign-pattern theorem**
(*Trans. AMS* 1968), exact truncated binomial form for all `n, m, d : ℕ`, proved via regular
constant shifts (`MvPolynomial.exists_regular_shift`), double-tube Mayer–Vietoris induction, and
`card_components_mvPolyZero_le`. -/
theorem card_strictSignPatterns_mvPoly_le {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Fin m → Bool))
    (h𝒮 : ∀ σ ∈ 𝒮, ∃ x : Fin n → ℝ, ∀ i : Fin m,
      eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i))) :
    #𝒮 ≤ 1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k := by
  classical
  rcases 𝒮.eq_empty_or_nonempty with rfl | h𝒮_ne
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (Finset.card_le_univ 𝒮).trans (by simp)
  -- Step 1: Choose witness points `aWit σ`, a positive margin `δ`, and a bounding radius `R₀`.
  let aWit : {σ // σ ∈ 𝒮} → (Fin n → ℝ) := fun σ => (h𝒮 σ.val σ.property).choose
  have haWit : ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m,
      eval (aWit σ) (P i) ≠ 0 ∧ (σ.val i = true ↔ 0 < eval (aWit σ) (P i)) :=
    fun σ => (h𝒮 σ.val σ.property).choose_spec
  let δ : ℝ :=
    (Finset.univ : Finset ({σ // σ ∈ 𝒮} × Fin m)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨h𝒮_ne.choose, h𝒮_ne.choose_spec⟩, ⟨0, hm⟩)⟩)
      fun p => |eval (aWit p.1) (P p.2)|
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    rintro ⟨σ, i⟩ _
    exact abs_pos.mpr (haWit σ i).1
  have hδ_le : ∀ (σ : {σ // σ ∈ 𝒮}) (i : Fin m), δ ≤ |eval (aWit σ) (P i)| := fun σ i =>
    Finset.inf'_le (fun p : {σ // σ ∈ 𝒮} × Fin m => |eval (aWit p.1) (P p.2)|)
      (Finset.mem_univ (σ, i))
  let R₀ : ℝ := 1 + ∑ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2
  have haWit_R₀ : ∀ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 < R₀ := fun σ => by
    have hle : (∑ j : Fin n, aWit σ j ^ 2) ≤ ∑ τ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit τ j ^ 2 :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    linarith
  -- Step 2: Apply algebraic Sard (`exists_regular_shift`) to choose regular shifts `εp, εm, R`.
  let ι := (Fin m × Bool) ⊕ Unit
  let e : ι ≃ Fin (2 * m + 1) := Fintype.equivFinOfCardEq (by simp [ι, mul_comm])
  let Q : Fin (2 * m + 1) → MvPolynomial (Fin n) ℝ := fun k =>
    match e.symm k with
    | .inl (r, true) => P r
    | .inl (r, false) => -P r
    | .inr () => ∑ j : Fin n, X j ^ 2
  let aBox : Fin (2 * m + 1) → ℝ := fun k =>
    match e.symm k with | .inl _ => δ / 4 | .inr () => R₀
  let bBox : Fin (2 * m + 1) → ℝ := fun k =>
    match e.symm k with | .inl _ => 3 * δ / 8 | .inr () => R₀ + 1
  obtain ⟨shift, hshift_box, hreg⟩ := exists_regular_shift Q aBox bBox fun k => by
    dsimp only [aBox, bBox]
    cases e.symm k <;> linarith
  let εp : Fin m → ℝ := fun r => shift (e (.inl (r, true)))
  let εm : Fin m → ℝ := fun r => shift (e (.inl (r, false)))
  let R : ℝ := shift (e (.inr ()))
  have hεp_box : ∀ r : Fin m, δ / 4 < εp r ∧ εp r < 3 * δ / 8 := fun r => by
    simpa only [εp, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inl (r, true)))
  have hεm_box : ∀ r : Fin m, δ / 4 < εm r ∧ εm r < 3 * δ / 8 := fun r => by
    simpa only [εm, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inl (r, false)))
  have hR_box : R₀ < R ∧ R < R₀ + 1 := by
    simpa only [R, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inr ()))
  have haWit_R : ∀ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 < R := fun σ =>
    lt_trans (haWit_R₀ σ) hR_box.1
  let Qshift : Fin (2 * m + 1) → MvPolynomial (Fin n) ℝ := fun k => Q k - C (shift k)
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    if b then P r - C (εp r) else -P r - C (εm r)
  have hQshift_inl : ∀ r b, Qshift (e (.inl (r, b))) = hPoly r b := fun r b => by
    cases b <;> simp [Qshift, Q, hPoly, εp, εm]
  have hQshift_inr : Qshift (e (.inr ())) = (∑ j : Fin n, X j ^ 2) - C R := by
    simp [Qshift, Q, R]
  have hpderiv_sph : ∀ j x, eval x (pderiv j (Qshift (e (.inr ())))) = 2 * x j := fun j x => by
    rw [hQshift_inr, map_sub, pderiv_C, sub_zero]
    have hpd := pderiv_sum_pow_even (n := n) 1 j
    simp only [Nat.cast_one, mul_one, show 2 - 1 = 1 from rfl, pow_one] at hpd
    rw [hpd, map_mul, eval_C, eval_X]
  have hhPoly_deg : ∀ r b, (hPoly r b).totalDegree ≤ d := fun r b => by
    cases b
    · exact (totalDegree_sub _ _).trans (max_le (by simpa using hd r) (by simp))
    · exact (totalDegree_sub _ _).trans (max_le (hd r) (by simp))
  -- Step 3: Deduce the three transversality conditions `hT1`, `hT2`, `hT3` from regularity.
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let idxS (S : Finset (Fin m)) (s : Fin m → Bool) : Finset (Fin (2 * m + 1)) :=
    S.image fun r => e (.inl (r, s r))
  let wOf (lam : Fin m → ℝ) (μ : ℝ) (k : Fin (2 * m + 1)) : ℝ :=
    match e.symm k with | .inl (r, _) => lam r | .inr () => μ
  have hreg_ortho : ∀ (I : Finset (Fin (2 * m + 1))) (x : Fin n → ℝ) (w : Fin (2 * m + 1) → ℝ),
      (∀ k ∈ I, eval x (Qshift k) = 0) →
      (∀ j : Fin n, ∑ k ∈ I, w k * eval x (pderiv j (Qshift k)) = 0) →
      ∀ k ∈ I, w k = 0 := by
    intro I x w hzero hgrad
    obtain ⟨v, hv⟩ := hreg I x hzero fun k => w k.val
    have hsum : ∑ k ∈ I, w k ^ 2 = 0 := by
      calc ∑ k ∈ I, w k ^ 2
          = ∑ k ∈ I, w k * ∑ j : Fin n, eval x (pderiv j (Qshift k)) * v j :=
            Finset.sum_congr rfl fun k hk => by
              have hstep := congrFun hv ⟨k, hk⟩
              rw [fderiv_tuple_apply (f := fun i : I => Qshift i.val)] at hstep
              rw [hstep, sq]
        _ = ∑ j : Fin n, (∑ k ∈ I, w k * eval x (pderiv j (Qshift k))) * v j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hgrad j, zero_mul]
    intro k hk
    exact sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun i _ => sq_nonneg (w i)) hk).trans_eq hsum) (sq_nonneg _)
  have hzero_of_all : ∀ {S : Finset (Fin m)} {s : Fin m → Bool} {x : Fin n → ℝ},
      (∀ r ∈ S, eval x (hPoly r (s r)) = 0) → ∀ k ∈ idxS S s, eval x (Qshift k) = 0 := by
    intro S s x hall _ hk
    rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    rw [hQshift_inl]
    exact hall r hr
  have hT1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S hS s x _
    by_contra hall
    push Not at hall
    have hle : Module.finrank ℝ (idxS S s → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective
        (f := (fderiv ℝ (fun y : Fin n → ℝ => fun k : idxS S s => eval y (Qshift k)) x).toLinearMap)
        (hreg (idxS S s) x (hzero_of_all hall))
    have hcard : #(idxS S s) = n + 1 := by
      rw [Finset.card_image_of_injective S fun _ _ h =>
        congrArg Prod.fst (Sum.inl.inj (e.injective h)), hS]
    simp only [Module.finrank_pi, Fintype.card_coe, hcard, Fintype.card_fin] at hle
    omega
  have hT2 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly BX S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S _ _ s x ⟨_, lam, ⟨r0, hr0S, hr0⟩, _, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hgradI : ∀ j : Fin n,
        ∑ k ∈ idxS S s, wOf lam 0 k * eval x (pderiv j (Qshift k)) = 0 := fun j => by
      rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst (Sum.inl.inj (e.injective h))]
      simpa only [wOf, Equiv.symm_apply_apply, hQshift_inl] using hgrad j
    have h0 := hreg_ortho (idxS S s) x (wOf lam 0) (hzero_of_all hall) hgradI
      (e (.inl (r0, s r0))) (Finset.mem_image_of_mem _ hr0S)
    simp only [wOf, Equiv.symm_apply_apply] at h0
    rw [h0, abs_zero] at hr0
    norm_num at hr0
  have hT3 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly BX R S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S _ _ s x ⟨_, hsq, lam, μ, hor1, _, _, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hsph_not : e (.inr ()) ∉ idxS S s := by simp [idxS]
    have hzero : ∀ k ∈ insert (e (.inr ())) (idxS S s), eval x (Qshift k) = 0 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · simp only [hQshift_inr, map_sub, map_sum, map_pow, eval_X, eval_C]
        linarith
      · exact hzero_of_all hall k hkS
    have hgradI : ∀ j : Fin n,
        ∑ k ∈ insert (e (.inr ())) (idxS S s), wOf lam μ k * eval x (pderiv j (Qshift k)) = 0 :=
      fun j => by
        rw [Finset.sum_insert hsph_not,
          Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst (Sum.inl.inj (e.injective h)),
          hpderiv_sph]
        simp only [wOf, Equiv.symm_apply_apply, hQshift_inl]
        linarith [hgrad j]
    have h0 := hreg_ortho (insert (e (.inr ())) (idxS S s)) x (wOf lam μ) hzero hgradI
    rcases hor1 with ⟨r0, hr0S, hr0⟩ | hμ1
    · have hlr := h0 (e (.inl (r0, s r0)))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr0S))
      simp only [wOf, Equiv.symm_apply_apply] at hlr
      rw [hlr, abs_zero] at hr0
      norm_num at hr0
    · have hμ0 := h0 (e (.inr ())) (Finset.mem_insert_self _ _)
      simp only [wOf, Equiv.symm_apply_apply] at hμ0
      rw [hμ0, abs_zero] at hμ1
      norm_num at hμ1
  -- Step 4: Obtain uniform tube width `τ` and apply Pascal double-tube wall splitting.
  obtain ⟨τ, hτ_pos, hτ_lt, hτ1, hτ23⟩ :=
    exists_good_tube_width hPoly hδ_pos hT1 hT2 hT3
  have hbase_all := fun S s =>
    compBound_tube_base hPoly hhPoly_deg hτ_pos hτ1 hτ23 S s
  have hUall_bound := compBound_warren_pascal (d := d) P εp εm (R := R) hτ_pos hbase_all
  -- Step 5: Distinct realized sign patterns place witnesses in distinct components of `Uall`.
  let Uall : Set BX :=
    {x : BX | ∀ i : Fin m, εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)}
  let aX : {σ // σ ∈ 𝒮} → BX := fun σ => ⟨aWit σ, le_of_lt (haWit_R σ)⟩
  have haX_pos : ∀ (σ : {σ // σ ∈ 𝒮}) (i : Fin m), σ.val i = true → 0 < eval (aWit σ) (P i) :=
    fun σ i ht => (haWit σ i).2.mp ht
  have haX_neg : ∀ (σ : {σ // σ ∈ 𝒮}) (i : Fin m), σ.val i = false → eval (aWit σ) (P i) < 0 := by
    intro σ i hf
    rcases lt_or_gt_of_ne (haWit σ i).1 with h | h
    · exact h
    · exact absurd ((haWit σ i).2.mpr h) (by simp [hf])
  have haX_mem : ∀ σ : {σ // σ ∈ 𝒮}, aX σ ∈ Uall := by
    intro σ i
    have hδi := hδ_le σ i
    have hεpi := (hεp_box i).2
    have hεmi := (hεm_box i).2
    rcases lt_or_gt_of_ne (haWit σ i).1 with hneg | hpos
    · rw [abs_of_neg hneg] at hδi
      exact Or.inr (by linarith)
    · rw [abs_of_pos hpos] at hδi
      exact Or.inl (by linarith)
  have haX_sep : ∀ σ₁ σ₂ : {σ // σ ∈ 𝒮}, σ₁ ≠ σ₂ →
      aX σ₂ ∉ connectedComponentIn Uall (aX σ₁) := by
    intro σ₁ σ₂ hne hconn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hne (Subtype.ext h))
    let Opos : Set BX := {x : BX | 0 < eval x.val (P i)}
    let Oneg : Set BX := {x : BX | eval x.val (P i) < 0}
    have hOpos_open : IsOpen Opos :=
      isOpen_lt continuous_const ((continuous_eval (P i)).comp continuous_subtypeVal)
    have hOneg_open : IsOpen Oneg :=
      isOpen_lt ((continuous_eval (P i)).comp continuous_subtypeVal) continuous_const
    have hcov : connectedComponentIn Uall (aX σ₁) ⊆ Opos ∪ Oneg := fun x hx => by
      rcases connectedComponentIn_subset Uall (aX σ₁) hx i with hpos | hneg
      · exact Or.inl (show 0 < eval x.val (P i) by linarith [(hεp_box i).1])
      · exact Or.inr (show eval x.val (P i) < 0 by linarith [(hεm_box i).1])
    have h1_mem : aX σ₁ ∈ connectedComponentIn Uall (aX σ₁) := mem_connectedComponentIn (haX_mem σ₁)
    have hboth : (connectedComponentIn Uall (aX σ₁) ∩ Opos).Nonempty ∧
        (connectedComponentIn Uall (aX σ₁) ∩ Oneg).Nonempty := by
      cases h1 : σ₁.val i <;> cases h2 : σ₂.val i
      · exact absurd (h1.trans h2.symm) hi
      · exact ⟨⟨aX σ₂, hconn, haX_pos σ₂ i h2⟩, ⟨aX σ₁, h1_mem, haX_neg σ₁ i h1⟩⟩
      · exact ⟨⟨aX σ₁, h1_mem, haX_pos σ₁ i h1⟩, ⟨aX σ₂, hconn, haX_neg σ₂ i h2⟩⟩
      · exact absurd (h1.trans h2.symm) hi
    obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponentIn Opos Oneg
      hOpos_open hOneg_open hcov hboth.1 hboth.2
    exact not_lt_of_gt (show 0 < eval z.val (P i) from hz1) hz2
  have haX_inj : Function.Injective aX := fun σ₁ σ₂ hEq => by
    by_contra hne
    exact haX_sep σ₁ σ₂ hne (hEq ▸ mem_connectedComponentIn (haX_mem σ₁))
  let F𝒮 : Finset BX := Finset.univ.image aX
  have hF𝒮_sep : CompSeparated Uall F𝒮 := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩
      exact haX_mem σ
    · rcases Finset.mem_image.mp hx with ⟨σ₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨σ₂, _, rfl⟩
      exact haX_sep σ₁ σ₂ (fun h => hxy (by rw [h]))
  have hcard : #F𝒮 = #𝒮 := by
    rw [Finset.card_image_of_injective _ haX_inj, Finset.card_univ, Fintype.card_coe]
  exact hcard ▸ hUall_bound F𝒮 hF𝒮_sep

/-- **5. Closed-form zero-log Warren real polynomial strict sign-pattern bound**
(*Trans. AMS* 1968): for `1 ≤ n ≤ m` and `2 ≤ d`, the number of strict sign patterns is at most
`2 * (2 * e * (2 * d + 1) * m / n) ^ n`. -/
theorem card_strictSignPatterns_mvPoly_closed_le {n m d : ℕ} (_hn : 1 ≤ n) (hnm : n ≤ m)
    (hd₂ : 2 ≤ d) (P : Fin m → MvPolynomial (Fin n) ℝ) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Fin m → Bool))
    (h𝒮 : ∀ σ ∈ 𝒮, ∃ x : Fin n → ℝ, ∀ i : Fin m,
      eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i))) :
    (#𝒮 : ℝ) ≤ 2 * (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
  have hbase := card_strictSignPatterns_mvPoly_le P hd 𝒮 h𝒮
  rw [max_eq_left hd₂, min_eq_left hnm] at hbase
  have h1_le : 1 ≤ 2 * (2 * d + 1) ^ n := by
    have hpow : 1 ≤ (2 * d + 1) ^ n := Nat.one_le_pow n (2 * d + 1) (by omega)
    omega
  have hsum_nat :
      1 + 2 * (2 * d + 1) ^ n * ∑ k ∈ Icc 1 n, 2 ^ k * m.choose k ≤
      2 * (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k := by
    have hsplit : (∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k) =
        1 + ∑ k ∈ Icc 1 n, 2 ^ k * m.choose k := by
      rw [Finset.sum_range_succ', add_comm, ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_add' (fun k => 2 ^ k * m.choose k) 0 n 1, Nat.Ico_zero_eq_range]
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
    rw [hsplit, mul_add, mul_one]
    omega
  have hnat : #𝒮 ≤ 2 * (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k :=
    hbase.trans hsum_nat
  have hreal : (#𝒮 : ℝ) ≤
      2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ) := by
    exact_mod_cast hnat
  have hpow_sum :
      (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ)) ≤
        (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn) (Nat.cast_nonneg _)
  calc (#𝒮 : ℝ)
      ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ) := hreal
    _ ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ((2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_sum (by positivity)
    _ ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ((2 : ℝ) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Cslib.sum_choose_le_exp_one_mul_div_pow hnm) (by positivity))
          (by positivity)
    _ = 2 * (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
        have hmul_pow :
            ((2 * d + 1 : ℕ) : ℝ) ^ n * ((2 : ℝ) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n) =
            (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
        linarith

end WarrenSignPatterns

end Cslib.ForMathlib.MvPolynomial

end
