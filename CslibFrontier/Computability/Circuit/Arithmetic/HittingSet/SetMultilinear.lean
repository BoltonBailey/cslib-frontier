/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Basic
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.HittingSet
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConcentratingShiftSet
import CslibFrontier.Foundations.Data.MvPolynomial.WeightedHomogeneous
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Colour components, set-partitioned hitting sets, and set-multilinear depth-three circuits

Given a variable colouring `c : σ → Fin r`, the *colour degree* of a monomial is its vector of
degrees in each colour (`colorWeight c`), `colorComponent c ε f` extracts the component of colour
degree `ε`, and `colorPart c f` extracts the component of colour degree `(1, …, 1)`.

Over a field of characteristic zero, this module builds the colour-decomposition hitting-set
pipeline of [Shpilka2026, §3] and its bounded-colour-degree recursion:

1. **Colour-component evaluation:** non-vanishing of `colorComponent c ε G` at a point `x`
   transfers to `G` via iterated forward differences
   (`exists_eval_ne_zero_of_eval_colorComponent_ne_zero`), and for `colorPart c G` via
   inclusion–exclusion (`colorPart_ne_zero`, `exists_eval_ne_zero_of_eval_colorPart_ne_zero`,
   [Shpilka2026, Lemmas 3.1–3.2]).
2. **Derivative-closed spaces:** colour components inherit split rank (`splitRankLE_colorComponent`,
   `splitRankLE_colorPart`), and a polynomial homogeneous of colour degree `ε ≤ 1` with split rank
   at most `w` across unions of colour classes lies in a derivative-closed space of dimension at
   most `2 ^ r * w` (`exists_pderiv_closed_of_colorHomogeneous`, `exists_pderiv_closed_colorPart`,
   [Shpilka2026, Lemma 3.3]).
3. **Bounded colour degree (`colorHittingSet`):** recursing on the colour-degree bound `δ` via
   one derivative per colour hits colour-homogeneous polynomials of degree at most `δ` per colour
   (`exists_mem_colorHittingSet_eval_ne_zero`, `card_colorHittingSet_le`).
4. **Set-partitioned polynomials (`logHittingSetOn`, `setPartitionedHittingSetEquiv`,
   `setPartitionedHittingSet`):** combining a set of concentrating shifts with
   `Cslib.perfectHashFamily` and `logHittingSet` along an explicit variable numbering
   `e : σ ≃ Fin N` yields a hitting set for set-partitioned polynomials
   (`exists_mem_setPartitionedHittingSetEquiv_eval_ne_zero`,
   `card_setPartitionedHittingSetEquiv_le`, with membership lemma
   `mem_setPartitionedHittingSetEquiv`, [Shpilka2026, Lemma 3.4]). Instantiating `e` with
   `Fintype.equivFin σ` gives `setPartitionedHittingSet`
   (`exists_mem_setPartitionedHittingSet_eval_ne_zero`, `card_setPartitionedHittingSet_le`).
5. **Set-multilinear depth-three circuits (`blockPower`, `setMultilinearHittingSet`):** over `n`
   blocks of `d` variables, `blockPower` maps `x (j, i) ↦ x j ^ (i + 1)` and feeds into
   `boundedDegreeShifts` (from `ConcentratingShiftSet`) and `setPartitionedHittingSet`, giving a
   hitting set of size `poly (n, d, s) * (d + 1) ^ (⌊lg s⌋ + 1)` for set-partitioned polynomials
   of split rank at most `s` (`isHittingSet_setMultilinearHittingSet`) and in particular sums of
   `s` products of `n` block-linear forms (`isHittingSet_setMultilinearHittingSet_sum_prod`,
   [Shpilka2026, Theorem 1.2] in characteristic zero).

## Main definitions

* `colorWeight`, `colorComponent`, `colorPart`: colour degree, component, and `(1, …, 1)` part.
* `colorHittingSet`: recursive hitting set for colour-homogeneous polynomials of bounded degree.
* `logHittingSetOn`, `setPartitionedHittingSetEquiv`, `setPartitionedHittingSet`:
  derivative-closed and shift-based hitting sets.
* `blockPower`, `blockPowerPoint`, `setMultilinearHittingSet`: block-power substitution and
  set-multilinear hitting set.

## Main results

* `coeff_sum_smul_aeval_C_mul_X`, `exists_eval_ne_zero_of_eval_colorComponent_ne_zero`: forward-
  difference evaluation of colour components.
* `colorPart_ne_zero`, `exists_eval_ne_zero_of_eval_colorPart_ne_zero`: [Shpilka2026, Lemmas
  3.1–3.2].
* `splitRankLE_colorComponent`, `splitRankLE_colorPart`,
  `exists_pderiv_closed_of_colorHomogeneous`, `exists_pderiv_closed_colorPart`:
  [Shpilka2026, Lemma 3.3].
* `exists_mem_colorHittingSet_eval_ne_zero`, `card_colorHittingSet_le`: hitting set for bounded
  colour degree.
* `isHittingSet_logHittingSetOn`, `card_logHittingSetOn_le`,
  `exists_mem_setPartitionedHittingSetEquiv_eval_ne_zero`, `card_setPartitionedHittingSetEquiv_le`,
  `exists_mem_setPartitionedHittingSet_eval_ne_zero`, `card_setPartitionedHittingSet_le`:
  [Shpilka2026, Lemma 3.4].
* `isHittingSet_setMultilinearHittingSet`, `isHittingSet_setMultilinearHittingSet_sum_prod`,
  `card_setMultilinearHittingSet_le`: [Shpilka2026, Theorem 1.2] in characteristic zero.

## References

* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], Theorem 1.2, §3–§4, Lemmas 3.1–3.4 (unrefereed preprint)
* [A. Shpilka, *Polynomial-size hitting sets for any-order read-once algebraic branching
  programs with bounded individual degrees*][Shpilka2026Rev1], §3 (unrefereed preprint)
-/

/-! ## Colour degrees, components, and the colour part -/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

variable {σ F : Type*} [CommSemiring F] {r : ℕ}

/-- The weight of a variable: one in the coordinate of its colour. -/
noncomputable def colorWeight (c : σ → Fin r) (v : σ) : Fin r →₀ ℕ := Finsupp.single (c v) 1

/-- The degree at colour `j` sums the exponents of variables of that colour. -/
theorem weight_colorWeight_apply (c : σ → Fin r) (d : σ →₀ ℕ) (j : Fin r) :
    Finsupp.weight (colorWeight c) d j = ∑ v ∈ d.support, if c v = j then d v else 0 := by
  rw [Finsupp.weight_apply, Finsupp.coe_sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [colorWeight, Finsupp.single_apply, eq_comm]

variable (r) in
/-- The colour degree `(1, …, 1)`. -/
noncomputable def colorOnes : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

/-- The component of colour degree `ε`: the sum of the monomials of a polynomial whose degree in
the variables of colour `i` is `ε i`, for every `i`. -/
noncomputable def colorComponent (c : σ → Fin r) (ε : Fin r →₀ ℕ) :
    MvPolynomial σ F →ₗ[F] MvPolynomial σ F :=
  weightedHomogeneousComponent (colorWeight c) ε

/-- The sum of the monomials of a polynomial that contain exactly one variable of each colour,
to the first power. -/
noncomputable def colorPart (c : σ → Fin r) : MvPolynomial σ F →ₗ[F] MvPolynomial σ F :=
  weightedHomogeneousComponent (colorWeight c) (colorOnes r)

end Cslib.Circuits.Arithmetic

end

/-! ## Evaluating colour components via iterated forward differences -/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

variable {σ F : Type*} {r : ℕ}

/-- The `n`-th forward difference at `0` of `k ↦ k ^ j`, for `j ≤ n`, as an alternating sum. -/
private theorem sum_neg_one_pow_mul_choose_mul_pow [CommRing F] {j n : ℕ} (h : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ (n - k) * (n.choose k : F) * (k : F) ^ j =
      if j = n then (n.factorial : F) else 0 := by
  have key := fwdDiff_iter_eq_sum_shift (1 : F) (fun a : F => a ^ j) n 0
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at key
  obtain rfl | hlt := h.eq_or_lt
  · simpa [fwdDiff_iter_eq_factorial] using key.symm
  · simpa [fwdDiff_iter_pow_eq_zero_of_lt hlt, hlt.ne] using key.symm

/-- The coefficient at `ε` of a polynomial `T` in `r` variables, times `∏ i, (ε i)!`, is the
coefficient of `z ^ ∑ i, ε i` in the iterated forward difference at `0`, of order `ε i` in
`y i`, of the univariate polynomials `T (y i * z)`. -/
theorem coeff_sum_smul_aeval_C_mul_X [CommRing F] (ε : Fin r →₀ ℕ)
    (T : MvPolynomial (Fin r) F) :
    (∑ y ∈ Fintype.piFinset fun i => Finset.range (ε i + 1),
      (∏ i, (-1 : F) ^ (ε i - y i) * ((ε i).choose (y i) : F)) •
        aeval (fun i => Polynomial.C (y i : F) * Polynomial.X) T).coeff (∑ i, ε i) =
      (∏ i, ((ε i).factorial : F)) * T.coeff ε := by
  classical
  induction T using MvPolynomial.induction_on' with
  | monomial e a =>
    have hy (y : Fin r → ℕ) :
        aeval (fun i => Polynomial.C (y i : F) * Polynomial.X) (monomial e a) =
          Polynomial.C (a * ∏ i, (y i : F) ^ e i) * Polynomial.X ^ ∑ i, e i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    simp only [hy, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_mul_X_pow, smul_eq_mul, coeff_monomial]
    by_cases hD : ∑ i, ε i = ∑ i, e i
    · simp only [hD, ↓reduceIte, mul_left_comm _ a, ← Finset.prod_mul_distrib]
      rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun i => Finset.range (ε i + 1))
        fun i k => (-1 : F) ^ (ε i - k) * ((ε i).choose k : F) * (k : F) ^ e i]
      rcases eq_or_ne e ε with rfl | he
      · simpa only [sum_neg_one_pow_mul_choose_mul_pow le_rfl, ↓reduceIte] using mul_comm a _
      · obtain ⟨i, hi⟩ : ∃ i, e i < ε i := by
          by_contra! hle
          exact he (Finsupp.ext fun i =>
            ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hD i (Finset.mem_univ i)).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [sum_neg_one_pow_mul_choose_mul_pow hi.le, hi.ne])]
        simp [Ne.symm he]
    · simp [hD, show ε ≠ e from fun h => hD (h ▸ rfl)]
  | add p q hp hq =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, Polynomial.coeff_add, hp, hq, ← mul_add]
    rfl

/-- If every linear-in-`z` colour scaling `v ↦ (φ k (c v)).eval z * x v` annihilates `G` for all
`z ∈ Λ` with `G.totalDegree < Λ.card`, then the weighted sum of `aeval (φ k)` applied to the
colour-degree specialization of `G` at `x` vanishes identically as a univariate polynomial. -/
private theorem sum_smul_aeval_colorWeight_eq_zero {ι : Type*} [CommRing F] [IsDomain F]
    (c : σ → Fin r) {G : MvPolynomial σ F} {x : σ → F} {Λ : Finset F}
    (hΛ : G.totalDegree < Λ.card) (s : Finset ι) (w : ι → F)
    (φ : ι → Fin r → Polynomial F) (hφ : ∀ k i, (φ k i).natDegree ≤ 1)
    (hzero : ∀ z ∈ Λ, ∀ k ∈ s, eval (fun v => (φ k (c v)).eval z * x v) G = 0) :
    ∑ k ∈ s, w k • aeval (φ k) (aeval (fun v => monomial (colorWeight c v) (x v)) G) = 0 := by
  have hcomp (k : ι) : aeval (φ k) (aeval (fun v => monomial (colorWeight c v) (x v)) G) =
      aeval (fun v => Polynomial.C (x v) * φ k (c v)) G := by
    rw [← AlgHom.comp_apply, comp_aeval]
    exact congrArg (fun f => aeval f G) (funext fun v => by simp [colorWeight, aeval_monomial])
  simp_rw [hcomp]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Λ (fun z hz => ?_)
    (lt_of_le_of_lt ?_ hΛ)
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.eval_smul, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    have hev : aeval (fun i => (Polynomial.aeval z) (Polynomial.C (x i) * φ k (c i))) G =
        eval (fun v => (φ k (c v)).eval z * x v) G :=
      congrArg (fun f => eval f G) (funext fun v => by simp [mul_comm])
    rw [hev, hzero z hz k hk, smul_zero]
  · nat_degree
    exact (aeval_natDegree_le (n := 1) G le_rfl _ fun v =>
      (Polynomial.natDegree_C_mul_le _ _).trans (hφ _ _)).trans_eq (mul_one _)

/-- If the component of colour degree `ε` of `G` does not vanish at `x`, over a field of
characteristic zero, then `G` does not vanish at one of the points obtained from `x` by scaling
the variables of colour `i` by `z * y i`, for natural numbers `y i ≤ ε i` and an element `z` of
`Λ`, a set with more than `G.totalDegree` elements. The case `ε = (1, …, 1)` is
[Shpilka2026, Lemma 3.2]. -/
theorem exists_eval_ne_zero_of_eval_colorComponent_ne_zero [Field F] [CharZero F]
    (c : σ → Fin r) (ε : Fin r →₀ ℕ) {G : MvPolynomial σ F} {x : σ → F} {Λ : Finset F}
    (hΛ : G.totalDegree < Λ.card) (hx : MvPolynomial.eval x (colorComponent c ε G) ≠ 0) :
    ∃ z ∈ Λ, ∃ y : Fin r → ℕ, (∀ i, y i ≤ ε i) ∧
      MvPolynomial.eval (fun v => z * (y (c v) : F) * x v) G ≠ 0 := by
  by_contra! h
  have hQ := sum_smul_aeval_colorWeight_eq_zero c hΛ
    (Fintype.piFinset fun i => Finset.range (ε i + 1))
    (fun y => ∏ i, (-1 : F) ^ (ε i - y i) * ((ε i).choose (y i) : F))
    (fun y i => Polynomial.C (y i : F) * Polynomial.X)
    (fun _ _ => by nat_degree) fun z hz y hy => by
      simpa [mul_comm z] using h z hz y fun i =>
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hy i))
  have hcoeff := coeff_sum_smul_aeval_C_mul_X ε
    (aeval (fun v => monomial (colorWeight c v) (x v)) G)
  rw [hQ, Polynomial.coeff_zero, coeff_aeval_monomial] at hcoeff
  exact hx ((mul_eq_zero.1 hcoeff.symm).resolve_left
    (Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))

end Cslib.Circuits.Arithmetic

end

/-! ## Derivative-closed spaces for colour-homogeneous polynomials -/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)
open Cslib.ForMathlib.MvPolynomial (pderiv_eq_zero_of_mem_supported)

section Split

variable {σ R : Type*} [CommSemiring R] {r : ℕ}

private theorem weight_colorWeight_eq_zero {c : σ → Fin r} {d : σ →₀ ℕ} {j : Fin r}
    (h : ∀ v ∈ d.support, c v ≠ j) : Finsupp.weight (colorWeight c) d j = 0 := by
  rw [weight_colorWeight_apply]
  exact Finset.sum_eq_zero fun v hv => ite_eq_right (h v hv)

private theorem whc_mem_supported {M : Type*} [AddCommMonoid M] {U : Set σ}
    {P : MvPolynomial σ R} (hP : P ∈ supported R U) (w : σ → M) (n : M) :
    weightedHomogeneousComponent w n P ∈ supported R U := by
  classical
  refine mem_supported.2 fun i hi => mem_supported.1 hP ?_
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 (Finset.mem_coe.1 hi)
  exact Finset.mem_coe.2 ((mem_vars_iff_mem_support i).2
    ⟨d, Finset.mem_of_mem_filter d (support_weightedHomogeneousComponent n P ▸ hd), hid⟩)

/-- The component of a colour degree of a product across a set of colours is the product of the
components of the restrictions of the degree to the two sides. -/
private theorem colorComponent_mul (c : σ → Fin r) (ε : Fin r →₀ ℕ) (I : Finset (Fin r))
    {P Q : MvPolynomial σ R} (hP : P ∈ supported R (c ⁻¹' (I : Set (Fin r))))
    (hQ : Q ∈ supported R (c ⁻¹' (I : Set (Fin r)))ᶜ) :
    colorComponent c ε (P * Q) =
      weightedHomogeneousComponent (colorWeight c) (ε.filter (· ∈ I)) P *
        weightedHomogeneousComponent (colorWeight c) (ε.filter (· ∉ I)) Q := by
  classical
  ext d
  rw [colorComponent, coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul,
    ← Finset.sum_const_zero, ← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    ite_zero_mul_ite_zero]
  by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
  · rw [h0, ite_self, ite_self]
  have hw {S : Set (Fin r)} {A : MvPolynomial σ R} {m : σ →₀ ℕ} (hA : A ∈ supported R (c ⁻¹' S))
      (hm : A.coeff m ≠ 0) {j : Fin r} (hj : j ∉ S) : Finsupp.weight (colorWeight c) m j = 0 :=
    weight_colorWeight_eq_zero fun v hv e => hj <| e ▸ mem_supported.1 hA
      (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨m, mem_support_iff.2 hm, hv⟩))
  have hw1 (j : Fin r) (hj : j ∉ I) : Finsupp.weight (colorWeight c) x.1 j = 0 :=
    hw (S := (I : Set (Fin r))) hP (left_ne_zero_of_mul h0) hj
  have hw2 (j : Fin r) (hj : j ∈ I) : Finsupp.weight (colorWeight c) x.2 j = 0 :=
    hw (S := (I : Set (Fin r))ᶜ) (Set.preimage_compl.symm ▸ hQ) (right_ne_zero_of_mul h0)
      (not_not.2 hj)
  refine if_congr ?_ rfl rfl
  rw [← Finset.mem_antidiagonal.1 hx, map_add]
  simp only [Finsupp.ext_iff, add_apply, Finsupp.filter_apply]
  refine ⟨fun h => ⟨fun j => ?_, fun j => ?_⟩, fun ⟨h1, h2⟩ j => ?_⟩
  · by_cases hjI : j ∈ I <;> simp [hjI, hw1, hw2, ← h j]
  · by_cases hjI : j ∈ I <;> simp [hjI, hw1, hw2, ← h j]
  · by_cases hjI : j ∈ I <;> simp [hjI, h1 j, h2 j]

/-- The component of a colour degree of a polynomial inherits its split rank across the
variables of a set of colours. -/
theorem splitRankLE_colorComponent (c : σ → Fin r) (ε : Fin r →₀ ℕ) (I : Finset (Fin r)) {w : ℕ}
    {G : MvPolynomial σ R} (hG : SplitRankLE (c ⁻¹' (I : Set (Fin r))) w G) :
    SplitRankLE (c ⁻¹' (I : Set (Fin r))) w (colorComponent c ε G) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hG
  refine ⟨fun i => weightedHomogeneousComponent (colorWeight c) (ε.filter (· ∈ I)) (p i),
    fun i => weightedHomogeneousComponent (colorWeight c) (ε.filter (· ∉ I)) (q i),
    fun i => whc_mem_supported (hp i) _ _, fun i => whc_mem_supported (hq i) _ _, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => colorComponent_mul c ε I (hp i) (hq i)

/-- The colour part of a polynomial inherits its split rank across the variables of a set of
colours. -/
theorem splitRankLE_colorPart (c : σ → Fin r) (I : Finset (Fin r)) {w : ℕ}
    {G : MvPolynomial σ R} (hG : SplitRankLE (c ⁻¹' (I : Set (Fin r))) w G) :
    SplitRankLE (c ⁻¹' (I : Set (Fin r))) w (colorPart c G) :=
  splitRankLE_colorComponent c (colorOnes r) I hG

end Split

variable {σ F : Type*} [Field F] {r : ℕ}

/-- A polynomial that is homogeneous of a colour degree that is zero at a colour has no variable
of that colour. -/
private theorem mem_supported_of_colorDegree_eq_zero (c : σ → Fin r) {ε : Fin r →₀ ℕ}
    {g : MvPolynomial σ F} (hg : IsWeightedHomogeneous (colorWeight c) g ε) {j : Fin r}
    (hj : ε j = 0) : g ∈ supported F {x | c x ≠ j} := by
  classical
  refine mem_supported.2 fun v hv e => ?_
  obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  exact Finsupp.mem_support_iff.1 hvd <| by
    simpa [e] using Finset.sum_eq_zero_iff.1 (show ∑ u ∈ d.support, (if c u = j then d u else 0) = 0
      by rw [← weight_colorWeight_apply, hg (mem_support_iff.1 hd), hj]) v hvd

/-- Every monomial of a polynomial that is homogeneous of a colour degree that is one at a colour
is a variable of that colour times a monomial in the variables of the other colours. -/
private theorem exists_eq_X_mul_of_mem_support (c : σ → Fin r) {ε : Fin r →₀ ℕ}
    {g : MvPolynomial σ F} (hg : IsWeightedHomogeneous (colorWeight c) g ε) {d : σ →₀ ℕ}
    (hd : d ∈ g.support) {j : Fin r} (hj : ε j = 1) :
    ∃ u M, c u = j ∧ M ∈ supported F {x | c x ≠ j} ∧ monomial d (g.coeff d) = X u * M := by
  classical
  have ha := mem_support_iff.1 hd
  have hsum : ∑ v ∈ d.support, (if c v = j then d v else 0) = 1 := by
    rw [← weight_colorWeight_apply, hg ha, hj]
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hu, ite_eq_left (ite_ne_right_iff.1 hne).1] at hsum
  have hdu : d u ≠ 0 := Finsupp.mem_support_iff.1 hu
  refine ⟨u, monomial (d.erase u) (g.coeff d), (ite_ne_right_iff.1 hne).1, ?_, ?_⟩
  · rw [mem_supported, vars_monomial ha, Finsupp.support_erase]
    exact fun v hv e => Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hv)
      (by simpa [e] using Finset.sum_eq_zero_iff.1 (show ∑ v ∈ d.support.erase u,
        (if c v = j then d v else 0) = 0 by omega) v hv)
  · rw [← pow_one (X u), ← monomial_single_add, show (1 : ℕ) = d u by omega,
      Finsupp.single_add_erase]

/-- The substitution of the constants `β` for the variables with a colour in `I`. -/
private noncomputable def partialEval (c : σ → Fin r) (I : Finset (Fin r)) (β : σ → F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun u => if c u ∈ I then C (β u) else X u

private theorem partialEval_mem_supported (c : σ → Fin r) (I : Finset (Fin r)) (β : σ → F)
    {s : Set σ} {p : MvPolynomial σ F} (hp : p ∈ supported F s) :
    partialEval c I β p ∈ supported F {u | u ∈ s ∧ c u ∉ I} :=
  aeval_mem_of_mem_supported hp _ fun u hu => by
    split_ifs with h
    · exact Subalgebra.algebraMap_mem _ (β u)
    · exact X_mem_supported.2 ⟨hu, h⟩

private theorem pderiv_partialEval_X_mul [DecidableEq σ] (c : σ → Fin r) {I : Finset (Fin r)}
    (β : σ → F) {v u : σ} (hv : c v ∉ I) (hu : c u = c v) {M : MvPolynomial σ F}
    (hM : M ∈ supported F {x | c x ≠ c v}) :
    pderiv v (partialEval c I β (X u * M)) = partialEval c (insert (c v) I)
      (fun x => if c x = c v then (if x = v then 1 else 0) else β x) (X u * M) := by
  have hM' : partialEval c (insert (c v) I)
      (fun x => if c x = c v then (if x = v then 1 else 0) else β x) M = partialEval c I β M :=
    aeval_congr_of_mem_supported hM fun x hx => by
      simp only [Finset.mem_insert, show c x ≠ c v from hx, false_or, ↓reduceIte]
  rw [map_mul (partialEval c _ _), map_mul (partialEval c _ _), hM', Derivation.leibniz,
    pderiv_eq_zero_of_mem_supported (partialEval_mem_supported c I β hM) fun h => h.1 rfl]
  simp [partialEval, hu, hv, pderiv_X, Pi.single_apply, apply_ite C, mul_comm]

/-- The derivative of a partial evaluation of a colour-homogeneous polynomial by a variable of a
new colour, in which the colour degree is one, is again a partial evaluation of the polynomial. -/
private theorem exists_pderiv_partialEval (c : σ → Fin r) {I : Finset (Fin r)} (β : σ → F)
    {v : σ} (hv : c v ∉ I) {ε : Fin r →₀ ℕ} {g : MvPolynomial σ F}
    (hg : IsWeightedHomogeneous (colorWeight c) g ε) (hε : ε (c v) = 1) :
    ∃ β', pderiv v (partialEval c I β g) = partialEval c (insert (c v) I) β' g := by
  classical
  refine ⟨fun x => if c x = c v then (if x = v then 1 else 0) else β x, ?_⟩
  rw [← support_sum_monomial_coeff g, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨u, M, hu, hM, h⟩ := exists_eq_X_mul_of_mem_support c hg hd hε
  exact h ▸ pderiv_partialEval_X_mul c β hv hu hM

/-- **A derivative-closed space for a colour-homogeneous polynomial**. If `g` is homogeneous of
a colour degree that is at most one in every colour, and has split rank at most `w` across the
variables of every set of colours, then it lies in a space of polynomials that is closed under
partial derivatives and has dimension at most `2 ^ r * w`. -/
theorem exists_pderiv_closed_of_colorHomogeneous (c : σ → Fin r) {ε : Fin r →₀ ℕ}
    (hε : ∀ i, ε i ≤ 1) {w : ℕ} {g : MvPolynomial σ F}
    (hg : MvPolynomial.IsWeightedHomogeneous (colorWeight c) g ε)
    (hsplit : ∀ I : Finset (Fin r), MvPolynomial.SplitRankLE (c ⁻¹' (I : Set (Fin r))) w g) :
    ∃ V : Submodule F (MvPolynomial σ F), (∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) ∧
      Module.Finite F V ∧ Module.finrank F V ≤ 2 ^ r * w ∧ g ∈ V := by
  let V := Submodule.span F
    (Set.range fun x : Finset (Fin r) × (σ → F) => partialEval c x.1 x.2 g)
  choose p q hp hq hpq using hsplit
  let W := Submodule.span F (Set.range fun x : Finset (Fin r) × Fin w => q x.1 x.2)
  have hVW : V ≤ W := Submodule.span_le.2 <| by
    rintro _ ⟨⟨I, β⟩, rfl⟩
    dsimp only
    rw [hpq I, map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_mul, show partialEval c I β (p I i) = C (aeval β (p I i)) by
        rw [← algebraMap_eq, ← aeval_algebraMap_apply]
        exact aeval_congr_of_mem_supported (hp I i) fun u hu => by
          simp [show c u ∈ I from hu, algebraMap_eq],
      show partialEval c I β (q I i) = q I i from
        (aeval_congr_of_mem_supported (hq I i) fun u hu => by simp [show c u ∉ I from hu]).trans
          (aeval_X_left_apply _),
      ← smul_eq_C_mul]
    exact W.smul_mem _ (Submodule.subset_span ⟨(I, i), rfl⟩)
  have : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range _)
  refine ⟨V, fun v f hf => ?_, Submodule.finiteDimensional_of_le hVW,
    (Submodule.finrank_mono hVW).trans <| (finrank_range_le_card _).trans_eq (by simp),
    Submodule.subset_span ⟨(∅, 0), by
      simp only [partialEval, Finset.notMem_empty, ↓reduceIte, aeval_X_left_apply]⟩⟩
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨⟨I, β⟩, rfl⟩ := hf
    by_cases hI : c v ∈ I
    · exact (pderiv_eq_zero_of_mem_supported
        (partialEval_mem_supported c I β (s := Set.univ) (by simp)) fun h => h.2 hI).symm ▸
          V.zero_mem
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hε (c v)) with h0 | h1
      · exact (pderiv_eq_zero_of_mem_supported (partialEval_mem_supported c I β
          (mem_supported_of_colorDegree_eq_zero c hg h0)) fun h => h.1 rfl).symm ▸ V.zero_mem
      · obtain ⟨β', h⟩ := exists_pderiv_partialEval c β hI hg h1
        exact h ▸ Submodule.subset_span ⟨(insert (c v) I, β'), rfl⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => exact map_add (pderiv (R := F) v) _ _ ▸ V.add_mem h₁ h₂
  | smul a _ _ h => exact Derivation.map_smul (pderiv (R := F) v) a _ ▸ V.smul_mem a h

/-- **A derivative-closed space for the colour part** [Shpilka2026, Lemma 3.3]. If `G` has split
rank at most `w` across the variables of every set of colours, then its colour part lies in a
space of polynomials that is closed under partial derivatives and has dimension at most
`2 ^ r * w`. -/
theorem exists_pderiv_closed_colorPart (c : σ → Fin r) {w : ℕ} {G : MvPolynomial σ F}
    (hG : ∀ I : Finset (Fin r), MvPolynomial.SplitRankLE (c ⁻¹' (I : Set (Fin r))) w G) :
    ∃ V : Submodule F (MvPolynomial σ F), (∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) ∧
      Module.Finite F V ∧ Module.finrank F V ≤ 2 ^ r * w ∧ colorPart c G ∈ V :=
  exists_pderiv_closed_of_colorHomogeneous c (ε := colorOnes r) (fun _ => le_rfl)
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    fun I => splitRankLE_colorPart c I (hG I)

end Cslib.Circuits.Arithmetic

end

/-! ## Evaluating the colour part via inclusion–exclusion -/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

variable {σ τ F : Type*} {r : ℕ}

/-- [Shpilka2026, Lemma 3.1]: the colour part of a polynomial is not zero if the polynomial has
a multilinear monomial of degree `r` whose variables have distinct colours. -/
theorem colorPart_ne_zero [CommSemiring F] (c : σ → Fin r) {G : MvPolynomial σ F}
    {m : σ →₀ ℕ} (hm : m ∈ G.support) (hmul : ∀ v, m v ≤ 1) (hc : Set.InjOn c m.support)
    (hcard : m.support.card = r) : colorPart c G ≠ 0 := by
  classical
  have hw : Finsupp.weight (colorWeight c) m = colorOnes r := by
    ext j
    have himg : m.support.image c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hc, hcard, Fintype.card_fin])
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ j)
    rw [weight_colorWeight_apply, Finset.sum_eq_single_of_mem v hv
      fun u hu huv => ite_eq_right fun h => huv (hc hu hv h)]
    simp [colorOnes, le_antisymm (hmul v) (Finsupp.mem_support_iff.1 hv).bot_lt]
  exact fun h => mem_support_iff.1 hm
    (by simpa [colorPart, coeff_weightedHomogeneousComponent, hw] using congrArg (·.coeff m) h)

private theorem eq_colorOnes_iff (e : Fin r →₀ ℕ) :
    e = colorOnes r ↔ e.support = Finset.univ ∧ ∑ j ∈ e.support, e j = r := by
  have hs : (colorOnes r).support = Finset.univ := by ext j; simp [colorOnes]
  refine ⟨fun h => ⟨h ▸ hs, by rw [h, hs]; simp [colorOnes]⟩, fun ⟨h, hd⟩ => ?_⟩
  ext j
  have h1 : ∀ i ∈ Finset.univ, 1 ≤ e i := fun i _ =>
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (h ▸ Finset.mem_univ i))
  simpa [colorOnes] using ((Finset.sum_eq_sum_iff_of_le h1).1 (by simp [← hd, h]) j
    (Finset.mem_univ j)).symm

/-- Inclusion–exclusion for the coefficient of `y₁ ⋯ yᵣ`, as in Ryser's formula: it is the
coefficient of `z ^ r` in the alternating sum, over the sets `J` of variables, of the
substitutions of `0` for the variables in `J` and `z` for the others. -/
private theorem coeff_sum_neg_one_pow_card_smul_aeval [CommRing F]
    (T : MvPolynomial (Fin r) F) :
    (∑ J : Finset (Fin r), (-1 : ℤ) ^ J.card •
      aeval (fun j => if j ∈ J then 0 else (Polynomial.X : Polynomial F)) T).coeff r =
      T.coeff (colorOnes r) := by
  classical
  induction T using MvPolynomial.induction_on' with
  | monomial e a =>
    have hJ (J : Finset (Fin r)) :
        aeval (fun j => if j ∈ J then 0 else (Polynomial.X : Polynomial F)) (monomial e a) =
          if J ∈ e.supportᶜ.powerset then
            Polynomial.C a * Polynomial.X ^ ∑ j ∈ e.support, e j else 0 := by
      rw [aeval_monomial, Finsupp.prod]
      simp only [Finset.mem_powerset]
      split_ifs with h
      · rw [← Finset.prod_pow_eq_pow_sum]
        exact congrArg _ (Finset.prod_congr rfl fun j hj => by
          simp [show j ∉ J from fun hjJ => Finset.mem_compl.1 (h hjJ) hj])
      · obtain ⟨j, hjJ, hj⟩ := Finset.not_subset.1 h
        rw [Finset.prod_eq_zero (i := j) (by simpa using hj)
          (by simp [hjJ, zero_pow (by simpa using hj)]), mul_zero]
    simp only [hJ, smul_ite, smul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul,
      Finset.sum_powerset_neg_one_pow_card, coeff_monomial]
    by_cases h : e.support = Finset.univ <;>
      simp [eq_colorOnes_iff, h, Polynomial.coeff_X_pow, eq_comm]
  | add p q hp hq =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, Polynomial.coeff_add, hp, hq]
    rfl

/-- [Shpilka2026, Lemma 3.2]: if the colour part of `G` does not vanish at `b`, then `G` does not
vanish at one of the points obtained from `b` by setting the variables with colour in a set `J`
to zero and scaling the others by an element `t` of `Λ`, a set with more than `G.totalDegree`
elements. -/
theorem exists_eval_ne_zero_of_eval_colorPart_ne_zero [CommRing F] [IsDomain F]
    (c : σ → Fin r) {G : MvPolynomial σ F} {b : σ → F} {Λ : Finset F}
    (hΛ : G.totalDegree < Λ.card) (hb : MvPolynomial.eval b (colorPart c G) ≠ 0) :
    ∃ t ∈ Λ, ∃ J : Finset (Fin r),
      MvPolynomial.eval (fun v => if c v ∈ J then 0 else t * b v) G ≠ 0 := by
  classical
  by_contra! h
  have hQ := sum_smul_aeval_colorWeight_eq_zero (x := b) c hΛ Finset.univ
    (fun J : Finset (Fin r) => (-1 : F) ^ J.card)
    (fun J j => if j ∈ J then 0 else Polynomial.X)
    (fun _ _ => by split_ifs <;> nat_degree) fun t ht J _ => by
      convert h t ht J using 3
      funext v
      by_cases hv : c v ∈ J <;> simp [hv]
  refine hb ?_
  rw [colorPart, ← coeff_aeval_monomial, ← coeff_sum_neg_one_pow_card_smul_aeval]
  simp only [← Int.cast_smul_eq_zsmul F, Int.cast_pow, Int.cast_neg, Int.cast_one, hQ,
    Polynomial.coeff_zero]

end Cslib.Circuits.Arithmetic

end

/-! ## Recursive hitting sets for bounded colour degree -/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

section ColorDegree

variable {σ F : Type*} [CommSemiring F] {r : ℕ}

/-- The entries of the colour degree of a monomial add up to its degree. -/
private theorem sum_weight_colorWeight (c : σ → Fin r) (d : σ →₀ ℕ) :
    ∑ j, Finsupp.weight (colorWeight c) d j = d.sum fun _ e => e := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, sum_apply, smul_apply,
    colorWeight, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- A polynomial that is homogeneous of a colour degree has total degree at most the sum of the
entries of the colour degree. -/
private theorem totalDegree_le_sum_of_isWeightedHomogeneous_colorWeight (c : σ → Fin r)
    {ε : Fin r →₀ ℕ} {p : MvPolynomial σ F} (hp : IsWeightedHomogeneous (colorWeight c) p ε) :
    p.totalDegree ≤ ∑ i, ε i :=
  Finset.sup_le fun d hd => by rw [← sum_weight_colorWeight c, hp (mem_support_iff.1 hd)]

/-- A polynomial that is homogeneous of a colour degree with entries at most one has total degree
at most the number of colours. -/
private theorem totalDegree_le_of_isWeightedHomogeneous_colorWeight (c : σ → Fin r)
    {ε : Fin r →₀ ℕ} (hε : ∀ i, ε i ≤ 1) {p : MvPolynomial σ F}
    (hp : IsWeightedHomogeneous (colorWeight c) p ε) : p.totalDegree ≤ r :=
  (totalDegree_le_sum_of_isWeightedHomogeneous_colorWeight c hp).trans
    ((Finset.sum_le_sum fun j _ => hε j).trans_eq (by simp))

/-- A monomial of colour degree positive at a colour has a variable of that colour. -/
private theorem exists_color_eq_of_weight_colorWeight_pos (c : σ → Fin r) {d : σ →₀ ℕ}
    {i : Fin r} (h : 1 ≤ Finsupp.weight (colorWeight c) d i) : ∃ v, c v = i ∧ 1 ≤ d v := by
  classical
  rw [weight_colorWeight_apply] at h
  obtain ⟨v, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 h)
  exact ⟨v, (ite_ne_right_iff.1 hne).1, Nat.one_le_iff_ne_zero.2 (ite_ne_right_iff.1 hne).2⟩

end ColorDegree

variable (F : Type*) [Field F] [CharZero F] {n r : ℕ}

open scoped Classical in
/-- The hitting set for the polynomials that are homogeneous of a colour degree with entries at
most `δ`, of split rank at most `w` across every set of colours and of total degree at most `D`.
For `δ = 0` it is the origin. For `δ + 1` its points are
`fun v => (z : F) * ((y (c v) : ℕ) : F) * a v + b v`, the point `z • (y ⊙ a) + b`, for a point
`b` of the set for `δ`, a point `a` of the logarithmic curve `logHittingSet F n (2 ^ r * w) r`,
a natural number `z ≤ D` and a zero-one vector `y : Fin r → Fin 2` indexed by the colours. -/
noncomputable def colorHittingSet (c : Fin n → Fin r) (w D : ℕ) : ℕ → Finset (Fin n → F)
  | 0 => {0}
  | δ + 1 => (colorHittingSet c w D δ ×ˢ logHittingSet F n (2 ^ r * w) r ×ˢ
      Finset.range (D + 1) ×ˢ (Finset.univ : Finset (Fin r → Fin 2))).image
      fun ⟨b, a, z, y⟩ v => (z : F) * ((y (c v) : ℕ) : F) * a v + b v

/-- **Hitting colour-homogeneous polynomials of bounded degree per colour.** Let `g` be a nonzero
polynomial, homogeneous of a colour degree with entries at most `δ`, of split rank at most `w`
across the variables of every set of colours and of total degree at most `D`. Then `g` does not
vanish at a point of `colorHittingSet F c w D δ`. -/
theorem exists_mem_colorHittingSet_eval_ne_zero (c : Fin n → Fin r) {ε : Fin r →₀ ℕ} {δ w : ℕ}
    (hε : ∀ i, ε i ≤ δ) {g : MvPolynomial (Fin n) F} (hg0 : g ≠ 0)
    (hg : MvPolynomial.IsWeightedHomogeneous (colorWeight c) g ε)
    (hsplit : ∀ I : Finset (Fin r), MvPolynomial.SplitRankLE (c ⁻¹' (I : Set (Fin r))) w g)
    {D : ℕ} (hD : g.totalDegree ≤ D) :
    ∃ x ∈ colorHittingSet F c w D δ, MvPolynomial.eval x g ≠ 0 := by
  classical
  induction δ generalizing ε g with
  | zero =>
    have hC := totalDegree_eq_zero_iff_eq_C.1 <| Nat.le_zero.1 <|
      (totalDegree_le_sum_of_isWeightedHomogeneous_colorWeight c hg).trans
        (Finset.sum_nonpos fun i _ => hε i)
    exact ⟨0, Finset.mem_singleton_self _, fun h => hg0 <|
      hC.trans ((congrArg C ((eval_C (a := g.coeff 0)).symm.trans (hC ▸ h))).trans C_0)⟩
  | succ δ ih =>
    obtain ⟨d, hd⟩ := ne_zero_iff.1 hg0
    choose v hcv hdv using fun i : ε.support => exists_color_eq_of_weight_colorWeight_pos c
      (d := d) (i := i) <|
        (hg hd).symm ▸ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 i.property)
    let α : Fin ε.support.card → Fin n := fun j => v (ε.support.equivFin.symm j)
    have hinj : Function.Injective α := fun i j h => ε.support.equivFin.symm.injective
      (Subtype.ext ((hcv _).symm.trans ((congrArg c h).trans (hcv _))))
    let μ : Fin n →₀ ℕ := ∑ j, Finsupp.single (α j) 1
    have hμd : μ ≤ d := fun u => by
      rw [sum_apply]
      obtain ⟨j, rfl⟩ | hu := em (∃ j, α j = u)
      · simpa [Finsupp.single_apply, hinj.eq_iff] using hdv _
      · simp [show ∀ j, α j ≠ u from fun j h => hu ⟨j, h⟩]
    let κ : Fin r →₀ ℕ := ∑ i ∈ ε.support, Finsupp.single i 1
    have hκε (i) : κ i = if ε i = 0 then 0 else 1 := by simp [κ, sum_apply, Finsupp.single_apply]
    have hones : ∑ j, colorWeight c (α j) = κ := by
      simpa only [colorWeight, α, hcv] using
        (Equiv.sum_comp ε.support.equivFin.symm fun i => Finsupp.single (i : Fin r) 1).trans
          (Finset.sum_coe_sort ε.support fun i => Finsupp.single i 1)
    have hwμ : Finsupp.weight (colorWeight c) μ = κ := by simp [μ, ← hones, Finsupp.weight_single]
    have hκ1 (i) : κ i ≤ 1 := by grind
    have hqhom : IsWeightedHomogeneous (colorWeight c) (iteratedPDeriv α g) (ε - κ) :=
      IsWeightedHomogeneous.iteratedPDeriv (by
        rwa [hones, tsub_add_cancel_of_le (show κ ≤ ε from fun i => by grind)])
    obtain ⟨b, hb, hbq⟩ := ih (fun i => by grind [Finsupp.tsub_apply])
      (fun h => (coeff_iteratedPDeriv_ne_zero_iff α g (d - μ)).2
        (by rwa [tsub_add_cancel_of_le hμd]) (congrArg (·.coeff (d - μ)) h))
      hqhom (fun I => (hsplit I).iteratedPDeriv α) <|
      (totalDegree_le_sum_of_isWeightedHomogeneous_colorWeight c hqhom).trans <|
        (Finset.sum_le_sum fun i _ => Nat.sub_le _ _).trans <| by
          simpa only [← hg hd, sum_weight_colorWeight] using
            (le_totalDegree (mem_support_iff.2 hd)).trans hD
    have hp0 : colorComponent c κ (shift b g) ≠ 0 := fun h =>
      (coeff_iteratedPDeriv_ne_zero_iff α (shift b g) 0).1
        (by simpa [iteratedPDeriv_shift, coeff_zero_shift] using hbq) <| by
          simpa [colorComponent, coeff_weightedHomogeneousComponent, hwμ] using
            congrArg (·.coeff μ) h
    have hphom : IsWeightedHomogeneous (colorWeight c) (colorComponent c κ (shift b g)) κ :=
      weightedHomogeneousComponent_isWeightedHomogeneous _ _
    obtain ⟨V, hV, hfin, hrank, hpV⟩ := exists_pderiv_closed_of_colorHomogeneous c hκ1 hphom
      fun I => splitRankLE_colorComponent c κ I ((hsplit I).shift b)
    obtain ⟨a, ha, hap⟩ := isHittingSet_logHittingSet (2 ^ r * w) r (colorComponent c κ (shift b g))
      ⟨totalDegree_le_of_isWeightedHomogeneous_colorWeight c hκ1 hphom, V, hV, hfin, hrank, hpV⟩ hp0
    have hPdeg : (shift b g).totalDegree ≤ g.totalDegree := by total_degree [shift]
    obtain ⟨z, hz, y, hy, hzy⟩ := exists_eval_ne_zero_of_eval_colorComponent_ne_zero c κ
      (Λ := (Finset.range (D + 1)).image Nat.cast) (G := shift b g) (x := a)
      (by simpa only [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] using
        Nat.lt_succ_of_le (hPdeg.trans hD)) hap
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, Finset.mem_image.2
      ⟨(b, a, m, fun i => ⟨y i, Nat.lt_succ_of_le ((hy i).trans (hκ1 i))⟩),
        Finset.mk_mem_product hb (Finset.mk_mem_product ha
          (Finset.mk_mem_product hm (Finset.mem_univ _))), rfl⟩, eval_shift b _ g ▸ hzy⟩

/-- The size of the hitting set `colorHittingSet F c w D δ`: polynomial in the number of
variables, the split rank and the total degree, for fixed `r` and `δ`. -/
theorem card_colorHittingSet_le (c : Fin n → Fin r) (w D δ : ℕ) :
    (colorHittingSet F c w D δ).card ≤
      ((r * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (D + 1) * 2 ^ r) ^ δ := by
  classical
  induction δ with
  | zero => exact (Finset.card_singleton _).trans_le (pow_zero _).ge
  | succ δ ih =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul ih <|
      (Nat.mul_le_mul_right _ (card_logHittingSet_le (F := F) _ _)).trans_eq (mul_assoc _ _ _).symm

end Cslib.Circuits.Arithmetic

end

/-! ## From concentrating shifts to hitting sets for set-partitioned polynomials -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

variable (F : Type*) [Field F] [CharZero F] (σ : Type*) [Fintype σ]

/-- The hitting set `logHittingSet` for polynomials in a derivative-closed space of dimension at
most `r`, for variables indexed by a finite type `σ` through `Fintype.equivFin σ`. -/
noncomputable def logHittingSetOn (r d : ℕ) : Finset (σ → F) :=
  (logHittingSet F (Fintype.card σ) r d).map
    ⟨fun b => b ∘ Fintype.equivFin σ, (Fintype.equivFin σ).surjective.injective_comp_right⟩

variable {F σ}

theorem card_logHittingSetOn_le (r d : ℕ) :
    (logHittingSetOn F σ r d).card ≤ d * (Fintype.card σ * r ^ 2 + r) + 1 :=
  (card_map _).trans_le (card_logHittingSet_le r d)

omit [Fintype σ] in
private theorem exists_mem_logHittingSet_comp_eval_ne_zero {N : ℕ} (e : σ ≃ Fin N) (r d : ℕ)
    {f : MvPolynomial σ F} (hd : f.totalDegree ≤ d) {V : Submodule F (MvPolynomial σ F)}
    (hV : ∀ i, ∀ p ∈ V, pderiv i p ∈ V) (hfin : Module.Finite F V) (hr : Module.finrank F V ≤ r)
    (hf : f ∈ V) (hf0 : f ≠ 0) :
    ∃ b ∈ logHittingSet F N r d, eval (b ∘ e) f ≠ 0 := by
  classical
  obtain ⟨b, hb, hbf⟩ := isHittingSet_logHittingSet r d (rename e f)
    ⟨(totalDegree_rename_le e f).trans hd, V.map (rename e).toLinearMap,
      fun i _ ⟨p, hp, hpe⟩ => by
        obtain ⟨j, rfl⟩ := e.surjective i
        exact ⟨pderiv j p, hV j p hp, hpe ▸ (pderiv_rename e.injective j p).symm⟩,
      Module.Finite.map V _, (Submodule.finrank_map_le _ V).trans hr,
      Submodule.mem_map_of_mem hf⟩
    fun h => hf0 (rename_injective e e.injective (h.trans (map_zero _).symm))
  exact ⟨b, hb, by rwa [eval_rename] at hbf⟩

/-- `logHittingSetOn F σ r d` hits every polynomial of degree at most `d` in the variables `σ`
that lies in a space of dimension at most `r` closed under all partial derivatives. -/
theorem isHittingSet_logHittingSetOn (r d : ℕ) :
    IsHittingSet (logHittingSetOn F σ r d)
      {f | f.totalDegree ≤ d ∧ ∃ V : Submodule F (MvPolynomial σ F),
        (∀ i, ∀ p ∈ V, pderiv i p ∈ V) ∧ Module.Finite F V ∧
          Module.finrank F V ≤ r ∧ f ∈ V} := by
  rintro f ⟨hd, V, hV, hfin, hr, hf⟩ hf0
  obtain ⟨b, hb, hbf⟩ := exists_mem_logHittingSet_comp_eval_ne_zero (Fintype.equivFin σ) r d
    hd hV hfin hr hf hf0
  exact ⟨b ∘ Fintype.equivFin σ, mem_map_of_mem _ hb, hbf⟩

variable (F) {n : ℕ}

/-- The points of [Shpilka2026, eq. (7)] built from a set `A` of shifts along an explicit variable
numbering `e : σ ≃ Fin N`: the shifts `a`, together with the points `a + t • (b ∘ e)` restricted to
the variables whose block has a colour outside `J`, for a colouring `h` of the `n` blocks with
`r ≤ L` colours from the perfect hash family, a set `J` of colours, a point `b` of
`logHittingSet F N (2 ^ r * w) n`, and `t = 0, …, n`. -/
noncomputable def setPartitionedHittingSetEquiv {N : ℕ} (e : σ ≃ Fin N) (blk : σ → Fin n)
    (A : Finset (σ → F)) (L w : ℕ) : Finset (σ → F) :=
  letI : DecidableEq (σ → F) := Classical.decEq _
  A ∪ (range (L + 1)).biUnion fun r =>
    (A ×ˢ perfectHashFamily n r ×ˢ (univ : Finset (Finset (Fin r))) ×ˢ
      logHittingSet F N (2 ^ r * w) n ×ˢ range (n + 1)).image
      fun ⟨a, h, J, b, t⟩ v => a v + if h (blk v) ∈ J then 0 else (t : F) * b (e v)

/-- The points of [Shpilka2026, eq. (7)] built from a set `A` of shifts, numbering the finite
variable type `σ` via `Fintype.equivFin σ`. For a canonical numbering (such as
`Equiv.refl (Fin n)`), use `setPartitionedHittingSetEquiv`. -/
noncomputable def setPartitionedHittingSet (blk : σ → Fin n) (A : Finset (σ → F)) (L w : ℕ) :
    Finset (σ → F) :=
  setPartitionedHittingSetEquiv F (Fintype.equivFin σ) blk A L w

variable {F}

omit [Fintype σ] in
/-- Exact membership characterization of `setPartitionedHittingSetEquiv`. -/
theorem mem_setPartitionedHittingSetEquiv {N : ℕ} {e : σ ≃ Fin N} {blk : σ → Fin n}
    {A : Finset (σ → F)} {L w : ℕ} {x : σ → F} :
    x ∈ setPartitionedHittingSetEquiv F e blk A L w ↔
      x ∈ A ∨ ∃ r ≤ L, ∃ a ∈ A, ∃ h ∈ perfectHashFamily n r, ∃ J : Finset (Fin r),
        ∃ b ∈ logHittingSet F N (2 ^ r * w) n, ∃ t ≤ n,
        x = fun v => a v + if h (blk v) ∈ J then 0 else (t : F) * b (e v) := by
  let : DecidableEq (σ → F) := Classical.decEq _
  rw [setPartitionedHittingSetEquiv, mem_union, mem_biUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, hx⟩
    obtain ⟨⟨a, h, J, b, t⟩, hmem, rfl⟩ := mem_image.1 hx
    obtain ⟨ha, hmem⟩ := mem_product.1 hmem
    obtain ⟨hh, hmem⟩ := mem_product.1 hmem
    obtain ⟨-, hmem⟩ := mem_product.1 hmem
    obtain ⟨hb, ht⟩ := mem_product.1 hmem
    exact ⟨r, Nat.lt_succ_iff.1 (mem_range.1 hr), a, ha, h, hh, J, b, hb,
      t, Nat.lt_succ_iff.1 (mem_range.1 ht), rfl⟩
  · rintro ⟨r, hr, a, ha, h, hh, J, b, hb, t, ht, rfl⟩
    exact ⟨r, mem_range.2 (Nat.lt_succ_of_le hr), mem_image.2 ⟨(a, h, J, b, t),
      mem_product.2 ⟨ha, mem_product.2 ⟨hh, mem_product.2 ⟨mem_univ J,
        mem_product.2 ⟨hb, mem_range.2 (Nat.lt_succ_of_le ht)⟩⟩⟩⟩, rfl⟩⟩

omit [CharZero F] [Fintype σ] in
private theorem support_colorPart_subset {r : ℕ} (c : σ → Fin r) (G : MvPolynomial σ F) :
    (colorPart c G).support ⊆ G.support := fun d hd => by
  classical
  rw [colorPart, support_weightedHomogeneousComponent] at hd
  exact Finset.mem_of_mem_filter d hd

omit [Fintype σ] in
/-- **From a shift to a point, with an explicit variable numbering** ([Shpilka2026, Lemma 3.4], in
characteristic zero). Let `f` be set-partitioned for the blocks `blk`, of split rank at most `w`
across every union of blocks. If `f (X + a)` has a monomial with at most `L` variables for a shift
`a` of `A`, then `f` is nonzero at a point of `setPartitionedHittingSetEquiv F e blk A L w`. -/
theorem exists_mem_setPartitionedHittingSetEquiv_eval_ne_zero {N : ℕ} (e : σ ≃ Fin N)
    {blk : σ → Fin n} {A : Finset (σ → F)} {L w : ℕ} {f : MvPolynomial σ F}
    (hpart : IsSetPartitioned blk f)
    (hsplit : ∀ I : Finset (Fin n), SplitRankLE (blk ⁻¹' (I : Set (Fin n))) w f)
    {a : σ → F} (ha : a ∈ A) {m : σ →₀ ℕ} (hm : m ∈ (shift a f).support)
    (hmL : m.support.card ≤ L) :
    ∃ x ∈ setPartitionedHittingSetEquiv F e blk A L w, eval x f ≠ 0 := by
  let : DecidableEq F := Classical.decEq _
  let : Fintype σ := Fintype.ofEquiv (Fin N) e.symm
  set G := shift a f
  have hGpart : IsSetPartitioned blk G := hpart.shift a
  have hGdeg : G.totalDegree ≤ n := hGpart.totalDegree_le.trans_eq (Fintype.card_fin n)
  rcases Nat.eq_zero_or_pos m.support.card with h0 | hpos
  · exact ⟨a, mem_setPartitionedHittingSetEquiv.2 (.inl ha),
      coeff_zero_shift a f ▸ Finsupp.support_eq_empty.1 (card_eq_zero.1 h0) ▸ mem_support_iff.1 hm⟩
  · obtain ⟨h, hh, hinj⟩ := isPerfectHashFamily_perfectHashFamily n _ hpos
      (m.support.image blk) (card_image_of_injOn (hGpart m hm).2)
    obtain ⟨V, hV, hfin, hrank, hgV⟩ := exists_pderiv_closed_colorPart (h ∘ blk) (w := w)
      (G := G) fun I => by
        simpa [Set.preimage] using (hsplit (univ.filter fun j => h j ∈ I)).shift a
    obtain ⟨b, hb, hbg⟩ := exists_mem_logHittingSet_comp_eval_ne_zero e (2 ^ m.support.card * w) n
      ((totalDegree_le_of_support_subset (support_colorPart_subset _ G)).trans hGdeg)
      hV hfin hrank hgV
      (colorPart_ne_zero (h ∘ blk) hm (hGpart m hm).1
        (Set.InjOn.comp (by rwa [coe_image] at hinj) (hGpart m hm).2 (Set.mapsTo_image _ _)) rfl)
    obtain ⟨t, ht, J, hJ⟩ := exists_eval_ne_zero_of_eval_colorPart_ne_zero (h ∘ blk)
      (Λ := (range (n + 1)).image Nat.cast)
      (by simpa only [card_image_of_injective _ Nat.cast_injective, card_range] using
        Nat.lt_succ_of_le hGdeg) hbg
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    exact ⟨_, mem_setPartitionedHittingSetEquiv.2 (.inr ⟨m.support.card, hmL, a, ha, h, hh, J, b,
      hb, t', Nat.lt_succ_iff.1 (mem_range.1 ht'), rfl⟩),
      by simpa only [G, eval_shift, Function.comp_apply, add_comm (a _)] using hJ⟩

/-- **From a shift to a point** ([Shpilka2026, Lemma 3.4], in characteristic zero). Let `f` be
set-partitioned for the blocks `blk`, of split rank at most `w` across every union of blocks.
If `f (X + a)` has a monomial with at most `L` variables for a shift `a` of `A`, then `f` is
nonzero at a point of `setPartitionedHittingSet F blk A L w`. -/
theorem exists_mem_setPartitionedHittingSet_eval_ne_zero {blk : σ → Fin n}
    {A : Finset (σ → F)} {L w : ℕ} {f : MvPolynomial σ F} (hpart : IsSetPartitioned blk f)
    (hsplit : ∀ I : Finset (Fin n), SplitRankLE (blk ⁻¹' (I : Set (Fin n))) w f)
    {a : σ → F} (ha : a ∈ A) {m : σ →₀ ℕ} (hm : m ∈ (shift a f).support)
    (hmL : m.support.card ≤ L) :
    ∃ x ∈ setPartitionedHittingSet F blk A L w, eval x f ≠ 0 :=
  exists_mem_setPartitionedHittingSetEquiv_eval_ne_zero (Fintype.equivFin σ) hpart hsplit ha hm hmL

omit [Fintype σ] in
/-- `setPartitionedHittingSetEquiv F e blk A L w` has at most
`|A| (1 + ∑ r ≤ L, n 2 ^ (25 r) 2 ^ r (n (N (2 ^ r w)² + 2 ^ r w) + 1) (n + 1))` points. -/
theorem card_setPartitionedHittingSetEquiv_le {N : ℕ} (e : σ ≃ Fin N) (blk : σ → Fin n)
    (A : Finset (σ → F)) (L w : ℕ) :
    (setPartitionedHittingSetEquiv F e blk A L w).card ≤
      A.card * (1 + ∑ r ∈ range (L + 1), n * 2 ^ (25 * r) *
        (2 ^ r * ((n * (N * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))) := by
  let : DecidableEq (σ → F) := Classical.decEq _
  rw [setPartitionedHittingSetEquiv, mul_add, mul_one, mul_sum]
  refine (card_union_le _ _).trans (add_le_add_right (card_biUnion_le.trans
    (sum_le_sum fun r _ => card_image_le.trans ?_)) _)
  rw [card_product, card_product, card_product, card_product, card_univ, Fintype.card_finset,
    Fintype.card_fin, card_range]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_perfectHashFamily_le n r)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_logHittingSet_le _ _))))

/-- The set has at most `|A| (1 + ∑ r ≤ L, n 2 ^ (25 r) 2 ^ r (n (N (2 ^ r w)² + 2 ^ r w) + 1)
(n + 1))` points, where `N` is the number of variables. -/
theorem card_setPartitionedHittingSet_le (blk : σ → Fin n) (A : Finset (σ → F)) (L w : ℕ) :
    (setPartitionedHittingSet F blk A L w).card ≤
      A.card * (1 + ∑ r ∈ range (L + 1), n * 2 ^ (25 * r) *
        (2 ^ r * ((n * (Fintype.card σ * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))) :=
  card_setPartitionedHittingSetEquiv_le (Fintype.equivFin σ) blk A L w

end Cslib.Circuits.Arithmetic

end

/-! ## Hitting sets for set-multilinear depth-three circuits -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_monomial)

variable {F : Type*} [Field F] {n d : ℕ}

/-! ### The substitution of powers -/

/-- The weight of the variable `x (j, i)` under `blockPower`: the exponent vector of
`x j ^ (i + 1)`. -/
noncomputable def blockWeight (v : Fin n × Fin d) : Fin n →₀ ℕ := Finsupp.single v.1 (v.2.val + 1)

variable (F n d) in
/-- The substitution `x (j, i) ↦ x j ^ (i + 1)`. -/
noncomputable def blockPower : MvPolynomial (Fin n × Fin d) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun v => monomial (blockWeight v) 1

/-- The point `(b j ^ (i + 1))`, at which `blockPower f` takes the value of `f` at `b`. -/
def blockPowerPoint (b : Fin n → F) : Fin n × Fin d → F := fun v => b v.1 ^ (v.2.val + 1)

theorem blockPower_X (v : Fin n × Fin d) :
    blockPower F n d (X v) = X v.1 ^ (v.2.val + 1) := by
  rw [blockPower, aeval_X, blockWeight, X_pow_eq_monomial]

/-- The weight of a monomial with at most one variable of each block, to the first power, is
`i + 1` at every block `j` of which the monomial contains the variable `x (j, i)`. -/
private theorem weight_blockWeight_apply {m : Fin n × Fin d →₀ ℕ} (h1 : ∀ v, m v ≤ 1)
    (hinj : Set.InjOn Prod.fst (m.support : Set (Fin n × Fin d))) {v : Fin n × Fin d}
    (hv : v ∈ m.support) : Finsupp.weight blockWeight m v.1 = v.2.val + 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_apply, sum_eq_single_of_mem v hv]
  · simp [le_antisymm (h1 v) (Finsupp.mem_support_iff.1 hv).bot_lt, blockWeight]
  · exact fun u hu huv => by simp [blockWeight, show u.1 ≠ v.1 from fun h => huv (hinj hu hv h)]

/-- If the weight of a monomial is not zero at a block, the monomial contains a variable of the
block. -/
private theorem exists_mem_support_of_weight_blockWeight_ne_zero {m : Fin n × Fin d →₀ ℕ}
    {j : Fin n} (h : Finsupp.weight blockWeight m j ≠ 0) : ∃ v ∈ m.support, v.1 = j := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_apply] at h
  obtain ⟨v, hv, hvj⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, hv, by_contra fun hne => hvj (by simp [blockWeight, hne])⟩

/-- The substitution `blockPower` maps distinct monomials with at most one variable of each
block, to the first power, to distinct monomials. -/
theorem weight_blockWeight_injOn :
    Set.InjOn (Finsupp.weight (blockWeight (n := n) (d := d)))
      {m | (∀ v, m v ≤ 1) ∧ Set.InjOn Prod.fst (m.support : Set (Fin n × Fin d))} := by
  have key {m m' : Fin n × Fin d →₀ ℕ}
      (hm : (∀ v, m v ≤ 1) ∧ Set.InjOn Prod.fst (m.support : Set (Fin n × Fin d)))
      (hm' : (∀ v, m' v ≤ 1) ∧ Set.InjOn Prod.fst (m'.support : Set (Fin n × Fin d)))
      (hw : Finsupp.weight blockWeight m = Finsupp.weight blockWeight m') :
      m.support ⊆ m'.support := fun v hv => by
    have hwv := weight_blockWeight_apply hm.1 hm.2 hv
    obtain ⟨u, hu, huv⟩ := exists_mem_support_of_weight_blockWeight_ne_zero
      (m := m') (j := v.1) (by simp [← hw, hwv])
    exact Prod.ext huv (Fin.ext (Nat.succ_injective
      ((weight_blockWeight_apply hm'.1 hm'.2 hu).symm.trans (by rw [huv, ← hw, hwv])))) ▸ hu
  rintro m hm m' hm' hw
  have hs := (key hm hm' hw).antisymm (key hm' hm hw.symm)
  ext v
  by_cases hv : v ∈ m.support
  · exact (le_antisymm (hm.1 v) (Finsupp.mem_support_iff.1 hv).bot_lt).trans
      (le_antisymm (hm'.1 v) (Finsupp.mem_support_iff.1 (hs ▸ hv)).bot_lt).symm
  · simp [Finsupp.notMem_support_iff.1 hv, Finsupp.notMem_support_iff.1 (hs ▸ hv)]

variable {f : MvPolynomial (Fin n × Fin d) F}

/-- A monomial of `blockPower f` is the image of a monomial of `f`. -/
private theorem exists_weight_eq_of_mem_support_blockPower {μ : Fin n →₀ ℕ}
    (hμ : μ ∈ (blockPower F n d f).support) :
    ∃ m ∈ f.support, Finsupp.weight blockWeight m = μ := by
  classical
  rw [mem_support_iff, blockPower, coeff_aeval_monomial] at hμ
  obtain ⟨m, hm⟩ := support_nonempty.2
    fun h : weightedHomogeneousComponent blockWeight μ f = 0 => hμ (by rw [h, map_zero])
  rw [support_weightedHomogeneousComponent, mem_filter] at hm
  exact ⟨m, hm.1, hm.2⟩

/-- `blockPower` is injective on set-partitioned polynomials. -/
theorem blockPower_ne_zero (hf : IsSetPartitioned Prod.fst f) (hf0 : f ≠ 0) :
    blockPower F n d f ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := support_nonempty.2 hf0
  refine fun h => mem_support_iff.1 hm ?_
  have hcomp : weightedHomogeneousComponent blockWeight (Finsupp.weight blockWeight m) f =
      monomial m (f.coeff m) := by
    ext m'
    rw [coeff_weightedHomogeneousComponent, coeff_monomial]
    rcases eq_or_ne m m' with rfl | hmm
    · simp
    · simp only [hmm.symm, ↓reduceIte, ite_eq_right_iff]
      exact fun hw => by_contra fun hm' =>
        hmm (weight_blockWeight_injOn (hf m hm) (hf m' (mem_support_iff.2 hm')) hw.symm)
  simpa [blockPower, coeff_aeval_monomial, hcomp, eval_monomial] using
    congrArg (·.coeff (Finsupp.weight blockWeight m)) h

/-- `blockPower f` has individual degree at most `d` for a set-partitioned `f`. -/
theorem degreeOf_blockPower_le (hf : IsSetPartitioned Prod.fst f) (j : Fin n) :
    (blockPower F n d f).degreeOf j ≤ d :=
  degreeOf_le_iff.2 fun _ hμ => by
    obtain ⟨m, hm, rfl⟩ := exists_weight_eq_of_mem_support_blockPower hμ
    by_cases h0 : Finsupp.weight blockWeight m j = 0
    · simp [h0]
    · obtain ⟨v, hv, rfl⟩ := exists_mem_support_of_weight_blockWeight_ne_zero h0
      exact (weight_blockWeight_apply (hf m hm).1 (hf m hm).2 hv).trans_le v.2.isLt

/-- `blockPower` maps a sum of `w` products across a union of blocks to a sum of `w` products
across the corresponding variables. -/
theorem _root_.MvPolynomial.SplitRankLE.blockPower {U : Set (Fin n)} {w : ℕ}
    (h : SplitRankLE (Prod.fst ⁻¹' U) w f) : SplitRankLE U w (blockPower F n d f) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have hmem (S : Set (Fin n)) (v : Fin n × Fin d) (hv : v ∈ Prod.fst ⁻¹' S) :
      (monomial (blockWeight v) 1 : MvPolynomial (Fin n) F) ∈ supported F S := by
    rw [blockWeight, ← X_pow_eq_monomial]
    exact pow_mem (Algebra.subset_adjoin (s := X '' S) ⟨v.1, hv, rfl⟩) _
  exact ⟨fun i => Cslib.Circuits.Arithmetic.blockPower F n d (p i),
    fun i => Cslib.Circuits.Arithmetic.blockPower F n d (q i),
    fun i => aeval_mem_of_mem_supported (hp i) _ (hmem U),
    fun i => aeval_mem_of_mem_supported (hq i) _ (hmem Uᶜ), by simp only [map_sum, map_mul]⟩

/-! ### Transfer of a shift -/

/-- A shift `b` of `blockPower f` is a substitution into the shift of `f` by the point
`(b j ^ (i + 1))`: the variable `x (j, i)` is replaced by
`(x j + b j) ^ (i + 1) - b j ^ (i + 1)`. -/
theorem shift_blockPower (b : Fin n → F) (f : MvPolynomial (Fin n × Fin d) F) :
    shift b (blockPower F n d f) =
      aeval (fun v : Fin n × Fin d => (X v.1 + C (b v.1)) ^ (v.2.val + 1) -
        (C (b v.1 ^ (v.2.val + 1)) : MvPolynomial (Fin n) F)) (shift (blockPowerPoint b) f) :=
  DFunLike.congr_fun
    (algHom_ext (f := (shift b).comp (blockPower F n d))
      (g := (aeval _).comp (shift (blockPowerPoint b))) fun v => by
      simp [blockPower_X, shift_X, blockPowerPoint]) f

/-- [Shpilka2026, proof of Theorem 1.2]: if `f` is set-partitioned and a shift `b` of
`blockPower f` has a monomial `μ`, then the shift of `f` by `(b j ^ (i + 1))` has a monomial
with at most as many variables as `μ`. -/
theorem exists_mem_support_shift_blockPowerPoint (hf : IsSetPartitioned Prod.fst f)
    {b : Fin n → F} {μ : Fin n →₀ ℕ} (hμ : μ ∈ (shift b (blockPower F n d f)).support) :
    ∃ m ∈ (shift (blockPowerPoint b) f).support, m.support.card ≤ μ.support.card := by
  classical
  rw [shift_blockPower, aeval_def, eval₂_eq] at hμ
  obtain ⟨m, hm, hμm⟩ := mem_biUnion.1 (support_sum hμ)
  refine ⟨m, hm, (card_image_of_injOn ((hf.shift _) m hm).2).symm ▸ card_le_card fun j hj => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
  have h1 := sub_dvd_pow_sub_pow (X v.1 + C (b v.1) : MvPolynomial (Fin n) F) (C (b v.1))
    (v.2.val + 1)
  rw [add_sub_cancel_right, ← C_pow] at h1
  obtain ⟨Q, hQ⟩ := Dvd.dvd.mul_left
    ((h1.trans (dvd_pow_self _ (Finsupp.mem_support_iff.1 hv))).trans
      (dvd_prod_of_mem (fun u : Fin n × Fin d => ((X u.1 + C (b u.1)) ^ (u.2.val + 1) -
        (C (b u.1 ^ (u.2.val + 1)) : MvPolynomial (Fin n) F)) ^ m u) hv)) _
  rw [hQ, mem_support_iff, coeff_X_mul'] at hμm
  exact by_contra fun hcon => hμm (ite_eq_right fun h' => absurd h' hcon)

/-! ### The hitting set -/

variable (F n d) [CharZero F]

open scoped Classical in
/-- The hitting set for set-partitioned polynomials in `n` blocks of `d` variables, of split rank
at most `s` across every union of blocks: the points of `setPartitionedHittingSet` built from the
shifts `(b j ^ (i + 1))`, for `b` in `boundedDegreeShifts` with individual degree `d` and the
perfect hash family with `⌊lg s⌋ + 1` colours. -/
noncomputable def setMultilinearHittingSet (s : ℕ) : Finset (Fin n × Fin d → F) :=
  setPartitionedHittingSet F Prod.fst
    ((boundedDegreeShifts F d (perfectHashFamily n (Nat.log 2 s + 1))).image blockPowerPoint)
    (Nat.log 2 s) s

variable {F n d}

/-- **Hitting set for set-partitioned polynomials of small split rank.** Over a field of
characteristic zero, `setMultilinearHittingSet F n d s` hits every polynomial in `n` blocks of
`d` variables whose monomials have at most one variable of each block, to the first power, and
that is a sum of `s` products across every union of blocks. -/
theorem isHittingSet_setMultilinearHittingSet (s : ℕ) :
    IsHittingSet (setMultilinearHittingSet F n d s)
      {f | IsSetPartitioned Prod.fst f ∧
        ∀ I : Finset (Fin n), SplitRankLE (Prod.fst ⁻¹' (I : Set (Fin n))) s f} := by
  classical
  rintro f ⟨hpart, hsplit⟩ hf0
  obtain ⟨b, hb, μ, hμ, hμk⟩ := exists_mem_boundedDegreeShifts
    (isPerfectHashFamily_perfectHashFamily n _ (Nat.succ_pos _))
    (Nat.lt_pow_succ_log_self (by norm_num) s) (blockPower_ne_zero hpart hf0)
    (degreeOf_blockPower_le hpart) fun Y _ => (hsplit Y).blockPower
  obtain ⟨m, hm, hmμ⟩ := exists_mem_support_shift_blockPowerPoint hpart hμ
  exact exists_mem_setPartitionedHittingSet_eval_ne_zero hpart hsplit
    (mem_image_of_mem _ hb) hm (Nat.lt_succ_iff.1 (hmμ.trans_lt hμk))

/-- **Hitting sets for set-multilinear depth-three circuits with small variable sets**
([Shpilka2026], Theorem 1.2, in characteristic zero). `setMultilinearHittingSet F n d s` hits
every sum of `s` products of `n` linear forms, the `j`-th in the `d` variables of block `j`. -/
theorem isHittingSet_setMultilinearHittingSet_sum_prod (s : ℕ) :
    IsHittingSet (setMultilinearHittingSet F n d s)
      {f | ∃ c : Fin s → Fin n → Fin d → F,
        f = ∑ i, ∏ j, ∑ t, C (c i j t) * X (j, t)} := by
  classical
  rintro f ⟨c, rfl⟩
  have hI (i : Fin s) (J : Finset (Fin n)) (S : Set (Fin n)) (hJ : ∀ j ∈ J, j ∈ S) :
      (∏ j ∈ J, ∑ t, C (c i j t) * X (j, t) : MvPolynomial (Fin n × Fin d) F) ∈
        supported F (Prod.fst ⁻¹' S) :=
    prod_mem fun j hj => sum_mem fun t _ => mul_mem ((supported F _).algebraMap_mem _)
      (Algebra.subset_adjoin ⟨(j, t), hJ j hj, rfl⟩)
  refine isHittingSet_setMultilinearHittingSet s _ ⟨?_, fun I => ?_⟩
  · refine (IsSetMultilinear.sum (S := univ) univ fun i _ => ?_).isSetPartitioned
    simpa only [biUnion_singleton_eq_self] using IsSetMultilinear.prod univ
      (fun _ _ _ _ => disjoint_singleton.2) fun j _ => IsSetMultilinear.sum _ fun t _ =>
        smul_eq_C_mul (X (j, t)) (c i j t) ▸ (isSetMultilinear_X Prod.fst (j, t)).smul _
  · exact ⟨fun i => ∏ j ∈ I, ∑ t, C (c i j t) * X (j, t),
      fun i => ∏ j ∈ Iᶜ, ∑ t, C (c i j t) * X (j, t),
      fun i => hI i I _ fun _ => mem_coe.2,
      fun i => hI i Iᶜ (↑I)ᶜ fun _ hj h => mem_compl.1 hj (mem_coe.1 h),
      sum_congr rfl fun i _ => (prod_mul_prod_compl I _).symm⟩

/-- The hitting set has at most
`(n d (n 2 ^ (25 (L + 1))) + 1) (n d (d + 1) ^ (L + 1) + 1)` shifts, with `L = ⌊lg s⌋`, each
with at most `1 + ∑ r ≤ L, n 2 ^ (25 r) 2 ^ r (n (n d (2 ^ r s)² + 2 ^ r s) + 1) (n + 1)`
points: a polynomial in `n`, `d` and `s` times `(d + 1) ^ (⌊lg s⌋ + 1)`. -/
theorem card_setMultilinearHittingSet_le (s : ℕ) :
    (setMultilinearHittingSet F n d s).card ≤
      (n * d * (n * 2 ^ (25 * (Nat.log 2 s + 1))) + 1) *
        (n * d * (d + 1) ^ (Nat.log 2 s + 1) + 1) *
        (1 + ∑ r ∈ range (Nat.log 2 s + 1), n * 2 ^ (25 * r) *
          (2 ^ r * ((n * (n * d * (2 ^ r * s) ^ 2 + 2 ^ r * s) + 1) * (n + 1)))) := by
  classical
  refine (card_setPartitionedHittingSet_le _ _ _ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ <| card_image_le.trans <| (card_boundedDegreeShifts_le d _).trans <|
    Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (card_perfectHashFamily_le _ _)) _)

end Cslib.Circuits.Arithmetic

end
