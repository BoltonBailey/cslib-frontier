/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Euclidean.RademacherShellAveraging
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.Finset.CardAddOne
import CslibFrontier.Foundations.Data.Finset.FiberParity
-- Direct import for `finSigmaFinEquiv` and `Fin.prod_univ_zero` (covered transitively by `PiL2`).
import Mathlib.Algebra.BigOperators.Fin -- shake: keep
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tuple-factor criterion for spherical `t`-designs and shared shell averaging

This module complements `CslibFrontier.Foundations.Geometry.Euclidean.RademacherShellAveraging`
with coordinate-tuple averaging machinery (for background on spherical `t`-designs, cf.
[DelsarteGoethalsSeidel1977], [Venkov2001]) on `EuclideanSpace ℝ (Fin d)`:

* **Even-tuple spherical-design criterion (`isSphericalDesign_of_even_tuple_factor`):** an
  antipodal finite nonempty shell `X` of radius `r > 0` satisfying a uniform double-factorial
  coordinate-tuple factorization up to order `2 * mMax` is a spherical `(2 * mMax + 1)`-design.
* **Shared coordinate-tuple sums (`sum_dTypeRoots_tuple`, `sum_blockSignShell_tuple`):** exact
  coordinate-product sums over `D_d`-type root shells and block sign shells (where `-α` is placed
  on even-cardinality subsets `T ⊆ B`).

## Main definitions

* `Cslib.ForMathlib.SphericalDesign.blockSignShell`: finite set of `±α` vectors supported on a
  block family `ℬ` where each vector takes `-α` on an even-cardinality subset `T ⊆ B`, `α` on
  `B \ T`, and `0` outside `B` (interface lemmas:
  `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_iff` and
  `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_apply`).

## Main results

* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_of_even_tuple_factor`: multinomial
  criterion for antipodal spherical `(2 * mMax + 1)`-designs.
* `Cslib.ForMathlib.SphericalDesign.dTypeRoots_neg_mem`,
  `Cslib.ForMathlib.SphericalDesign.mem_dTypeRoots_iff_abs`,
  `Cslib.ForMathlib.SphericalDesign.sum_dTypeRoots_tuple`: antipodality, coordinate
  characterization (`0 ≤ c`), and coordinate-tuple sums over `dTypeRoots d c`.
* `Cslib.ForMathlib.SphericalDesign.blockSignShell_card`,
  `Cslib.ForMathlib.SphericalDesign.mem_blockSignShell_norm`,
  `Cslib.ForMathlib.SphericalDesign.blockSignShell_neg_mem`,
  `Cslib.ForMathlib.SphericalDesign.disjoint_dTypeRoots_blockSignShell`,
  `Cslib.ForMathlib.SphericalDesign.sum_blockSignShell_tuple`: cardinality, norm, antipodality,
  disjointness, and tuple-sum API for `blockSignShell`.
* `Cslib.ForMathlib.SphericalDesign.prod_doubleFactorial_eq_one_of_sum_eq_card`,
  `Cslib.ForMathlib.SphericalDesign.prod_doubleFactorial_eq_three_of_sum_eq_card_add_one`,
  `Cslib.ForMathlib.SphericalDesign.sum_coordMult_half_of_even`: shared multiplicity helpers.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, internal
  locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, internal locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.SphericalDesign

open Cslib.BitString
open scoped BigOperators Nat

section MultiplicityHelpers

private def coordMult {κ ι : Type*} [Fintype κ] [DecidableEq ι] (f : κ → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun t => f t = i).card

private theorem coordMult_pos_iff {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {f : κ → ι} {r : ι} :
    0 < coordMult f r ↔ ∃ t, f t = r := by
  simp [coordMult, Finset.card_pos, Finset.Nonempty]

private theorem sum_coordMult_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Fin m → ι) :
    ∑ i : ι, coordMult f i = m := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset ι))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simpa only [coordMult, Finset.card_univ, Fintype.card_fin] using h.symm

/-- For any positive integer family `a` on `S` summing to `S.card`, `∏ i ∈ S, (2 * a i - 1)‼ = 1`.
-/
theorem prod_doubleFactorial_eq_one_of_sum_eq_card {ι : Type*}
    {S : Finset ι} (a : ι → ℕ) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = S.card) :
    (∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 1 := by
  have hsum' : ∑ _i ∈ S, (1 : ℕ) = ∑ i ∈ S, a i := by simp [hsum]
  have hall := (Finset.sum_eq_sum_iff_of_le hpos).mp hsum'
  refine Finset.prod_eq_one fun i hi => ?_
  rw [← hall i hi]
  norm_num [Nat.doubleFactorial]

/-- For any positive integer family `a` on `S` summing to `S.card + 1`,
`∏ i ∈ S, (2 * a i - 1)‼ = 3`. -/
theorem prod_doubleFactorial_eq_three_of_sum_eq_card_add_one {ι : Type*}
    {S : Finset ι} (a : ι → ℕ) (hpos : ∀ i ∈ S, 1 ≤ a i)
    (hsum : ∑ i ∈ S, a i = S.card + 1) :
    (∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 3 := by
  classical
  obtain ⟨j, hj, hj2, hrest⟩ :=
    Cslib.ForMathlib.Finset.exists_eq_two_of_sum_eq_card_add_one hpos hsum
  have hrest_prod : (∏ i ∈ S.erase j, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ)) = 1 :=
    Finset.prod_eq_one fun i hi => by rw [hrest i hi]; norm_num [Nat.doubleFactorial]
  rw [← Finset.mul_prod_erase S _ hj, hj2, hrest_prod, mul_one]
  norm_num [Nat.doubleFactorial]

/-- Summary of half-multiplicities, support bounds, and odd double-factorial product for an
even-multiplicity coordinate tuple (with zero-multiplicity coordinates contributing
`Nat.doubleFactorial (2 * 0 - 1) = 0‼ = 1` by truncated `ℕ` subtraction). -/
theorem sum_coordMult_half_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : Fin (2 * k) → ι}
    (hev : ∀ i : ι, Even (Finset.univ.filter fun t => f t = i).card) :
    let S := Finset.univ.filter fun i : ι => 0 < (Finset.univ.filter fun t => f t = i).card
    (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k ∧
      (∀ i ∈ S, 1 ≤ (Finset.univ.filter fun t => f t = i).card / 2) ∧
      (1 ≤ k → 1 ≤ S.card ∧ S.card ≤ k) ∧
      (∏ i : ι, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ)) =
        ∏ i ∈ S, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
          ℕ) : ℝ) := by
  intro S
  have hdiv : ∀ i : ι, 2 * ((Finset.univ.filter fun t => f t = i).card / 2) =
      (Finset.univ.filter fun t => f t = i).card := fun i => by
    obtain ⟨m, hm⟩ := hev i; omega
  have hsum_all := sum_coordMult_eq f
  have hzero : ∀ i : ι, i ∉ S → (Finset.univ.filter fun t => f t = i).card / 2 = 0 :=
    fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      omega
  have hsum_S : (∑ i ∈ S, (Finset.univ.filter fun t => f t = i).card / 2) = k := by
    have hsum_u : ∑ i : ι, (Finset.univ.filter fun t => f t = i).card / 2 = k := by
      have hmul : 2 * ∑ i : ι, (Finset.univ.filter fun t => f t = i).card / 2 = 2 * k := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hdiv i]
        exact hsum_all
      omega
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => hzero i hi).trans hsum_u
  have hpos : ∀ i ∈ S, 1 ≤ (Finset.univ.filter fun t => f t = i).card / 2 := fun i hi => by
    have hgt : 0 < (Finset.univ.filter fun t => f t = i).card := (Finset.mem_filter.mp hi).right
    have := hdiv i; omega
  have hbounds : 1 ≤ k → 1 ≤ S.card ∧ S.card ≤ k := fun hk => by
    have hne : S.Nonempty := ⟨f ⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordMult_pos_iff.mpr ⟨⟨0, by omega⟩, rfl⟩⟩⟩
    have hge := Finset.sum_le_sum hpos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_S] at hge
    exact ⟨Finset.card_pos.mpr hne, hge⟩
  have hprod :
      (∏ i : ι, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ)) =
      ∏ i ∈ S, ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
        ℕ) : ℝ) := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    rw [hzero i hi]
    norm_num [Nat.doubleFactorial]
  exact ⟨hsum_S, hpos, hbounds, hprod⟩

end MultiplicityHelpers

section MultinomialPairing

private noncomputable def multW {m d : ℕ} (f : Fin m → Fin d) : ℝ :=
  if ∀ i, Even (coordMult f i)
  then ∏ i, ((Nat.doubleFactorial (2 * (coordMult f i / 2) - 1) : ℕ) : ℝ)
  else 0

private theorem factorial_two_mul_eq :
    ∀ n : ℕ, (2 * n)! = 2 ^ n * n ! * Nat.doubleFactorial (2 * n - 1)
  | 0 => rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

private theorem doubleFactorial_mul_multinomial {d k : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i : Fin d, a i = k) :
    Nat.doubleFactorial (2 * k - 1) * Nat.multinomial Finset.univ a =
      Nat.multinomial Finset.univ (fun i => 2 * a i) *
        ∏ i : Fin d, Nat.doubleFactorial (2 * a i - 1) := by
  have hP_pos : 0 < 2 ^ k * ∏ i : Fin d, (a i)! :=
    Nat.mul_pos (pow_pos (by norm_num) k) (Finset.prod_pos fun i _ => Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hP_pos ?_
  have hprod_fact : (∏ i : Fin d, (2 * a i)!) =
      (2 ^ k * ∏ i : Fin d, (a i)!) * ∏ i : Fin d, Nat.doubleFactorial (2 * a i - 1) := by
    simp_rw [factorial_two_mul_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ha]
  calc (2 ^ k * ∏ i : Fin d, (a i)!) *
        (Nat.doubleFactorial (2 * k - 1) * Nat.multinomial Finset.univ a)
      = 2 ^ k * ((∏ i : Fin d, (a i)!) * Nat.multinomial Finset.univ a) *
          Nat.doubleFactorial (2 * k - 1) := by ring
    _ = (2 * k)! := by rw [Nat.multinomial_spec, ha, ← factorial_two_mul_eq]
    _ = (∏ i : Fin d, (2 * a i)!) * Nat.multinomial Finset.univ (fun i => 2 * a i) := by
          rw [Nat.multinomial_spec, ← Finset.mul_sum, ha]
    _ = (2 ^ k * ∏ i : Fin d, (a i)!) *
          (Nat.multinomial Finset.univ (fun i => 2 * a i) *
            ∏ i : Fin d, Nat.doubleFactorial (2 * a i - 1)) := by
          rw [hprod_fact]; ring

private theorem exists_tuple_coordMult_eq {d : ℕ}
    (m : ℕ) (b : Fin d → ℕ) (hb : ∑ i : Fin d, b i = m) :
    ∃ f : Fin m → Fin d, ∀ i, coordMult f i = b i := by
  subst hb
  refine ⟨fun t => ((@finSigmaFinEquiv d b).symm t).1, fun i => ?_⟩
  rw [coordMult, Finset.card_filter,
    Equiv.sum_comp (@finSigmaFinEquiv d b).symm
      (fun x : (i' : Fin d) × Fin (b i') => if x.1 = i then 1 else 0),
    Fintype.sum_sigma]
  simp [apply_ite Finset.card]

private theorem sum_inner_even_pow_of_tuple_factor {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (C : ℝ)
    (hfac : ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) = C * multW f)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ X, inner ℝ u v ^ (2 * k)) =
      C * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * ‖u‖ ^ (2 * k) := by
  have hlhs : (∑ v ∈ X, inner ℝ u v ^ (2 * k)) =
      C * ∑ b ∈ (Finset.univ.piAntidiag (2 * k)).filter (fun b => ∀ i : Fin d, Even (b i)),
        (Nat.multinomial Finset.univ b : ℝ) *
          (∏ i : Fin d, ((Nat.doubleFactorial (2 * (b i / 2) - 1) : ℕ) : ℝ)) *
          ∏ i : Fin d, u i ^ b i := by
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_pow_eq_sum_piAntidiag,
      mul_pow, Finset.prod_mul_distrib]
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨f, hf⟩ := exists_tuple_coordMult_eq (2 * k) b (Finset.mem_piAntidiag.mp hb).1
    have hprod_v : ∀ v : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, v i ^ b i) = ∏ t : Fin (2 * k), v (f t) := fun v => by
      rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin (2 * k))) f v]
      exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, ← hf i, coordMult]
    have hsum_v : (∑ v ∈ X, (Nat.multinomial Finset.univ b : ℝ) *
        ((∏ i : Fin d, v i ^ b i) * ∏ i : Fin d, u i ^ b i)) =
        (Nat.multinomial Finset.univ b : ℝ) * (∏ i : Fin d, u i ^ b i) * (C * multW f) := by
      rw [Finset.sum_congr rfl fun v _ => by
        rw [mul_comm (∏ i : Fin d, v i ^ b i), ← mul_assoc]]
      rw [← Finset.mul_sum, Finset.sum_congr rfl (fun v _ => hprod_v v), hfac f]
    rw [hsum_v]
    simp only [multW, hf]
    split_ifs <;> ring
  rw [hlhs, pow_mul, EuclideanSpace.real_norm_sq_eq u, Finset.sum_pow_eq_sum_piAntidiag, mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  refine congr_arg (C * ·) (Finset.sum_bij (fun (a : Fin d → ℕ) _ i => 2 * a i) ?_ ?_ ?_ ?_).symm
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩,
      fun i => ⟨a i, two_mul (a i)⟩⟩
    rw [← Finset.mul_sum, (Finset.mem_piAntidiag.mp ha).1]
  · exact fun _ _ _ _ h => funext fun i => by have := congr_fun h i; omega
  · intro b hb
    obtain ⟨hb_mem, hb_ev⟩ := Finset.mem_filter.mp hb
    have hdiv2 : ∀ i : Fin d, 2 * (b i / 2) = b i := fun i => by
      obtain ⟨r, hr⟩ := hb_ev i; omega
    refine ⟨fun i => b i / 2, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩,
      funext hdiv2⟩
    have hmul : 2 * ∑ i : Fin d, b i / 2 = 2 * k := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hdiv2 i]
      exact (Finset.mem_piAntidiag.mp hb_mem).1
    omega
  · intro a ha
    have hmul : ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * (Nat.multinomial Finset.univ a : ℝ) =
        (Nat.multinomial Finset.univ (fun i => 2 * a i) : ℝ) *
          ∏ i : Fin d, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ) := by
      exact_mod_cast doubleFactorial_mul_multinomial (Finset.mem_piAntidiag.mp ha).1
    have hupow : (∏ i : Fin d, (u i ^ 2) ^ a i) = ∏ i : Fin d, u i ^ (2 * a i) :=
      Finset.prod_congr rfl fun i _ => by rw [← pow_mul]
    simp_rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [← mul_assoc, hmul, hupow]

/-- An antipodal finite nonempty shell `X` of radius `r > 0` satisfying the odd double-factorial
tuple-factor law up to order `2 * mMax` (taking `(2 * 0 - 1)‼ = 0‼ = 1` for zero multiplicities by
truncated `ℕ` subtraction) is a spherical `(2 * mMax + 1)`-design. -/
theorem isSphericalDesign_of_even_tuple_factor {d mMax : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hne : X.Nonempty) (r : ℝ) (hr : 0 < r)
    (hsph : ∀ v ∈ X, ‖v‖ = r) (hneg : ∀ v ∈ X, -v ∈ X) (C : ℕ → ℝ)
    (hfac : ∀ k : ℕ, 1 ≤ k → k ≤ mMax → ∀ f : Fin (2 * k) → Fin d,
      (∑ v ∈ X, ∏ t : Fin (2 * k), v (f t)) =
        C k * (if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card)
          then ∏ i : Fin d,
            ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
              ℕ) : ℝ)
          else 0)) :
    IsSphericalDesign X (2 * mMax + 1) := by
  refine isSphericalDesign_of_even_zonalMoments hne hr hsph
    (fun m => C (m / 2) * ((Nat.doubleFactorial (2 * (m / 2) - 1) : ℕ) : ℝ))
    fun m _ hmt u => ?_
  rcases Nat.even_or_odd m with hmev | hmodd
  · obtain ⟨k, rfl⟩ := hmev
    have hk1 : 1 ≤ k := by omega
    have hkm : k ≤ mMax := by omega
    rw [ite_eq_left (Even.add_self k), ← two_mul, Nat.mul_div_cancel_left _ (by norm_num),
      sum_inner_even_pow_of_tuple_factor X k (C k) (hfac k hk1 hkm) u]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hmodd)]
    exact sum_eq_zero_of_antipodal hmodd hneg u

end MultinomialPairing

section DTypeTupleSums

private theorem dTypePair_sum_of_subset {d m : ℕ} (c : ℝ) (f : Fin m → Fin d) {i j : Fin d}
    (hij : i < j)
    (hsub : (Finset.univ.filter fun r : Fin d => 0 < coordMult f r) ⊆ ({i, j} : Finset (Fin d))) :
    let g := fun s₁ s₂ : ℝ => ∏ t : Fin m, (dTypeVec i j s₁ s₂) (f t)
    g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      if ∀ r : Fin d, Even (coordMult f r) then 4 * c ^ m else 0 := by
  intro g
  set S := Finset.univ.filter fun r : Fin d => 0 < coordMult f r
  have hcoord : ∀ t : Fin m, f t = i ∨ f t = j := fun t => by
    have ht : f t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordMult_pos_iff.mpr ⟨t, rfl⟩⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub ht
  have hfj : (Finset.univ.filter fun t : Fin m => ¬ f t = i) =
      Finset.univ.filter fun t => f t = j := Finset.ext fun t => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (hcoord t).resolve_left h, fun h h' => hij.ne (h'.symm.trans h)⟩
  have hsum_deg : coordMult f i + coordMult f j = m := by
    simpa only [coordMult, hfj, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t => f t = i)
  have hg_eq : ∀ s₁ s₂ : ℝ, g s₁ s₂ = s₁ ^ coordMult f i * s₂ ^ coordMult f j := fun s₁ s₂ => by
    have hterm : ∀ t : Fin m, (dTypeVec i j s₁ s₂) (f t) = if f t = i then s₁ else s₂ :=
      fun t => by rcases hcoord t with h | h <;> simp [dTypeVec, h, hij.ne, hij.ne']
    simp only [g, hterm, Finset.prod_ite, Finset.prod_const, coordMult, hfj]
  have hev_iff : (∀ r, Even (coordMult f r)) ↔ Even (coordMult f i) ∧ Even (coordMult f j) :=
    ⟨fun h => ⟨h i, h j⟩, fun ⟨hi, hj⟩ r => by
      by_cases hr : r ∈ S
      · rcases Finset.mem_insert.mp (hsub hr) with rfl | h' <;> simp_all
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
        exact hr ▸ Even.zero⟩
  have hpair : ∀ n : ℕ, (-c) ^ n + c ^ n = if Even n then 2 * c ^ n else 0 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h, h.neg_pow]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_pow]; ring
  rw [show g (-c) (-c) + g (-c) c + g c (-c) + g c c =
      ((-c) ^ coordMult f i + c ^ coordMult f i) *
        ((-c) ^ coordMult f j + c ^ coordMult f j) by simp only [hg_eq]; ring,
    hpair, hpair]
  simp only [hev_iff]
  by_cases hi : Even (coordMult f i) <;> by_cases hj : Even (coordMult f j) <;>
    simp only [hi, hj, ↓reduceIte, mul_zero, zero_mul, and_self, and_false, false_and]
  rw [show 2 * c ^ coordMult f i * (2 * c ^ coordMult f j) =
    4 * c ^ (coordMult f i + coordMult f j) by rw [pow_add]; ring, hsum_deg]

private theorem count_lt_pairs_superset_real {d : ℕ} (S : Finset (Fin d)) (hne : S.Nonempty) :
    (∑ i : Fin d, ∑ j : Fin d, if i < j ∧ S ⊆ ({i, j} : Finset (Fin d)) then (1 : ℝ) else 0) =
      if S.card = 1 then (d : ℝ) - 1 else if S.card = 2 then 1 else 0 := by
  have hsum_card : (∑ i : Fin d, ∑ j : Fin d,
      if i < j ∧ S ⊆ ({i, j} : Finset (Fin d)) then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2 ∧ S ⊆ {p.1, p.2}).card : ℕ) :
        ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole]
  rw [hsum_card]
  by_cases hS2 : S.card ≤ 2
  · have hbij : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2 ∧ S ⊆ {p.1, p.2}).card =
        ((Finset.univ.powersetCard 2).filter (S ⊆ ·)).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2})
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.1.ne⟩,
          (Finset.mem_filter.mp hp).2.2⟩)
        (fun p hp q hq heq => ?_) (fun A hA => ?_)
      · have hp' := (Finset.mem_filter.mp hp).2.1
        have hq' := (Finset.mem_filter.mp hq).2.1
        rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hp') (not_lt_of_gt hq')
      · obtain ⟨hApw, hSA⟩ := Finset.mem_filter.mp hA
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hApw).2
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hSA⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rwa [Finset.pair_comm]⟩,
            Finset.pair_comm y x⟩
    rw [hbij, Finset.card_filter_powersetCard_subset S Finset.univ 2 (Finset.subset_univ _) hS2,
      Finset.card_univ, Fintype.card_fin]
    have hpos := Finset.card_pos.mpr hne
    have h1d : 1 ≤ d := hpos.trans_le (by simpa using Finset.card_le_univ S)
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h | h <;> simp [h, Nat.cast_sub h1d]
  · have h0 : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2 ∧ S ⊆ {p.1, p.2}) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ ⟨_, hsub⟩ =>
        hS2 ((Finset.card_le_card hsub).trans Finset.card_le_two)
    have h1 : S.card ≠ 1 := by omega
    have h2 : S.card ≠ 2 := by omega
    simp [h0, h1, h2]

/-- Negating a root vector in `dTypeRoots d c` stays in `dTypeRoots d c`. -/
theorem dTypeRoots_neg_mem {d : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ dTypeRoots d c) : -v ∈ dTypeRoots d c := by
  rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
  refine mem_dTypeRoots_iff.mpr ⟨i, j, hij, !b₁, !b₂, ?_⟩
  ext k
  simp only [PiLp.neg_apply, dTypeVec, signVal_not]
  split_ifs <;> ring

/-- Coordinate characterization of `dTypeRoots d c` for `c ≥ 0`. -/
theorem mem_dTypeRoots_iff_abs {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ dTypeRoots d c ↔
      ∃ i j : Fin d, i ≠ j ∧ |v i| = c ∧ |v j| = c ∧ ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  have hsign : ∀ x : ℝ, |x| = c → signVal (decide (x < 0)) * c = x := fun x hx => by
    rcases (abs_eq hc).mp hx with rfl | rfl
    · simp [not_lt.mpr hc]
    · by_cases hc0 : c = 0
      · subst hc0; simp
      · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        simp [hpos]
  constructor
  · intro hv
    rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, rfl⟩
    refine ⟨i, j, hij.ne, ?_, ?_, fun k hki hkj => by simp [dTypeVec, hki, hkj]⟩
    · simp [dTypeVec, hij.ne, abs_mul, abs_of_nonneg hc]
    · simp [dTypeVec, hij.ne', abs_mul, abs_of_nonneg hc]
  · rintro ⟨i, j, hij, hvi, hvj, hzero⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hvj hvi (fun k hkj hki => hzero k hki hkj)
        (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine mem_dTypeRoots_iff.mpr ⟨i, j, hlt, decide (v i < 0), decide (v j < 0), ?_⟩
    ext k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; exact absurd hkj hij
    · subst hki; simp [dTypeVec, hkj, hsign (v k) hvi]
    · subst hkj; simp [dTypeVec, hki, hsign (v k) hvj]
    · simp [dTypeVec, hki, hkj, hzero k hki hkj]

/-- General coordinate-tuple evaluation over `dTypeRoots d c` for any positive even degree. -/
theorem sum_dTypeRoots_tuple {d k : ℕ} (hk : 1 ≤ k) (c : ℝ) (f : Fin (2 * k) → Fin d) :
    (∑ v ∈ dTypeRoots d c, ∏ t : Fin (2 * k), v (f t)) =
      if ∀ i : Fin d, Even ((Finset.univ.filter fun t => f t = i).card) then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
        else if S.card = 2 then 4 * c ^ (2 * k)
        else 0
      else 0 := by
  change _ = if ∀ i : Fin d, Even (coordMult f i) then
      let S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
      if S.card = 1 then 4 * ((d : ℝ) - 1) * c ^ (2 * k)
      else if S.card = 2 then 4 * c ^ (2 * k) else 0 else 0
  by_cases hc : c = 0
  · subst hc
    have hlhs : (∑ v ∈ dTypeRoots d 0, ∏ t : Fin (2 * k), v (f t)) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, _, _, _, rfl⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [dTypeVec])
    have h0pow : (0 : ℝ) ^ (2 * k) = 0 := zero_pow (by omega)
    rw [hlhs]
    split_ifs <;> simp [h0pow]
  · rw [sum_dTypeRoots hc]
    set S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
    have hS_ne : S.Nonempty := ⟨f ⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordMult_pos_iff.mpr ⟨⟨0, by omega⟩, rfl⟩⟩⟩
    have hterm : ∀ i j : Fin d,
        (if i < j then
          (∏ t : Fin (2 * k), (dTypeVec i j (-c) (-c)) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j (-c) c) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j c (-c)) (f t)) +
            (∏ t : Fin (2 * k), (dTypeVec i j c c) (f t)) else 0) =
        (if i < j ∧ S ⊆ {i, j} then (1 : ℝ) else 0) *
          (if ∀ r, Even (coordMult f r) then 4 * c ^ (2 * k) else 0) := fun i j => by
      by_cases hij : i < j
      · by_cases hsub : S ⊆ {i, j}
        · rw [ite_eq_left hij, ite_eq_left ⟨hij, hsub⟩, one_mul,
            dTypePair_sum_of_subset c f hij hsub]
        · obtain ⟨r, hrS, hr_not⟩ := Finset.not_subset.mp hsub
          obtain ⟨t₀, ht₀⟩ := coordMult_pos_iff.mp (Finset.mem_filter.mp hrS).right
          have hrne : r ≠ i ∧ r ≠ j := not_or.mp (by simpa using hr_not)
          have hzero : ∀ s₁ s₂ : ℝ, (∏ t : Fin (2 * k), (dTypeVec i j s₁ s₂) (f t)) = 0 :=
            fun s₁ s₂ => Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [dTypeVec, ht₀, hrne])
          simp [hij, hsub, hzero]
      · simp [hij]
    simp_rw [hterm, ← Finset.sum_mul, count_lt_pairs_superset_real S hS_ne]
    split_ifs <;> ring

end DTypeTupleSums

section BlockSignShell

private def evenSubsets {d : ℕ} (B : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  B.powerset.filter fun T => Even T.card

private noncomputable def signedBlockVec {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if i ∈ B then (if i ∈ T then -α else α) else 0

private theorem signedBlockVec_neg {d : ℕ} (α : ℝ) (B T : Finset (Fin d)) :
    -signedBlockVec α B T = signedBlockVec α B (B \ T) := by
  ext i
  simp only [PiLp.neg_apply, signedBlockVec]
  by_cases hiB : i ∈ B
  · by_cases hiT : i ∈ T <;> simp [hiB, hiT]
  · simp [hiB]

private theorem signedBlockVec_inj {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {B₁ T₁ B₂ T₂ : Finset (Fin d)} (hT₁ : T₁ ⊆ B₁) (hT₂ : T₂ ⊆ B₂)
    (heq : signedBlockVec α B₁ T₁ = signedBlockVec α B₂ T₂) : B₁ = B₂ ∧ T₁ = T₂ := by
  have hcoord : ∀ i : Fin d, (signedBlockVec α B₁ T₁) i = (signedBlockVec α B₂ T₂) i :=
    fun i => congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v i) heq
  have hB : B₁ = B₂ := Finset.ext fun i => by
    have hi := hcoord i
    simp only [signedBlockVec] at hi
    split_ifs at hi
    all_goals first
      | exact iff_of_true ‹_› ‹_›
      | exact iff_of_false ‹_› ‹_›
      | exact absurd (by linarith : α = 0) hα
  subst hB
  refine ⟨rfl, Finset.ext fun i => ?_⟩
  have hi := hcoord i
  by_cases hiB : i ∈ B₁
  · simp only [signedBlockVec, hiB, ↓reduceIte] at hi
    split_ifs at hi
    all_goals first
      | exact iff_of_true ‹_› ‹_›
      | exact iff_of_false ‹_› ‹_›
      | exact absurd (by linarith : α = 0) hα
  · exact ⟨fun h => absurd (hT₁ h) hiB, fun h => absurd (hT₂ h) hiB⟩

private theorem sum_evenSubsets_prod_sign {d w : ℕ} (hw : 0 < w) {B O : Finset (Fin d)}
    (hB : B.card = w) (hOB : O ⊆ B) :
    (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
      if O = ∅ ∨ O = B then (2 : ℝ) ^ (w - 1) else 0 := by
  classical
  let x : Fin d → Bool := fun i => decide (i ∈ O)
  have hsum : (∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) =
      (1 / 2 : ℝ) * ((∑ T ∈ B.powerset, chi ℝ T x * chi ℝ T 0) +
        ∑ T ∈ B.powerset, chi ℝ T x * chi ℝ T fun _ => true) := by
    rw [evenSubsets, Finset.sum_filter]
    symm
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hchi : (∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1)) = chi ℝ T x := by
      simp only [chi, show ∀ i, ((-1 : ℝ) ^ (x i).toNat) = if i ∈ O then (-1 : ℝ) else 1 from
        fun i => by by_cases hi : i ∈ O <;> simp [x, hi], Finset.prod_ite_mem, Finset.inter_comm]
    rw [hchi, chi_zero, chi_const_true]
    rcases Nat.even_or_odd T.card with hev | hod
    · rw [ite_eq_left hev, hev.neg_one_pow]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod), hod.neg_one_pow]; ring
  have hx0 : (∀ i ∈ B, x i = (0 : Fin d → Bool) i) ↔ O = ∅ := by
    simp only [x, Pi.zero_apply, Bool.zero_eq_false,
      decide_eq_false_iff_not, Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun h i hi => h i (hOB hi) hi, fun h i _ hi => h i hi⟩
  have hx1 : (∀ i ∈ B, x i = true) ↔ O = B := by
    simp only [x, decide_eq_true_eq]
    exact ⟨fun h => Finset.Subset.antisymm hOB h, fun h i hi => h ▸ hi⟩
  rw [hsum, sum_powerset_chi_mul_chi, sum_powerset_chi_mul_chi, hB]
  simp only [hx0, hx1]
  have hBne : B ≠ ∅ := (Finset.card_pos.mp (hB ▸ hw)).ne_empty
  have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ w = (2 : ℝ) ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    ring
  by_cases hO0 : O = ∅ <;> by_cases hOB' : O = B
  · exact absurd (hO0 ▸ hOB'.symm) hBne
  · simpa [hO0, hOB', hBne.symm] using hpow
  · simpa [hO0, hOB', hBne] using hpow
  · simp [hO0, hOB']

private theorem sum_signedBlockVec_evenSubsets {d w m : ℕ} (hw : 0 < w) (α : ℝ)
    {B : Finset (Fin d)} (hB : B.card = w) (f : Fin m → Fin d) :
    (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
      if (∀ t, f t ∈ B) ∧
          ((∀ i, Even (coordMult f i)) ∨ (Finset.univ.filter fun i => Odd (coordMult f i)) = B)
      then (2 : ℝ) ^ (w - 1) * α ^ m else 0 := by
  by_cases hfB : ∀ t, f t ∈ B
  · set O := Finset.univ.filter fun i : Fin d => Odd (coordMult f i)
    have hsum_prod : (∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t)) =
        α ^ m * ∑ T ∈ evenSubsets B, ∏ i ∈ O, (if i ∈ T then (-1 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hterm : ∀ t : Fin m, (signedBlockVec α B T) (f t) =
          α * (if f t ∈ T then (-1 : ℝ) else 1) := fun t => by
        simp only [signedBlockVec, hfB t, ↓reduceIte]; split_ifs <;> ring
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact congr_arg (α ^ m * ·) (Cslib.ForMathlib.Finset.prod_sign_comp_eq_prod_filter_odd f
        (fun i => if i ∈ T then (-1 : ℝ) else 1) fun i => by split_ifs <;> norm_num)
    have hOB : O ⊆ B := fun i hi => by
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).right
      obtain ⟨t, ht⟩ := coordMult_pos_iff.mp (by omega : 0 < coordMult f i)
      exact ht ▸ hfB t
    have hO_iff : O = ∅ ↔ ∀ i, Even (coordMult f i) := by
      simp only [O, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
        Nat.not_odd_iff_even]
    rw [hsum_prod, sum_evenSubsets_prod_sign hw hB hOB]
    simp only [eq_true hfB, true_and, ← hO_iff]
    split_ifs <;> ring
  · rw [ite_eq_right fun h : (∀ t, f t ∈ B) ∧ _ => hfB h.left]
    obtain ⟨t₀, ht₀⟩ := not_forall.mp hfB
    exact Finset.sum_eq_zero fun T _ =>
      Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [signedBlockVec, ht₀])

/-- Set of vectors supported on a block `B ∈ ℬ` taking `-α` on an even-cardinality subset
`T ⊆ B`, `α` on `B \ T`, and `0` outside `B`. -/
noncomputable def blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) (α : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  open Classical in ℬ.biUnion fun B => (evenSubsets B).image (signedBlockVec α B)

/-- Membership characterization for `blockSignShell ℬ α`. -/
theorem mem_blockSignShell_iff {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ blockSignShell ℬ α ↔
      ∃ B ∈ ℬ, ∃ T ⊆ B, Even T.card ∧
        v = WithLp.toLp 2 fun i => if i ∈ B then (if i ∈ T then -α else α) else 0 := by
  classical
  simp only [blockSignShell, evenSubsets, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, T, ⟨hTB, hevT⟩, rfl⟩
    exact ⟨B, hB, T, hTB, hevT, rfl⟩
  · rintro ⟨B, hB, T, hTB, hevT, rfl⟩
    exact ⟨B, hB, T, ⟨hTB, hevT⟩, rfl⟩

/-- Coordinate values of vectors in `blockSignShell ℬ α` belong to `{α, -α, 0}`. -/
theorem mem_blockSignShell_apply {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) (i : Fin d) :
    v i = α ∨ v i = -α ∨ v i = 0 := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, _, T, _, _, rfl⟩
  by_cases hiB : i ∈ B <;> by_cases hiT : i ∈ T <;> simp [hiB, hiT]

/-- Every vector in `blockSignShell ℬ α` has norm `√w * |α|` when all blocks have size `w`. -/
theorem mem_blockSignShell_norm {d : ℕ} (w : ℕ) {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (hcard : ∀ B ∈ ℬ, B.card = w) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    ‖v‖ = Real.sqrt w * |α| := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, T, _, _, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg α)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg w), sq_abs]
  have hterm : ∀ i : Fin d,
      (if i ∈ B then (if i ∈ T then -α else α) else 0) ^ 2 = if i ∈ B then α ^ 2 else 0 :=
    fun i => by by_cases hiB : i ∈ B <;> by_cases hiT : i ∈ T <;> simp [hiB, hiT]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    hcard B hB]

/-- Negating a vector in `blockSignShell ℬ α` preserves membership when all blocks have even
cardinality. -/
theorem blockSignShell_neg_mem {d : ℕ} {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (heven : ∀ B ∈ ℬ, Even B.card) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ blockSignShell ℬ α) :
    -v ∈ blockSignShell ℬ α := by
  rcases mem_blockSignShell_iff.mp hv with ⟨B, hB, T, hTB, hevT, rfl⟩
  change -signedBlockVec α B T ∈ blockSignShell ℬ α
  rw [signedBlockVec_neg]
  refine mem_blockSignShell_iff.mpr ⟨B, hB, B \ T, Finset.sdiff_subset, ?_, rfl⟩
  rw [Finset.card_sdiff_of_subset hTB]
  obtain ⟨r, hr⟩ := heven B hB
  obtain ⟨k, hk⟩ := hevT
  exact ⟨r - k, by omega⟩

/-- `dTypeRoots d c` is disjoint from `blockSignShell ℬ α` whenever `c ≠ 0` and `|α| ≠ |c|`. -/
theorem disjoint_dTypeRoots_blockSignShell {d : ℕ} (ℬ : Finset (Finset (Fin d))) {c α : ℝ}
    (hc : c ≠ 0) (hne : |α| ≠ |c|) : Disjoint (dTypeRoots d c) (blockSignShell ℬ α) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_dTypeRoots_iff.mp hv₁ with ⟨i, j, hij, b₁, b₂, rfl⟩
  have hi_abs : |(dTypeVec i j (signVal b₁ * c) (signVal b₂ * c)) i| = |c| := by
    simp [dTypeVec, hij.ne, abs_mul]
  rcases mem_blockSignShell_apply hv₂ i with hi | hi | hi
  · rw [hi] at hi_abs; exact hne hi_abs
  · rw [hi, abs_neg] at hi_abs; exact hne hi_abs
  · rw [hi, abs_zero] at hi_abs; exact hc (abs_eq_zero.mp hi_abs.symm)

/-- Coordinate-tuple product sum over `blockSignShell ℬ α` for `α ≠ 0` when every block has
positive size `w`. -/
theorem sum_blockSignShell_tuple {d w m : ℕ} (hw : 0 < w) (ℬ : Finset (Finset (Fin d)))
    (α : ℝ) (hα : α ≠ 0) (hcard : ∀ B ∈ ℬ, B.card = w) (f : Fin m → Fin d) :
    (∑ v ∈ blockSignShell ℬ α, ∏ t : Fin m, v (f t)) =
      if ∀ i : Fin d, Even (Finset.univ.filter fun t => f t = i).card then
        let S := Finset.univ.filter fun i : Fin d =>
          0 < (Finset.univ.filter fun t => f t = i).card
        (2 : ℝ) ^ (w - 1) * α ^ m * ((ℬ.filter fun B => S ⊆ B).card : ℝ)
      else
        let O := Finset.univ.filter fun i : Fin d =>
          Odd (Finset.univ.filter fun t => f t = i).card
        if O ∈ ℬ ∧ ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0 := by
  have hmem : ∀ {B T : Finset (Fin d)}, T ∈ evenSubsets B → T ⊆ B := fun hT =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).left
  have hsplit : (∑ v ∈ blockSignShell ℬ α, ∏ t : Fin m, v (f t)) =
      ∑ B ∈ ℬ, ∑ T ∈ evenSubsets B, ∏ t : Fin m, (signedBlockVec α B T) (f t) := by
    classical
    rw [blockSignShell, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun B _ => Finset.sum_image fun _ h₁ _ h₂ heq =>
        (signedBlockVec_inj hα (hmem h₁) (hmem h₂) heq).right
    · intro B₁ _ B₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨T₂, hT₂, heq⟩
      exact hne (signedBlockVec_inj hα (hmem hT₁) (hmem hT₂) heq.symm).left
  rw [hsplit, Finset.sum_congr rfl fun B hB => sum_signedBlockVec_evenSubsets hw α (hcard B hB) f]
  change _ = if ∀ i : Fin d, Even (coordMult f i) then _ else _
  by_cases hev : ∀ i : Fin d, Even (coordMult f i)
  · rw [ite_eq_left hev]
    let S := Finset.univ.filter fun i : Fin d => 0 < coordMult f i
    have hiff : ∀ B : Finset (Fin d), (∀ t, f t ∈ B) ↔ S ⊆ B := fun B =>
      ⟨fun hf i hi => (coordMult_pos_iff.mp (Finset.mem_filter.mp hi).right).elim fun t ht =>
          ht ▸ hf t,
       fun hsub t =>
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordMult_pos_iff.mpr ⟨t, rfl⟩⟩)⟩
    rw [Finset.sum_congr rfl (g := fun B => if S ⊆ B then (2 : ℝ) ^ (w - 1) * α ^ m else 0)
        (fun B _ => by simp only [hiff B, eq_true hev, true_or, and_true]),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  · rw [ite_eq_right hev]
    set O := Finset.univ.filter fun i : Fin d => Odd (coordMult f i)
    rw [Finset.sum_congr rfl (g := fun B =>
        if B = O then (if ∀ t, f t ∈ O then (2 : ℝ) ^ (w - 1) * α ^ m else 0) else 0)
        (fun B _ => by
          by_cases hBO : B = O
          · subst hBO; simp only [eq_false hev, false_or, and_true, ↓reduceIte]
          · rw [ite_eq_right hBO, ite_eq_right fun h => hBO (h.2.resolve_left hev).symm]),
      Finset.sum_ite_eq']
    exact (ite_and _ _ _ _).symm

/-- Cardinality of `blockSignShell ℬ α` for `α ≠ 0` when every block has positive size `w`. -/
theorem blockSignShell_card {d w : ℕ} (hw : 0 < w) {ℬ : Finset (Finset (Fin d))} {α : ℝ}
    (hα : α ≠ 0) (hcard : ∀ B ∈ ℬ, B.card = w) :
    (blockSignShell ℬ α).card = 2 ^ (w - 1) * ℬ.card := by
  have hsum := sum_blockSignShell_tuple hw ℬ α hα hcard (Fin.elim0 : Fin 0 → Fin d)
  have hev : ∀ i : Fin d, Even (Finset.univ.filter fun t : Fin 0 => Fin.elim0 t = i).card :=
    fun i => by simp
  have hS : (Finset.univ.filter fun i : Fin d =>
      0 < (Finset.univ.filter fun t : Fin 0 => Fin.elim0 t = i).card) = ∅ := by
    ext i; simp
  simp only [Fin.prod_univ_zero, Finset.sum_const, nsmul_eq_mul, mul_one, ite_eq_left hev, hS,
    Finset.empty_subset, Finset.filter_true, pow_zero] at hsum
  exact_mod_cast hsum

end BlockSignShell

end Cslib.ForMathlib.SphericalDesign
