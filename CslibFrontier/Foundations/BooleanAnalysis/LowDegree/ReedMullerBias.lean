/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coset Bias Reduction and Exact Restricted Reed–Muller Dimension on the Boolean Cube

This module establishes two ingredients for large-deviation bounds on the bias and weight
distribution of low-degree polynomials on the Boolean cube `ι → Bool`
([BenEliezerHodLovett2012]; [Wei1991]):

1. **Coset bias shift reduction and the affine Parseval tail bound** over `𝔽₂ = ZMod 2` on any
   finite coordinate set `ι`: Cauchy–Schwarz reduces shifted bias counts in any `𝔽₂`-subspace
   uniformly to unshifted bias counts, and Parseval's identity bounds the fraction of affine
   polynomials `P ∈ lowDegree (ZMod 2) ι 1` with `|signBias (h + P)| ≥ η`. Both serve as
   supporting ingredients for shifted versions and the degree-`1` base case of the low-degree
   polynomial bias tail estimate [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2].
2. **Exact minimum restricted dimension of multilinear Reed–Muller spaces** over any field `K` and
   any coordinate set `ι`. For an `[n, k]` linear code `C ⊆ K^n` and a coordinate subset `S` of
   cardinality `N`, the kernel of restriction to `S` is the subcode supported in `Sᶜ` (size
   `n - N`), so rank-nullity gives `dim (C|_S) = k - max {r | d_r(C) ≤ n - N}` in terms of Wei's
   generalized Hamming weights `d_r(C)`. Over `𝔽₂`, Wei's duality theorem [Wei1991, Theorem 3]
   and Reed–Muller self-duality `RM(a, m)⊥ = RM(m - 1 - a, m)` dualize this minimum restricted
   dimension to Wei's exact generalized Hamming weight hierarchy for binary Reed–Muller codes
   [Wei1991, Section V, Theorem 8] (with first-order case [Wei1991, Theorem 5]). Here both the
   lower bound and sharpness are proved directly by coordinate-slice induction over an arbitrary
   field `K` (rather than only `𝔽₂`), and the dyadic lower bound yields the truncated Reed–Muller
   dimension and independent evaluation-point corollary [BenEliezerHodLovett2012, ECCC TR08-080,
   Lemma 4] over arbitrary fields `K` and coordinate types `ι`.

## Main definitions

* `Cslib.BitString.signBias`: the signed bias `𝔼_y [(-1)^{f(y)}]` of `f : (ι → Bool) → ZMod 2`,
  defined via `signVal` and `bitEquiv : ZMod 2 ≃+* Bool` (with instance-agnostic sum formula
  `Cslib.BitString.signBias_eq_sum`).
* `Cslib.BitString.rmMinDim`: the recursive binary-expansion quantity
  `rmMinDim a N = ∑_{i ≤ a} C(⌊log₂ N⌋, i) + rmMinDim (a - 1) (N - 2^{⌊log₂ N⌋})` (with equation
  lemmas `rmMinDim_zero_right`, `rmMinDim_zero_left`, and `rmMinDim_succ_succ`).
* `Cslib.BitString.lowDegreeRestrict`: linear restriction map evaluating polynomials in
  `lowDegree K ι a` on a finite subset `S : Finset (ι → Bool)`.
* `Cslib.BitString.evalMonoVec`: degree-`≤ a` multilinear monomial evaluation vector of a point
  `x : ι → Bool` over `K`.

## Main results

* `Cslib.BitString.abs_signBias_le_one`: `|signBias f| ≤ 1`.
* `Cslib.BitString.card_submodule_add_bias_ge_le`: Cauchy–Schwarz coset reduction bounding
  `#{A ∈ V | |signBias (A + h)| ≥ η}` by `(4 / η²) · #{D ∈ V | |signBias D| ≥ η² / 2}`, uniformly
  in the shift `h` (supporting shifted applications of [BenEliezerHodLovett2012, ECCC TR08-080,
  Lemma 2]).
* `Cslib.BitString.card_lowDegree_one_add_bias_ge_le`: Parseval tail bound showing that at most a
  `1 / (η² · 2^{|ι|})` fraction of `P ∈ lowDegree (ZMod 2) ι 1` satisfy `|signBias (h + P)| ≥ η`
  (degree-`1` base case for [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2]).
* `Cslib.BitString.rmMinDim_le_finrank_lowDegreeRestrict`: for every field `K`, coordinate type `ι`,
  degree `a : ℕ`, and finite subset `S : Finset (ι → Bool)`, the restriction image of
  `lowDegree K ι a` on `S` has `K`-dimension at least `rmMinDim a #S` (dual to [Wei1991,
  Theorem 3] and [Wei1991, Section V, Theorem 8], generalized from `𝔽₂` to arbitrary fields `K`).
* `Cslib.BitString.exists_finset_finrank_lowDegreeRestrict_eq`: sharpness of `rmMinDim` — for
  every finite `ι` and `N ≤ 2 ^ |ι|`, there is an `N`-element subset `S : Finset (ι → Bool)` on
  which the restricted dimension equals `rmMinDim a N` ([Wei1991, Section V, Theorem 8],
  generalized to arbitrary fields `K`).
* `Cslib.BitString.exists_linearIndependent_evalMonoVec`: every subset `S : Finset (ι → Bool)`
  with `#S ≥ 2 ^ m` contains `∑_{i ≤ a} C(m, i)` points whose degree-`≤ a` monomial evaluation
  vectors are `K`-linearly independent ([BenEliezerHodLovett2012, ECCC TR08-080, Lemma 4],
  generalized from `𝔽₂` to arbitrary fields `K` and coordinate types `ι`).

## References

* [I. Ben-Eliezer, R. Hod, and S. Lovett, *Random Low-Degree Polynomials Are Hard to
  Approximate*][BenEliezerHodLovett2012]
* [V. K. Wei, *Generalized Hamming Weights for Linear Codes*][Wei1991]
-/

public section

namespace Cslib.BitString

open Finset Module

/-! ### 1. Signed Bias and Cauchy–Schwarz Coset Shift Reduction -/

/-- The signed bias `𝔼_y [(-1)^{f(y)}]` of a Boolean-cube function `f : (ι → Bool) → ZMod 2`,
expressed using `signVal` and the ring isomorphism `bitEquiv : ZMod 2 ≃+* Bool`. -/
noncomputable def signBias {ι : Type*} [Fintype ι] (f : (ι → Bool) → ZMod 2) : ℝ :=
  letI := Classical.decEq ι
  (∑ y : ι → Bool, signVal (bitEquiv (f y))) / (2 ^ Fintype.card ι : ℝ)

/-- Sum formula for `signBias` using any `Fintype` instance on `ι → Bool`. -/
theorem signBias_eq_sum {ι : Type*} [Fintype ι] [Fintype (ι → Bool)]
    (f : (ι → Bool) → ZMod 2) :
    signBias f = (∑ y : ι → Bool, signVal (bitEquiv (f y))) / (2 ^ Fintype.card ι : ℝ) := by
  simp only [signBias]
  congr!

private theorem signBias_add_one {ι : Type*} [Fintype ι]
    (h : (ι → Bool) → ZMod 2) :
    signBias (fun y => h y + 1) = -signBias h := by
  have h1 : signVal (bitEquiv (1 : ZMod 2)) = -1 := by simp [signVal, bitEquiv]
  simp only [signBias, signVal_bitEquiv_add, h1, mul_neg_one, sum_neg_distrib, neg_div]

/-- The signed bias lies in `[-1, 1]`. -/
theorem abs_signBias_le_one {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ZMod 2) :
    |signBias f| ≤ 1 := by
  classical
  have hden : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [signBias_eq_sum, abs_div, abs_of_pos hden, div_le_one hden]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_signVal])

/-- Cauchy–Schwarz double-sum inequality `(#L · η)² ≤ ∑_{A₁, A₂ ∈ L} signBias (A₁ + A₂)` for any
set `L` of functions with one-sided shifted bias `signBias (A + h) ≥ η`. -/
private theorem sq_card_mul_le_sum_pair_signBias {ι : Type*} [Fintype ι]
    {V : Submodule (ZMod 2) ((ι → Bool) → ZMod 2)} (L : Finset V)
    (h : (ι → Bool) → ZMod 2) {η : ℝ} (hη : 0 ≤ η)
    (hL : ∀ A ∈ L, η ≤ signBias (A.val + h)) :
    ((#L : ℝ) * η) ^ 2 ≤ ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.val + A₂.val) := by
  classical
  let χ (f : (ι → Bool) → ZMod 2) (y : ι → Bool) : ℝ := signVal (bitEquiv (f y))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hcs : (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.val y) ^ 2 ≤
      (2 ^ Fintype.card ι : ℝ) * ∑ y : ι → Bool, (∑ A ∈ L, χ A.val y) ^ 2 := by
    have hsq1 (y : ι → Bool) : χ h y ^ 2 = 1 := by simp only [χ, sq, signVal_mul_self]
    simpa [mul_pow, hsq1] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ι → Bool)))
      (f := fun y => χ h y * ∑ A ∈ L, χ A.val y)
  have hS_le : (#L : ℝ) * η ≤
      (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.val y) / (2 ^ Fintype.card ι : ℝ) := by
    have hsum : ∑ A ∈ L, signBias (A.val + h) =
        (∑ y : ι → Bool, χ h y * ∑ A ∈ L, χ A.val y) / (2 ^ Fintype.card ι : ℝ) := by
      sum_ring [signBias_eq_sum, χ, Pi.add_apply, signVal_bitEquiv_add]
    rw [← hsum]
    simpa [nsmul_eq_mul] using sum_le_sum hL
  have hsq : ((#L : ℝ) * η) ^ 2 ≤
      (∑ y : ι → Bool, (∑ A ∈ L, χ A.val y) ^ 2) / (2 ^ Fintype.card ι : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hS_le 2).trans ?_
    rw [div_pow, div_le_div_iff₀ (pow_pos h2pos 2) h2pos]
    nlinarith
  refine hsq.trans_eq ?_
  sum_ring [signBias_eq_sum, χ, Pi.add_apply, signVal_bitEquiv_add]

/-- One-sided Cauchy–Schwarz coset shift reduction for `signBias (A + h) ≥ η`. -/
private theorem card_submodule_add_bias_pos_ge_le {ι : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) ((ι → Bool) → ZMod 2)) [Fintype V]
    (h : (ι → Bool) → ZMod 2) {η : ℝ} (hη : 0 < η) :
    (#{A : V | η ≤ signBias (A.val + h)} : ℝ) ≤
      (2 / η ^ 2) * #{D : V | η ^ 2 / 2 ≤ |signBias D.val|} := by
  classical
  let L : Finset V := {A : V | η ≤ signBias (A.val + h)}
  let Bad : Finset V := {D : V | η ^ 2 / 2 ≤ |signBias D.val|}
  change (#L : ℝ) ≤ (2 / η ^ 2) * #Bad
  rcases Nat.eq_zero_or_pos #L with hL0 | hL_pos
  · rw [hL0, Nat.cast_zero]
    positivity
  have hL_pos' : (0 : ℝ) < #L := Nat.cast_pos.2 hL_pos
  have hsq := sq_card_mul_le_sum_pair_signBias L h hη.le fun _ hA => (mem_filter.1 hA).2
  have hpair : ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.val + A₂.val) ≤
      (#L : ℝ) * #Bad + (#L : ℝ) ^ 2 * (η ^ 2 / 2) := by
    calc ∑ A₁ ∈ L, ∑ A₂ ∈ L, signBias (A₁.val + A₂.val)
        ≤ ∑ A₁ ∈ L, ∑ A₂ ∈ L, ((if A₁ + A₂ ∈ Bad then (1 : ℝ) else 0) + η ^ 2 / 2) :=
          sum_le_sum fun A₁ _ => sum_le_sum fun A₂ _ => by
            split_ifs with hb
            · linarith [(le_abs_self _).trans (abs_signBias_le_one (A₁.val + A₂.val)), sq_nonneg η]
            · simp only [Bad, mem_filter, mem_univ, true_and, not_le, Submodule.coe_add] at hb
              linarith [(le_abs_self _).trans hb.le]
      _ = (∑ A₁ ∈ L, (#{A₂ ∈ L | A₁ + A₂ ∈ Bad} : ℝ)) + (#L : ℝ) ^ 2 * (η ^ 2 / 2) := by
          simp only [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
          ring
      _ ≤ (#L : ℝ) * #Bad + (#L : ℝ) ^ 2 * (η ^ 2 / 2) := by
          gcongr
          refine (sum_le_sum fun A₁ _ => (Nat.cast_le (α := ℝ)).2 (?_ : _ ≤ #Bad)).trans_eq
            (by simp [nsmul_eq_mul])
          rw [← card_image_of_injective _ (add_right_injective A₁)]
          exact card_le_card fun _ hD =>
            let ⟨_, hA₂, heq⟩ := mem_image.1 hD
            heq ▸ (mem_filter.1 hA₂).2
  rw [show (2 / η ^ 2) * (#Bad : ℝ) = (#Bad : ℝ) / (η ^ 2 / 2) by field_simp]
  exact (le_div_iff₀ (by positivity : 0 < η ^ 2 / 2)).2 (by nlinarith [hsq.trans hpair])

/-- **Cauchy–Schwarz coset bias shift reduction**: for any `𝔽₂`-subspace `V` of Boolean-cube
functions, any shift `h : (ι → Bool) → ZMod 2`, and any `η > 0`, the number of `A ∈ V` with
`|signBias (A + h)| ≥ η` is at most `(4 / η²)` times the number of `D ∈ V` with
`|signBias D| ≥ η² / 2`. This is a standard Cauchy–Schwarz coset-reduction step supporting shifted
applications of the low-degree bias tail bound [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2]
(not separately numbered in that source). -/
theorem card_submodule_add_bias_ge_le {ι : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) ((ι → Bool) → ZMod 2)) [Fintype V]
    (h : (ι → Bool) → ZMod 2) {η : ℝ} (hη : 0 < η) :
    (#{A : V | η ≤ |signBias (A.val + h)|} : ℝ) ≤
      (4 / η ^ 2) * #{D : V | η ^ 2 / 2 ≤ |signBias D.val|} := by
  classical
  let L_pos : Finset V := {A : V | η ≤ signBias (A.val + h)}
  let L_neg : Finset V := {A : V | η ≤ signBias (A.val + fun y => h y + 1)}
  have hsub : ({A : V | η ≤ |signBias (A.val + h)|} : Finset V) ⊆ L_pos ∪ L_neg := fun A hA => by
    simp only [L_pos, L_neg, mem_union, mem_filter, mem_univ, true_and] at hA ⊢
    rcases le_abs.1 hA with hp | hn
    · exact Or.inl hp
    · refine Or.inr ?_
      rwa [show (A.val + fun y => h y + 1) = fun y => (A.val + h) y + 1 from
        funext fun y => (add_assoc (A.val y) (h y) 1).symm, signBias_add_one]
  have hcard : (#{A : V | η ≤ |signBias (A.val + h)|} : ℝ) ≤ #L_pos + #L_neg := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith [card_submodule_add_bias_pos_ge_le V h hη,
    card_submodule_add_bias_pos_ge_le V (fun y => h y + 1) hη,
    show (4 / η ^ 2 : ℝ) * #{D : V | η ^ 2 / 2 ≤ |signBias D.val|} =
      (2 / η ^ 2) * #{D : V | η ^ 2 / 2 ≤ |signBias D.val|} +
        (2 / η ^ 2) * #{D : V | η ^ 2 / 2 ≤ |signBias D.val|} by ring]

/-! ### 2. Affine Parseval Tail Bound (`lowDegree (ZMod 2) ι 1`) -/

/-- Parameterize affine `𝔽₂`-polynomials `(c, S) ↦ (y ↦ c + ∑_{i ∈ S} y_i)`. -/
private def affineOf {ι : Type*} (p : ZMod 2 × Finset ι) : lowDegree (ZMod 2) ι 1 :=
  ⟨fun y => p.fst + ∑ i ∈ p.snd, bitVal (ZMod 2) (y i), by
    refine Submodule.add_mem _ (const_mem_lowDegree 1 p.fst) ?_
    have hfn : (fun y : ι → Bool => ∑ i ∈ p.snd, bitVal (ZMod 2) (y i)) =
        ∑ i ∈ p.snd, fun y => bitVal (ZMod 2) (y i) := funext fun y => by simp
    rw [hfn]
    exact Submodule.sum_mem _ fun i _ => bitVal_mem_lowDegree i⟩

private theorem affineOf_bijective {ι : Type*} [Finite ι] :
    Function.Bijective (affineOf (ι := ι)) := by
  classical
  cases nonempty_fintype ι
  have hinj : Function.Injective (affineOf (ι := ι)) := by
    rintro ⟨c₁, S₁⟩ ⟨c₂, S₂⟩ heq
    have hfun := congrArg Subtype.val heq
    have hc : c₁ = c₂ := by simpa [affineOf, bitVal] using congrFun hfun (fun _ => false)
    subst hc
    refine Prod.ext rfl (Finset.ext fun i => ?_)
    have hei := congrFun hfun (fun j => decide (j = i))
    simp only [affineOf, add_right_inj, bitVal, decide_eq_true_eq, sum_ite_eq'] at hei
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
  have hcard : Fintype.card (ZMod 2 × Finset ι) = Fintype.card (lowDegree (ZMod 2) ι 1) := by
    rw [Fintype.card_prod, ZMod.card 2, Fintype.card_finset,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := lowDegree (ZMod 2) ι 1), ZMod.card 2,
      finrank_lowDegree, card_filter_card_le_eq_sum_choose, sum_range_succ, sum_range_one,
      Nat.choose_zero_right, Nat.choose_one_right, add_comm, pow_succ']
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩

private theorem signVal_bitEquiv_sum_eq_chi {ι : Type*} (S : Finset ι) (y : ι → Bool) :
    signVal (bitEquiv (∑ i ∈ S, bitVal (ZMod 2) (y i))) = chi ℝ S y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chi, signVal, bitEquiv]
  | insert a S ha ih =>
    rw [sum_insert ha, signVal_bitEquiv_add, ih, ← singleton_union,
      chi_union (disjoint_singleton_left.2 ha), chi_singleton]
    cases y a <;> rfl

private theorem abs_signBias_add_affineOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ZMod 2) (c : ZMod 2) (S : Finset ι) :
    |signBias (h + (affineOf (c, S)).val)| =
      |fourierCoeff (fun y => signVal (bitEquiv (h y))) S| := by
  have heq : signBias (h + (affineOf (c, S)).val) =
      signVal (bitEquiv c) * fourierCoeff (fun y => signVal (bitEquiv (h y))) S := by
    sum_ring [signBias_eq_sum, fourierCoeff_eq_sum, Pi.add_apply, affineOf,
      signVal_bitEquiv_add, signVal_bitEquiv_sum_eq_chi]
  rw [heq, abs_mul, abs_signVal, one_mul]

/-- **Parseval bias tail bound for random affine `𝔽₂`-polynomials**: for any finite coordinate type
`ι`, any shift `h : (ι → Bool) → ZMod 2`, and any `η > 0`, the fraction of affine polynomials
`P ∈ lowDegree (ZMod 2) ι 1` with `|signBias (h + P)| ≥ η` is at most `1 / (η² · 2 ^ |ι|)`. This
follows from Parseval's identity for `±1`-valued Boolean functions (`sum_fourierCoeff_sq_signVal`)
and serves as the degree-`1` base case for the bias concentration estimate
[BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2] (not separately numbered in that source). -/
theorem card_lowDegree_one_add_bias_ge_le {ι : Type*} [Fintype ι]
    (h : (ι → Bool) → ZMod 2) [Fintype (lowDegree (ZMod 2) ι 1)] {η : ℝ} (hη : 0 < η) :
    (#{P : lowDegree (ZMod 2) ι 1 | η ≤ |signBias (h + P.val)|} : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) ι 1) : ℝ) ≤
      1 / (η ^ 2 * (2 ^ Fintype.card ι : ℝ)) := by
  classical
  let fR (y : ι → Bool) : ℝ := signVal (bitEquiv (h y))
  let eqv : ZMod 2 × Finset ι ≃ lowDegree (ZMod 2) ι 1 :=
    Equiv.ofBijective affineOf affineOf_bijective
  have hcard_V : Fintype.card (lowDegree (ZMod 2) ι 1) = 2 * 2 ^ Fintype.card ι := by
    rw [← Fintype.card_congr eqv, Fintype.card_prod, ZMod.card 2, Fintype.card_finset]
  have hcount_S : (#{S : Finset ι | η ≤ |fourierCoeff fR S|} : ℝ) ≤ 1 / η ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hη), ← sum_fourierCoeff_sq_signVal (fun y => bitEquiv (h y))]
    calc (#{S : Finset ι | η ≤ |fourierCoeff fR S|} : ℝ) * η ^ 2
        = ∑ _S ∈ {S : Finset ι | η ≤ |fourierCoeff fR S|}, η ^ 2 := by simp
      _ ≤ ∑ S ∈ {S : Finset ι | η ≤ |fourierCoeff fR S|}, fourierCoeff fR S ^ 2 :=
          sum_le_sum fun S hS => sq_abs (fourierCoeff fR S) ▸
            pow_le_pow_left₀ hη.le (mem_filter.1 hS).2 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hfilt : #{P : lowDegree (ZMod 2) ι 1 | η ≤ |signBias (h + P.val)|} =
      2 * #{S : Finset ι | η ≤ |fourierCoeff fR S|} := by
    have hbij : #{P : lowDegree (ZMod 2) ι 1 | η ≤ |signBias (h + P.val)|} =
        #((univ : Finset (ZMod 2)) ×ˢ ({S : Finset ι | η ≤ |fourierCoeff fR S|} : Finset _)) :=
      (card_equiv eqv fun ⟨c, S⟩ => by simp [eqv, abs_signBias_add_affineOf, fR]).symm
    rw [hbij, card_product, card_univ, ZMod.card 2]
  rw [hfilt, hcard_V, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← div_div]
  exact div_le_div_of_nonneg_right hcount_S (by positivity)

/-! ### 3. Minimum Restricted Reed–Muller Dimension Recurrence -/

/-- Minimum dimension of the degree-`≤ a` multilinear polynomial space `lowDegree K ι a` restricted
to any `N`-element subset of the Boolean cube `ι → Bool` (for `N ≤ 2 ^ |ι|`): `0` for `N = 0`, `1`
for `a = 0` and `N > 0`, and `∑_{i ≤ a} C(⌊log₂ N⌋, i) + rmMinDim (a - 1) (N - 2^{⌊log₂ N⌋})`
otherwise. For binary Reed–Muller codes, rank-nullity on `ker (lowDegreeRestrict K S a)` and Wei's
duality theorem [Wei1991, Theorem 3] dualize this quantity to Wei's generalized Hamming weight
hierarchy [Wei1991, Section V, Theorem 8] (first-order case [Wei1991, Theorem 5]). -/
@[expose] def rmMinDim : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | a + 1, N + 1 =>
    (∑ i ∈ range (a + 2), (Nat.log 2 (N + 1)).choose i) +
      rmMinDim a (N + 1 - 2 ^ Nat.log 2 (N + 1))
termination_by _ N => N
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos N) (Nat.two_pow_pos _)

/-- `rmMinDim a 0 = 0` for every degree bound `a`. -/
@[simp] theorem rmMinDim_zero_right (a : ℕ) : rmMinDim a 0 = 0 := by
  rw [rmMinDim]

/-- `rmMinDim 0 (N + 1) = 1` for degree `0` on any nonempty subset size `N + 1`. -/
@[simp] theorem rmMinDim_zero_left (N : ℕ) : rmMinDim 0 (N + 1) = 1 := by
  rw [rmMinDim]

/-- Unfolding recurrence for `rmMinDim (a + 1) (N + 1)` in terms of `⌊log₂ (N + 1)⌋`. -/
theorem rmMinDim_succ_succ (a N : ℕ) :
    rmMinDim (a + 1) (N + 1) =
      (∑ i ∈ range (a + 2), (Nat.log 2 (N + 1)).choose i) +
        rmMinDim a (N + 1 - 2 ^ Nat.log 2 (N + 1)) := by
  rw [rmMinDim]

/-- Integer-degree extension of `rmMinDim` (`0` for `a < 0`) used in the subadditivity induction. -/
private def sumChoose (m : ℕ) (a : ℤ) : ℕ :=
  if a < 0 then 0 else ∑ i ∈ range (a.toNat + 1), m.choose i

private theorem sumChoose_neg (m : ℕ) {a : ℤ} (ha : a < 0) : sumChoose m a = 0 := by
  simp [sumChoose, ha]

private theorem sumChoose_zero (m : ℕ) : sumChoose m 0 = 1 := by simp [sumChoose]

private theorem sumChoose_natCast (m a : ℕ) :
    sumChoose m (a : ℤ) = ∑ i ∈ range (a + 1), m.choose i := by simp [sumChoose]

private theorem sumChoose_mono_right (m : ℕ) {a b : ℤ} (hab : a ≤ b) :
    sumChoose m a ≤ sumChoose m b := by
  by_cases ha : a < 0
  · simp [sumChoose, ha]
  · simp only [sumChoose, ha, show ¬ b < 0 by omega, ↓reduceIte]
    exact sum_le_sum_of_subset (range_mono (by omega))

private theorem sumChoose_succ (m : ℕ) (a : ℤ) :
    sumChoose (m + 1) a = sumChoose m a + sumChoose m (a - 1) := by
  by_cases ha : a < 0
  · simp [sumChoose, ha, show a - 1 < 0 by omega]
  · rcases eq_or_lt_of_le (not_lt.1 ha) with rfl | hpos
    · simp [sumChoose]
    · simp only [sumChoose, ha, show ¬ a - 1 < 0 by omega, ↓reduceIte,
        show a.toNat = (a - 1).toNat + 1 by omega, sum_range_succ' (fun i => (m + 1).choose i),
        Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one, sum_add_distrib,
        sum_range_succ' (fun i => m.choose i)]
      omega

private theorem sumChoose_mono_left {m n : ℕ} (hmn : m ≤ n) (a : ℤ) :
    sumChoose m a ≤ sumChoose n a := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (sumChoose_succ _ a ▸ Nat.le_add_right _ _)

private theorem sumChoose_sub_pred (m : ℕ) (a : ℤ) :
    sumChoose m a - sumChoose m (a - 1) = if a < 0 then 0 else m.choose a.toNat := by
  by_cases ha : a < 0
  · simp [sumChoose, ha, show a - 1 < 0 by omega]
  · rcases eq_or_lt_of_le (not_lt.1 ha) with rfl | hpos
    · simp [sumChoose]
    · simp only [sumChoose, ha, show ¬ a - 1 < 0 by omega, ↓reduceIte,
        show a.toNat = (a - 1).toNat + 1 by omega, sum_range_succ, Nat.add_sub_cancel_left]

private def rmMinDimInt (a : ℤ) (N : ℕ) : ℕ :=
  if N = 0 then 0 else sumChoose (Nat.log 2 N) a + rmMinDimInt (a - 1) (N - 2 ^ Nat.log 2 N)
termination_by N
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero (by assumption)) (Nat.two_pow_pos _)

private theorem rmMinDimInt_zero_right (a : ℤ) : rmMinDimInt a 0 = 0 := by
  rw [rmMinDimInt, ite_eq_left rfl]

private theorem rmMinDimInt_neg {a : ℤ} (ha : a < 0) (N : ℕ) : rmMinDimInt a N = 0 := by
  fun_induction rmMinDimInt a N with
  | case1 _ => rfl
  | case2 _ _ _ ih => simp [sumChoose_neg _ ha, ih (by omega)]

private theorem rmMinDim_eq_int (a N : ℕ) : rmMinDim a N = rmMinDimInt (a : ℤ) N := by
  fun_induction rmMinDim a N with
  | case1 _ => exact (rmMinDimInt_zero_right _).symm
  | case2 n =>
    rw [rmMinDimInt]
    simp [sumChoose_zero, rmMinDimInt_neg (show (-1 : ℤ) < 0 by omega)]
  | case3 a' n ih =>
    rw [rmMinDimInt]
    simp only [Nat.succ_ne_zero n, ↓reduceIte, sumChoose_natCast,
      show ((a' + 1 : ℕ) : ℤ) - 1 = a' by omega, ih]

private theorem rmMinDimInt_two_pow (m : ℕ) (a : ℤ) : rmMinDimInt a (2 ^ m) = sumChoose m a := by
  rw [rmMinDimInt]
  simp [Nat.log_pow (by decide : 1 < 2), rmMinDimInt_zero_right]

private theorem rmMinDimInt_eq_add {N m : ℕ} (a : ℤ) (h1 : 2 ^ m ≤ N) (h2 : N < 2 ^ (m + 1)) :
    rmMinDimInt a N = sumChoose m a + rmMinDimInt (a - 1) (N - 2 ^ m) := by
  rw [rmMinDimInt]
  simp [Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos m) h1),
    (Nat.log_eq_iff (by omega)).2 ⟨h1, h2⟩]

private theorem rmMinDimInt_mono_left {a b : ℤ} (hab : a ≤ b) (N : ℕ) :
    rmMinDimInt a N ≤ rmMinDimInt b N := by
  fun_induction rmMinDimInt a N generalizing b with
  | case1 _ => simp [rmMinDimInt_zero_right]
  | case2 _ _ hN ih =>
    conv_rhs => rw [rmMinDimInt, ite_eq_right hN]
    exact Nat.add_le_add (sumChoose_mono_right _ hab) (ih (by omega))

/-- Shared dyadic decomposition of the discrete derivative `rmMinDimInt b N - rmMinDimInt (b - 1) N`
for `2 ^ m ≤ N < 2 ^ (m + 1)`. -/
private theorem rmMinDimInt_sub_pred_eq {N m : ℕ} (b : ℤ) (h1 : 2 ^ m ≤ N)
    (h2 : N < 2 ^ (m + 1)) :
    rmMinDimInt b N - rmMinDimInt (b - 1) N =
      (sumChoose m b - sumChoose m (b - 1)) +
        (rmMinDimInt (b - 1) (N - 2 ^ m) - rmMinDimInt (b - 2) (N - 2 ^ m)) := by
  rw [rmMinDimInt_eq_add b h1 h2, rmMinDimInt_eq_add (b - 1) h1 h2,
    show b - 1 - 1 = b - 2 by omega]
  have := sumChoose_mono_right m (show b - 1 ≤ b by omega)
  have := rmMinDimInt_mono_left (show b - 2 ≤ b - 1 by omega) (N - 2 ^ m)
  omega

private theorem rmMinDimInt_diff_le_choose (k : ℕ) (b : ℤ) {N : ℕ} (hN : N ≤ 2 ^ k) :
    rmMinDimInt b N - rmMinDimInt (b - 1) N ≤ if b < 0 then 0 else k.choose b.toNat := by
  induction k generalizing b N with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN with rfl | rfl
    · simp [rmMinDimInt_zero_right]
    · rw [show (1 : ℕ) = 2 ^ 0 from rfl, rmMinDimInt_two_pow, rmMinDimInt_two_pow,
        sumChoose_sub_pred]
  | succ k ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt
    · rw [rmMinDimInt_two_pow, rmMinDimInt_two_pow, sumChoose_sub_pred]
    · by_cases hhalf : N < 2 ^ k
      · refine (ih b hhalf.le).trans ?_
        split_ifs <;> simp [Nat.choose_le_succ]
      · rw [rmMinDimInt_sub_pred_eq b (not_lt.1 hhalf) hlt, sumChoose_sub_pred]
        have ihR := ih (b - 1)
          (Nat.sub_le_of_le_add (hlt.le.trans_eq (by ring : 2 ^ (k + 1) = 2 ^ k + 2 ^ k)))
        rw [show b - 1 - 1 = b - 2 by omega] at ihR
        by_cases hb : b ≤ 0
        · rw [rmMinDimInt_neg (by omega), rmMinDimInt_neg (by omega)]
          split_ifs <;> simp [show b.toNat = 0 by omega]
        · simp only [show ¬ b < 0 by omega, show ¬ b - 1 < 0 by omega, ↓reduceIte] at ihR ⊢
          rw [show b.toNat = (b - 1).toNat + 1 by omega, Nat.choose_succ_succ, Nat.succ_eq_add_one]
          omega

private theorem rmMinDimInt_diff_mono (b : ℤ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    rmMinDimInt b N₁ - rmMinDimInt (b - 1) N₁ ≤ rmMinDimInt b N₂ - rmMinDimInt (b - 1) N₂ := by
  fun_induction rmMinDimInt b N₂ generalizing N₁ with
  | case1 _ => simp [Nat.le_zero.1 hN, rmMinDimInt_zero_right]
  | case2 b N₂ h2 ih =>
    rcases eq_or_ne N₁ 0 with rfl | h1
    · simp [rmMinDimInt_zero_right]
    set m := Nat.log 2 N₂
    have h2_ge : 2 ^ m ≤ N₂ := Nat.pow_log_le_self 2 h2
    have h2_lt : N₂ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) N₂
    rw [rmMinDimInt_eq_add (b - 1) h2_ge h2_lt, show b - 1 - 1 = b - 2 by omega]
    have := sumChoose_mono_right m (show b - 1 ≤ b by omega)
    have := rmMinDimInt_mono_left (show b - 2 ≤ b - 1 by omega) (N₂ - 2 ^ m)
    by_cases h1_le : N₁ ≤ 2 ^ m
    · have := (rmMinDimInt_diff_le_choose m b h1_le).trans_eq (sumChoose_sub_pred m b).symm
      omega
    · rw [rmMinDimInt_sub_pred_eq b (not_le.1 h1_le).le (hN.trans_lt h2_lt)]
      have ihR := ih (Nat.sub_le_sub_right hN _)
      rw [show b - 1 - 1 = b - 2 by omega] at ihR
      omega

/-- Inductive step of the covering inequality
`sumChoose (k + 1) b + rmMinDimInt b (N₀ + N₁ - 2^{k+1}) ≤ rmMinDimInt b N₀ + rmMinDimInt b N₁`. -/
private theorem rmMinDimInt_cover_step {k : ℕ}
    (ihA : ∀ (a : ℤ) {N₀ N₁ : ℕ}, N₁ ≤ N₀ → N₀ ≤ 2 ^ k →
      rmMinDimInt a (N₀ + N₁) ≤ rmMinDimInt a N₀ + rmMinDimInt (a - 1) N₁)
    (ihB : ∀ (b : ℤ) {N₀ N₁ : ℕ}, N₀ ≤ 2 ^ k → N₁ ≤ 2 ^ k → 2 ^ k ≤ N₀ + N₁ →
      sumChoose k b + rmMinDimInt b (N₀ + N₁ - 2 ^ k) ≤ rmMinDimInt b N₀ + rmMinDimInt b N₁)
    (b : ℤ) {N₀ N₁ : ℕ} (hN10 : N₁ ≤ N₀) (hN0 : N₀ ≤ 2 ^ (k + 1)) (hsum : 2 ^ (k + 1) ≤ N₀ + N₁) :
    sumChoose (k + 1) b + rmMinDimInt b (N₀ + N₁ - 2 ^ (k + 1)) ≤
      rmMinDimInt b N₀ + rmMinDimInt b N₁ := by
  rcases eq_or_lt_of_le hN0 with rfl | hN0_lt
  · rw [rmMinDimInt_two_pow, Nat.add_sub_cancel_left]
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hN0_ge : 2 ^ k ≤ N₀ := by omega
  have hx : N₀ - 2 ^ k < 2 ^ k := by omega
  rw [rmMinDimInt_eq_add b hN0_ge hN0_lt, sumChoose_succ]
  by_cases hN1_ge : 2 ^ k ≤ N₁
  · rw [rmMinDimInt_eq_add b hN1_ge (lt_of_le_of_lt hN10 hN0_lt)]
    by_cases hxy : 2 ^ k ≤ (N₀ - 2 ^ k) + (N₁ - 2 ^ k)
    · rw [rmMinDimInt_eq_add b (m := k) (by omega) (by omega),
        show N₀ + N₁ - 2 ^ (k + 1) - 2 ^ k = (N₀ - 2 ^ k) + (N₁ - 2 ^ k) - 2 ^ k by omega]
      have := ihB (b - 1) hx.le (show N₁ - 2 ^ k ≤ 2 ^ k by omega) hxy
      omega
    · rw [show N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + (N₁ - 2 ^ k) by omega]
      have := ihA (b - 1) (show N₁ - 2 ^ k ≤ N₀ - 2 ^ k by omega) hx.le
      have := rmMinDimInt_mono_left (show b - 1 - 1 ≤ b - 1 by omega) (N₁ - 2 ^ k)
      have := (rmMinDimInt_diff_le_choose k b (N := (N₀ - 2 ^ k) + (N₁ - 2 ^ k))
        (by omega)).trans_eq (sumChoose_sub_pred k b).symm
      have := sumChoose_mono_right k (show b - 1 ≤ b by omega)
      have := rmMinDimInt_mono_left (show b - 1 ≤ b by omega) ((N₀ - 2 ^ k) + (N₁ - 2 ^ k))
      omega
  · rw [show N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + N₁ - 2 ^ k by omega]
    have hB := ihB (b - 1) hx.le (show N₁ ≤ 2 ^ k by omega) (by omega)
    have := rmMinDimInt_diff_mono b (show (N₀ - 2 ^ k) + N₁ - 2 ^ k ≤ N₁ by omega)
    have := rmMinDimInt_mono_left (show b - 1 ≤ b by omega) ((N₀ - 2 ^ k) + N₁ - 2 ^ k)
    have := rmMinDimInt_mono_left (show b - 1 ≤ b by omega) N₁
    omega

/-- Inductive step of the union–intersection inequality
`rmMinDimInt a (N₀ + N₁) ≤ rmMinDimInt a N₀ + rmMinDimInt (a - 1) N₁` for `N₁ ≤ N₀ ≤ 2^{k+1}`. -/
private theorem rmMinDimInt_pair_step {k : ℕ}
    (ihA : ∀ (a : ℤ) {N₀ N₁ : ℕ}, N₁ ≤ N₀ → N₀ ≤ 2 ^ k →
      rmMinDimInt a (N₀ + N₁) ≤ rmMinDimInt a N₀ + rmMinDimInt (a - 1) N₁)
    (ihB : ∀ (b : ℤ) {N₀ N₁ : ℕ}, N₀ ≤ 2 ^ k → N₁ ≤ 2 ^ k → 2 ^ k ≤ N₀ + N₁ →
      sumChoose k b + rmMinDimInt b (N₀ + N₁ - 2 ^ k) ≤ rmMinDimInt b N₀ + rmMinDimInt b N₁)
    (a : ℤ) {N₀ N₁ : ℕ} (hN10 : N₁ ≤ N₀) (hN0 : N₀ ≤ 2 ^ (k + 1)) :
    rmMinDimInt a (N₀ + N₁) ≤ rmMinDimInt a N₀ + rmMinDimInt (a - 1) N₁ := by
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have h2k2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  rcases eq_or_lt_of_le (Nat.zero_le N₁) with rfl | hN1_pos
  · simp [rmMinDimInt_zero_right]
  rcases eq_or_lt_of_le hN0 with rfl | hN0_lt
  · rcases eq_or_lt_of_le hN10 with rfl | hN1_lt
    · rw [← h2k2, rmMinDimInt_two_pow, rmMinDimInt_two_pow, rmMinDimInt_two_pow, sumChoose_succ]
    · rw [rmMinDimInt_two_pow, rmMinDimInt_eq_add a (m := k + 1) (by omega) (by omega),
        Nat.add_sub_cancel_left]
  by_cases hN0_half : N₀ < 2 ^ k
  · exact ihA a hN10 hN0_half.le
  rw [rmMinDimInt_eq_add a (by omega) hN0_lt]
  by_cases hN1_half : 2 ^ k ≤ N₁
  · rw [rmMinDimInt_eq_add a (m := k + 1) (by omega) (by omega),
      rmMinDimInt_eq_add (a - 1) hN1_half (lt_of_le_of_lt hN10 hN0_lt),
      show N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + (N₁ - 2 ^ k) by omega, sumChoose_succ]
    have := ihA (a - 1) (N₀ := N₀ - 2 ^ k) (N₁ := N₁ - 2 ^ k) (by omega) (by omega)
    omega
  · by_cases hsmall : (N₀ - 2 ^ k) + N₁ < 2 ^ k
    · rw [rmMinDimInt_eq_add a (m := k) (by omega) (by omega),
        show N₀ + N₁ - 2 ^ k = (N₀ - 2 ^ k) + N₁ by omega]
      rcases le_total N₁ (N₀ - 2 ^ k) with hle | hle
      · have := ihA (a - 1) hle (by omega)
        have := rmMinDimInt_mono_left (show a - 1 - 1 ≤ a - 1 by omega) N₁
        omega
      · rw [add_comm (N₀ - 2 ^ k) N₁]
        have := ihA (a - 1) hle (by omega)
        have := rmMinDimInt_mono_left (show a - 1 - 1 ≤ a - 1 by omega) (N₀ - 2 ^ k)
        omega
    · rw [rmMinDimInt_eq_add a (m := k + 1) (by omega) (by omega),
        show N₀ + N₁ - 2 ^ (k + 1) = (N₀ - 2 ^ k) + N₁ - 2 ^ k by omega, sumChoose_succ]
      have := ihB (a - 1) (N₀ := N₀ - 2 ^ k) (N₁ := N₁) (by omega) (by omega) (by omega)
      omega

private theorem rmMinDimInt_pair_and_cover (k : ℕ) :
    (∀ (a : ℤ) {N₀ N₁ : ℕ}, N₁ ≤ N₀ → N₀ ≤ 2 ^ k →
      rmMinDimInt a (N₀ + N₁) ≤ rmMinDimInt a N₀ + rmMinDimInt (a - 1) N₁) ∧
    (∀ (b : ℤ) {N₀ N₁ : ℕ}, N₀ ≤ 2 ^ k → N₁ ≤ 2 ^ k → 2 ^ k ≤ N₀ + N₁ →
      sumChoose k b + rmMinDimInt b (N₀ + N₁ - 2 ^ k) ≤ rmMinDimInt b N₀ + rmMinDimInt b N₁) := by
  induction k with
  | zero =>
    have h1 (c : ℤ) : rmMinDimInt c 1 = sumChoose 0 c := rmMinDimInt_two_pow 0 c
    refine ⟨fun a {N₀ N₁} h10 h0 => ?_, fun b {N₀ N₁} hN0 hN1 hs => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h10.trans h0) with rfl | rfl
      · simp [rmMinDimInt_zero_right]
      · omega
      · simp [rmMinDimInt_zero_right]
      · rw [show (1 + 1 : ℕ) = 2 ^ 1 from rfl, rmMinDimInt_two_pow, h1, h1, sumChoose_succ]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN0 with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN1 with rfl | rfl <;>
        simp [rmMinDimInt_zero_right, h1] at hs ⊢
  | succ k ih =>
    refine ⟨rmMinDimInt_pair_step ih.left ih.right, fun b {N₀ N₁} h0 h1 hs => ?_⟩
    rcases le_total N₁ N₀ with hle | hle
    · exact rmMinDimInt_cover_step ih.left ih.right b hle h0 hs
    · rw [add_comm N₀ N₁, add_comm (rmMinDimInt b N₀)]
      exact rmMinDimInt_cover_step ih.left ih.right b hle h1 (add_comm N₀ N₁ ▸ hs)

private theorem sumChoose_le_rmMinDim {m N : ℕ} (hN : 2 ^ m ≤ N) (a : ℕ) :
    ∑ i ∈ range (a + 1), m.choose i ≤ rmMinDim a N := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos m) hN)
  have hm : m ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by omega) hN0).mpr hN
  rw [rmMinDim_eq_int, rmMinDimInt, ← sumChoose_natCast]
  simp only [hN0, ↓reduceIte]
  exact (sumChoose_mono_left hm a).trans (Nat.le_add_right _ _)

/-! ### 4. Exact Restricted Dimension of `lowDegree K ι a` and Independent Evaluation Points -/

/-- Linear restriction map evaluating polynomials in `lowDegree K ι a` on a finite subset
`S : Finset (ι → Bool)`. -/
@[expose] def lowDegreeRestrict (K : Type*) [CommRing K] {ι : Type*}
    (S : Finset (ι → Bool)) (a : ℕ) : lowDegree K ι a →ₗ[K] (S → K) where
  toFun p x := p.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def reindexBoolEmb {ι κ : Type*} (e : ι ≃ κ) : (ι → Bool) ↪ (κ → Bool) :=
  (Equiv.arrowCongr e (Equiv.refl Bool)).toEmbedding

private theorem finrank_lowDegreeRestrict_congr {K ι κ : Type*} [Field K]
    (e : ι ≃ κ) (a : ℕ) (S : Finset (ι → Bool)) :
    finrank K (LinearMap.range (lowDegreeRestrict K S a)) =
      finrank K (LinearMap.range (lowDegreeRestrict K (S.map (reindexBoolEmb e)) a)) := by
  let eBool : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let codEqv : (S → K) ≃ₗ[K] (S.map (reindexBoolEmb e) → K) :=
    LinearEquiv.funCongrLeft K K
      (Equiv.subtypeEquiv eBool.symm fun y => mem_map_equiv (f := eBool))
  have hrange : LinearMap.range (lowDegreeRestrict K (S.map (reindexBoolEmb e)) a) =
      (LinearMap.range (lowDegreeRestrict K S a)).map codEqv.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    refine ⟨fun ⟨q, hq⟩ => ⟨_, ⟨⟨fun x => q.val (x ∘ e.symm),
      comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (e.symm i)) q.property⟩, rfl⟩,
      hq ▸ funext fun z => congrArg q.val (funext fun k => by simp [eBool])⟩,
      fun ⟨_, ⟨p, rfl⟩, hy⟩ => ⟨⟨fun z => p.val (z ∘ e),
        comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (e i)) p.property⟩, hy ▸ rfl⟩⟩
  rw [hrange]
  exact (LinearEquiv.finrank_map_eq codEqv _).symm

private theorem one_le_finrank_lowDegreeRestrict {K ι : Type*} [Field K]
    {S : Finset (ι → Bool)} (hS : S.Nonempty) (a : ℕ) :
    1 ≤ finrank K (LinearMap.range (lowDegreeRestrict K S a)) := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hone : lowDegreeRestrict K S a ⟨1, one_mem_lowDegree a⟩ = 0 :=
    Submodule.mem_bot (R := K).1
      (Submodule.finrank_eq_zero.1 h0 ▸ LinearMap.mem_range_self _ _)
  exact one_ne_zero (α := K) (congrFun hone ⟨hS.choose, hS.choose_spec⟩)

private def finConsEmb {s : ℕ} (b : Bool) : (Fin s → Bool) ↪ (Fin (s + 1) → Bool) where
  toFun x := Fin.cons b x
  inj' x y h := funext fun j => by simpa only [Fin.cons_succ] using congrFun h j.succ

@[simp]
private theorem finConsEmb_apply {s : ℕ} (b : Bool) (x : Fin s → Bool) :
    finConsEmb b x = Fin.cons b x := rfl

private theorem disjoint_map_finConsEmb {s : ℕ} (A B : Finset (Fin s → Bool)) :
    Disjoint (A.map (finConsEmb false)) (B.map (finConsEmb true)) :=
  disjoint_left.2 fun _ h0 h1 => by
    obtain ⟨_, _, rfl⟩ := mem_map.1 h0
    obtain ⟨_, _, h⟩ := mem_map.1 h1
    exact Bool.false_ne_true (by simpa using congrFun h 0)

private def sliceFinset {s : ℕ} (S : Finset (Fin (s + 1) → Bool)) (b : Bool) :
    Finset (Fin s → Bool) :=
  univ.filter fun x' => Fin.cons b x' ∈ S

private theorem card_eq_add_card_sliceFinset {s : ℕ} (S : Finset (Fin (s + 1) → Bool)) :
    #S = #(sliceFinset S false) + #(sliceFinset S true) := by
  have heq : S = (sliceFinset S false).map (finConsEmb false) ∪
      (sliceFinset S true).map (finConsEmb true) := by
    ext x
    simp only [mem_union, mem_map, sliceFinset, mem_filter, mem_univ, true_and, finConsEmb_apply]
    refine ⟨fun hx => ?_, by rintro (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) <;> exact h⟩
    cases h0 : x 0
    · exact Or.inl ⟨Fin.tail x, by rwa [← h0, Fin.cons_self_tail], by rw [← h0, Fin.cons_self_tail]⟩
    · exact Or.inr ⟨Fin.tail x, by rwa [← h0, Fin.cons_self_tail], by rw [← h0, Fin.cons_self_tail]⟩
  conv_lhs => rw [heq]
  rw [card_union_of_disjoint (disjoint_map_finConsEmb _ _), card_map, card_map]

/-- Coordinate-`0` difference map from restricted polynomials on `S` to functions on `S₀ ∩ S₁`. -/
private def sliceDiffMap (K : Type*) [CommRing K] {s : ℕ} (a : ℕ)
    (S : Finset (Fin (s + 1) → Bool)) :
    LinearMap.range (lowDegreeRestrict K S (a + 1)) →ₗ[K]
      (↥(sliceFinset S false ∩ sliceFinset S true) → K) where
  toFun y x' :=
    y.val ⟨Fin.cons true x'.val, (mem_filter.mp (mem_inter.mp x'.property).right).right⟩ -
      y.val ⟨Fin.cons false x'.val, (mem_filter.mp (mem_inter.mp x'.property).left).right⟩
  map_add' _ _ := funext fun _ => by
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' _ _ := funext fun _ => by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Projection of `ker (sliceDiffMap K a S)` onto `S₀ ∪ S₁`. -/
private def sliceKerProjMap (K : Type*) [CommRing K] {s : ℕ} (a : ℕ)
    (S : Finset (Fin (s + 1) → Bool)) :
    LinearMap.ker (sliceDiffMap K a S) →ₗ[K]
      (↥(sliceFinset S false ∪ sliceFinset S true) → K) where
  toFun y x' :=
    if h0 : Fin.cons false x'.val ∈ S then y.val.val ⟨Fin.cons false x'.val, h0⟩
    else if h1 : Fin.cons true x'.val ∈ S then y.val.val ⟨Fin.cons true x'.val, h1⟩
    else 0
  map_add' _ _ := funext fun x' => by
    by_cases h0 : Fin.cons false x'.val ∈ S <;>
      by_cases h1 : Fin.cons true x'.val ∈ S <;> simp [h0, h1]
  map_smul' _ _ := funext fun x' => by
    by_cases h0 : Fin.cons false x'.val ∈ S <;>
      by_cases h1 : Fin.cons true x'.val ∈ S <;> simp [h0, h1]

/-- Inductive dimension step along coordinate `0`: the restricted dimension of degree `a + 1` on
`S` is at least the sum of the degree-`(a + 1)` restricted dimension on `S₀ ∪ S₁` and the
degree-`a` restricted dimension on `S₀ ∩ S₁`. -/
private theorem finrank_lowDegreeRestrict_fin_succ_ge {K : Type*} [Field K] {s a : ℕ}
    (S : Finset (Fin (s + 1) → Bool)) :
    finrank K (LinearMap.range (lowDegreeRestrict K (sliceFinset S false ∪ sliceFinset S true)
        (a + 1))) +
      finrank K (LinearMap.range (lowDegreeRestrict K (sliceFinset S false ∩ sliceFinset S true)
        a)) ≤
      finrank K (LinearMap.range (lowDegreeRestrict K S (a + 1))) := by
  have hdiff : LinearMap.range (lowDegreeRestrict K (sliceFinset S false ∩ sliceFinset S true) a) ≤
      LinearMap.range (sliceDiffMap K a S) := by
    rintro _ ⟨⟨f₁, hf₁⟩, rfl⟩
    refine ⟨⟨lowDegreeRestrict K S (a + 1) ⟨_, add_comm 1 a ▸ mul_mem_lowDegree
      (bitVal_mem_lowDegree 0)
      (comp_mem_lowDegree (fun i : Fin s => bitVal_mem_lowDegree i.succ) hf₁)⟩,
      LinearMap.mem_range_self _ _⟩, funext fun x' => ?_⟩
    change bitVal K true * f₁ x'.val - bitVal K false * f₁ x'.val = f₁ x'.val
    simp [bitVal]
  have hproj :
      LinearMap.range (lowDegreeRestrict K (sliceFinset S false ∪ sliceFinset S true) (a + 1)) ≤
        LinearMap.range (sliceKerProjMap K a S) := by
    rintro _ ⟨⟨f₀, hf₀⟩, rfl⟩
    have hp : (fun x : Fin (s + 1) → Bool => f₀ (Fin.tail x)) ∈
        lowDegree K (Fin (s + 1)) (a + 1) :=
      comp_mem_lowDegree (fun i : Fin s => bitVal_mem_lowDegree i.succ) hf₀
    refine ⟨⟨⟨lowDegreeRestrict K S (a + 1) ⟨_, hp⟩, LinearMap.mem_range_self _ _⟩,
      LinearMap.mem_ker.2 <| funext fun x' => sub_self (f₀ x'.val)⟩, funext fun x' => ?_⟩
    change (if h0 : Fin.cons false x'.val ∈ S then f₀ x'.val
      else if h1 : Fin.cons true x'.val ∈ S then f₀ x'.val else 0) = f₀ x'.val
    split_ifs with h0 h1
    · rfl
    · rfl
    · exact absurd x'.property (by simp [sliceFinset, h0, h1])
  exact (Nat.add_le_add ((Submodule.finrank_mono hproj).trans
    (LinearMap.finrank_range_le _)) (Submodule.finrank_mono hdiff)).trans_eq
    ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker (sliceDiffMap K a S)))

private theorem rmMinDim_one (a : ℕ) : rmMinDim a 1 = 1 := by
  rw [rmMinDim_eq_int]
  simpa [sumChoose_natCast, sum_range_succ'] using rmMinDimInt_two_pow 0 a

private theorem rmMinDim_le_finrank_fin {K : Type*} [Field K] (s a : ℕ)
    (S : Finset (Fin s → Bool)) :
    rmMinDim a #S ≤ finrank K (LinearMap.range (lowDegreeRestrict K S a)) := by
  induction s generalizing a with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · rw [le_antisymm ((card_le_univ S).trans_eq (by simp)) (card_pos.2 hS), rmMinDim_one]
      exact one_le_finrank_lowDegreeRestrict hS a
  | succ s ih =>
    cases a with
    | zero =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hS).ne'
        rw [hn, rmMinDim]
        exact one_le_finrank_lowDegreeRestrict hS 0
    | succ a =>
      let S₀ := sliceFinset S false
      let S₁ := sliceFinset S true
      have hcard : #(S₀ ∪ S₁) + #(S₀ ∩ S₁) = #S := by
        rw [card_union_add_card_inter, card_eq_add_card_sliceFinset]
      have hrm : rmMinDim (a + 1) #S ≤ rmMinDim (a + 1) #(S₀ ∪ S₁) + rmMinDim a #(S₀ ∩ S₁) := by
        simp only [rmMinDim_eq_int, ← hcard]
        simpa [Nat.cast_add, add_sub_cancel_right] using
          (rmMinDimInt_pair_and_cover s).1 ((a + 1 : ℕ) : ℤ)
            (card_le_card (inter_subset_left.trans subset_union_left))
            (by simpa [Fintype.card_bool] using card_le_univ (S₀ ∪ S₁))
      exact hrm.trans ((Nat.add_le_add (ih (a + 1) (S₀ ∪ S₁)) (ih a (S₀ ∩ S₁))).trans
        (finrank_lowDegreeRestrict_fin_succ_ge S))

/-- Any finite subset `S : Finset (ι → Bool)` is separated by a finite coordinate set `I`. -/
private theorem exists_finset_sep_coords {ι : Type*} (S : Finset (ι → Bool)) :
    ∃ I : Finset ι, Set.InjOn (fun (x : ι → Bool) (i : I) => x i.val) S := by
  classical
  refine ⟨(S ×ˢ S).biUnion fun p => if h : p.1 = p.2 then ∅ else {(Function.ne_iff.1 h).choose},
    fun x hx y hy hxy => by_contra fun hne => ?_⟩
  have hmem : (Function.ne_iff.1 hne).choose ∈
      (S ×ˢ S).biUnion fun p => if h : p.1 = p.2 then ∅ else {(Function.ne_iff.1 h).choose} :=
    mem_biUnion.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, by simp [hne]⟩
  exact (Function.ne_iff.1 hne).choose_spec (congrFun hxy ⟨_, hmem⟩)

/-- **Restricted Reed–Muller dimension lower bound**: for any field `K`, any coordinate type `ι`,
any degree `a : ℕ`, and any finite subset `S : Finset (ι → Bool)`, the restriction of
`lowDegree K ι a` to `S` has `K`-dimension at least `rmMinDim a #S`. Over `𝔽₂`, this is dual via
[Wei1991, Theorem 3] to Wei's exact generalized Hamming weight hierarchy for binary Reed–Muller
codes [Wei1991, Section V, Theorem 8] (first-order case [Wei1991, Theorem 5]), with dyadic case
`#S = 2 ^ m` giving [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 4]; here the coordinate-slice
proof establishes it directly over arbitrary fields `K` and coordinate types `ι`. -/
theorem rmMinDim_le_finrank_lowDegreeRestrict {K ι : Type*} [Field K]
    (a : ℕ) (S : Finset (ι → Bool)) :
    rmMinDim a #S ≤ finrank K (LinearMap.range (lowDegreeRestrict K S a)) := by
  classical
  obtain ⟨I, hI⟩ := exists_finset_sep_coords S
  let π : (ι → Bool) → (I → Bool) := fun x i => x i.val
  let S' : Finset (I → Bool) := S.image π
  have hfin : rmMinDim a #S' ≤ finrank K (LinearMap.range (lowDegreeRestrict K S' a)) := by
    let e := Fintype.equivFin I
    rw [finrank_lowDegreeRestrict_congr e a S', ← card_map (reindexBoolEmb e)]
    exact rmMinDim_le_finrank_fin (Fintype.card I) a (S'.map (reindexBoolEmb e))
  let pull : (S' → K) →ₗ[K] (S → K) :=
    { toFun g x := g ⟨π x.val, mem_image_of_mem π x.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hpull_inj : Function.Injective pull := fun g₁ g₂ hg => funext fun y => by
    obtain ⟨x, hx, hxy⟩ := mem_image.1 y.property
    have hy : (⟨π x, mem_image_of_mem π hx⟩ : S') = y := Subtype.ext hxy
    simpa only [pull, LinearMap.coe_mk, AddHom.coe_mk, hy] using congrFun hg ⟨x, hx⟩
  have hsub : (LinearMap.range (lowDegreeRestrict K S' a)).map pull ≤
      LinearMap.range (lowDegreeRestrict K S a) := by
    rintro _ ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
    exact ⟨⟨fun x => p (π x), comp_mem_lowDegree (fun i => bitVal_mem_lowDegree i.val) hp⟩, rfl⟩
  rw [← card_image_of_injOn hI]
  exact hfin.trans ((Submodule.equivMapOfInjective pull hpull_inj _).finrank_eq.trans_le
    (Submodule.finrank_mono hsub))

/-- Coordinate-`0` decomposition of `lowDegree K (Fin (s + 1)) (a + 1)`: every polynomial decomposes
as `f₀ (Fin.tail x) + bitVal K (x 0) * f₁ (Fin.tail x)` with `deg f₀ ≤ a + 1` and `deg f₁ ≤ a`. -/
private theorem mem_lowDegree_fin_succ_decomp {K : Type*} [CommRing K] {s a : ℕ}
    {p : (Fin (s + 1) → Bool) → K} (hp : p ∈ lowDegree K (Fin (s + 1)) (a + 1)) :
    ∃ f₀ ∈ lowDegree K (Fin s) (a + 1), ∃ f₁ ∈ lowDegree K (Fin s) a,
      ∀ x : Fin (s + 1) → Bool, p x = f₀ (Fin.tail x) + bitVal K (x 0) * f₁ (Fin.tail x) := by
  rw [lowDegree] at hp
  induction hp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨T, hT, rfl⟩ := hu
    let T' : Finset (Fin s) := univ.filter fun j => j.succ ∈ T
    have hmap : T'.map ⟨Fin.succ, Fin.succ_injective s⟩ = T.erase 0 := by
      ext i
      exact Fin.cases (by simp) (fun j => by simp [T']) i
    have hcard_eq : #T' = #(T.erase 0) := by rw [← hmap, card_map]
    by_cases h0 : (0 : Fin (s + 1)) ∈ T
    · refine ⟨0, Submodule.zero_mem _, monomial K T',
        monomial_mem_lowDegree ((hcard_eq.trans (card_erase_of_mem h0)).trans_le
          (Nat.sub_le_of_le_add hT)), fun x => ?_⟩
      rw [Pi.zero_apply, zero_add, monomial, ← mul_prod_erase T _ h0, ← hmap, prod_map]
      rfl
    · refine ⟨monomial K T', monomial_mem_lowDegree
        ((hcard_eq.trans (congrArg card (erase_eq_of_notMem h0))).trans_le hT),
        0, Submodule.zero_mem _, fun x => ?_⟩
      rw [Pi.zero_apply, mul_zero, add_zero, monomial, ← erase_eq_of_notMem h0, ← hmap, prod_map]
      rfl
  | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, fun _ => by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨f₀, hf₀, f₁, hf₁, h₁⟩ := ih₁
    obtain ⟨g₀, hg₀, g₁, hg₁, h₂⟩ := ih₂
    exact ⟨f₀ + g₀, Submodule.add_mem _ hf₀ hg₀, f₁ + g₁, Submodule.add_mem _ hf₁ hg₁, fun x => by
      simp only [Pi.add_apply, h₁ x, h₂ x]
      ring⟩
  | smul c _ _ ih =>
    obtain ⟨f₀, hf₀, f₁, hf₁, h⟩ := ih
    exact ⟨c • f₀, Submodule.smul_mem _ c hf₀, c • f₁, Submodule.smul_mem _ c hf₁, fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, h x]
      ring⟩

/-- Recursive upper bound for the extremal subset `({false} × S₀) ∪ ({true} × S₁)` where `S₀ = univ`
and `S₁` achieves `rmMinDim a (N - 2 ^ s)`. -/
private theorem finrank_lowDegreeRestrict_cons_union_le (K : Type*) [Field K] {s a : ℕ}
    (S₁ : Finset (Fin s → Bool)) :
    finrank K (LinearMap.range (lowDegreeRestrict K
      (univ.map (finConsEmb false) ∪ S₁.map (finConsEmb true)) (a + 1))) ≤
      (∑ i ∈ range (a + 2), s.choose i) +
        finrank K (LinearMap.range (lowDegreeRestrict K S₁ a)) := by
  classical
  let U : Finset (Fin (s + 1) → Bool) := univ.map (finConsEmb false) ∪ S₁.map (finConsEmb true)
  let glue : lowDegree K (Fin s) (a + 1) × LinearMap.range (lowDegreeRestrict K S₁ a) →ₗ[K]
      (U → K) :=
    { toFun q u := q.fst.val (Fin.tail u.val) +
        if hu : u.val 0 = true then
          q.snd.val ⟨Fin.tail u.val, by
            rcases mem_union.1 u.property with h0 | h1
            · obtain ⟨_, _, hx'⟩ := mem_map.1 h0
              simp [← hx'] at hu
            · obtain ⟨_, hx', hx'eq⟩ := mem_map.1 h1
              simpa [← hx'eq] using hx'⟩
        else 0
      map_add' _ _ := funext fun u => by
        by_cases hu : u.val 0 = true
        · simp only [Prod.fst_add, Submodule.coe_add, Pi.add_apply, Prod.snd_add, hu, ↓reduceDIte]
          ring
        · simp [hu]
      map_smul' _ _ := funext fun u => by
        by_cases hu : u.val 0 = true <;> simp [hu, mul_add] }
  have hle : LinearMap.range (lowDegreeRestrict K U (a + 1)) ≤ LinearMap.range glue := by
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨f₀, hf₀, f₁, hf₁, hdecomp⟩ := mem_lowDegree_fin_succ_decomp hp
    refine ⟨(⟨f₀, hf₀⟩, ⟨lowDegreeRestrict K S₁ a ⟨f₁, hf₁⟩, LinearMap.mem_range_self _ _⟩),
      funext fun u => ?_⟩
    change f₀ (Fin.tail u.val) + (if u.val 0 = true then f₁ (Fin.tail u.val) else 0) = p u.val
    rw [hdecomp u.val]
    cases u.val 0 <;> simp [bitVal]
  refine ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le glue)).trans_eq ?_
  rw [Module.finrank_prod, finrank_lowDegree, card_filter_card_le_eq_sum_choose, Fintype.card_fin]

private theorem finrank_lowDegreeRestrict_cons_false_le (K : Type*) [Field K] {s a : ℕ}
    (S₀ : Finset (Fin s → Bool)) :
    finrank K (LinearMap.range (lowDegreeRestrict K (S₀.map (finConsEmb false)) a)) ≤
      finrank K (LinearMap.range (lowDegreeRestrict K S₀ a)) := by
  let emb0 := finConsEmb (s := s) false
  let pull : (S₀ → K) →ₗ[K] (S₀.map emb0 → K) :=
    { toFun g u := g ⟨Fin.tail u.val, by
        obtain ⟨_, hx', hx'eq⟩ := mem_map.1 u.property
        simpa [← hx'eq, emb0] using hx'⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hsub : LinearMap.range (lowDegreeRestrict K (S₀.map emb0) a) ≤
      (LinearMap.range (lowDegreeRestrict K S₀ a)).map pull := by
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    have hp0 : (fun x' : Fin s → Bool => p (Fin.cons false x')) ∈ lowDegree K (Fin s) a :=
      comp_mem_lowDegree (Fin.cases (const_mem_lowDegree 1 0) bitVal_mem_lowDegree) hp
    refine ⟨lowDegreeRestrict K S₀ a ⟨_, hp0⟩,
      LinearMap.mem_range_self _ _, funext fun u => ?_⟩
    obtain ⟨_, _, hx'eq⟩ := mem_map.1 u.property
    change p (Fin.cons false (Fin.tail u.val)) = p u.val
    simp [← hx'eq, emb0]
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le pull _)

private theorem card_cons_union {s : ℕ} (S₁ : Finset (Fin s → Bool)) :
    #(univ.map (finConsEmb false) ∪ S₁.map (finConsEmb true)) = 2 ^ s + #S₁ := by
  rw [card_union_of_disjoint (disjoint_map_finConsEmb _ _), card_map, card_map, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem exists_finset_finrank_fin_eq (K : Type*) [Field K] (s a : ℕ) {N : ℕ}
    (hN : N ≤ 2 ^ s) :
    ∃ S : Finset (Fin s → Bool),
      #S = N ∧ finrank K (LinearMap.range (lowDegreeRestrict K S a)) = rmMinDim a N := by
  induction s generalizing a N with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN with rfl | rfl
    · exact ⟨∅, card_empty, by simp [Submodule.eq_bot_of_subsingleton]⟩
    · refine ⟨univ, by simp, le_antisymm ?_ (rmMinDim_le_finrank_fin 0 a univ)⟩
      rw [rmMinDim_one]
      exact (Submodule.finrank_le _).trans (by simp [Module.finrank_fintype_fun_eq_card])
  | succ s ih =>
    by_cases hhalf : N ≤ 2 ^ s
    · obtain ⟨S₀, hcard, hrank⟩ := ih a hhalf
      have hge := rmMinDim_le_finrank_fin (K := K) (s + 1) a (S₀.map (finConsEmb false))
      rw [card_map, hcard] at hge
      exact ⟨S₀.map (finConsEmb false), (card_map _).trans hcard,
        le_antisymm ((finrank_lowDegreeRestrict_cons_false_le K S₀).trans_eq hrank) hge⟩
    · have hgt : 2 ^ s < N := Nat.lt_of_not_le hhalf
      have hrem : N - 2 ^ s ≤ 2 ^ s := Nat.sub_le_of_le_add (hN.trans_eq (by ring))
      have hcardU (S₁ : Finset (Fin s → Bool)) (hc : #S₁ = N - 2 ^ s) :
          #(univ.map (finConsEmb false) ∪ S₁.map (finConsEmb true)) = N := by
        rw [card_cons_union, hc, Nat.add_sub_of_le hgt.le]
      cases a with
      | zero =>
        obtain ⟨S₁, hc, _⟩ := ih 0 hrem
        refine ⟨_, hcardU S₁ hc,
          le_antisymm ?_ (hcardU S₁ hc ▸ rmMinDim_le_finrank_fin (s + 1) 0 _)⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
        exact (LinearMap.finrank_range_le _).trans_eq (by
          simp [finrank_lowDegree, filter_eq'])
      | succ a =>
        obtain ⟨S₁, hc, hrank₁⟩ := ih a hrem
        have hrm : rmMinDim (a + 1) N =
            (∑ i ∈ range (a + 2), s.choose i) + rmMinDim a (N - 2 ^ s) := by
          rw [rmMinDim_eq_int, rmMinDim_eq_int]
          rcases eq_or_lt_of_le hN with rfl | hlt
          · rw [rmMinDimInt_two_pow, sumChoose_succ, sumChoose_natCast,
              Nat.sub_eq_of_eq_add (by ring : 2 ^ (s + 1) = 2 ^ s + 2 ^ s),
              rmMinDimInt_two_pow, show ((a + 1 : ℕ) : ℤ) - 1 = a by omega]
          · rw [rmMinDimInt_eq_add _ hgt.le hlt, sumChoose_natCast,
              show ((a + 1 : ℕ) : ℤ) - 1 = a by omega]
        exact ⟨_, hcardU S₁ hc, le_antisymm
          ((finrank_lowDegreeRestrict_cons_union_le K S₁).trans_eq (by rw [hrm, hrank₁]))
          (hcardU S₁ hc ▸ rmMinDim_le_finrank_fin (s + 1) (a + 1) _)⟩

/-- **Sharpness of the restricted Reed–Muller dimension bound**: for any field `K`, any finite
coordinate type `ι`, any degree `a : ℕ`, and any `N ≤ 2 ^ |ι|`, there exists a subset
`S : Finset (ι → Bool)` of cardinality `N` on which `lowDegree K ι a` restricts to a subspace of
`K`-dimension exactly `rmMinDim a N`. Dual over `𝔽₂` via [Wei1991, Theorem 3] to the tightness of
Wei's binary Reed–Muller weight hierarchy [Wei1991, Section V, Theorem 8] (first-order case
[Wei1991, Theorem 5]), generalized here to arbitrary fields `K` via lexicographic initial
segments. -/
theorem exists_finset_finrank_lowDegreeRestrict_eq (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (a : ℕ) {N : ℕ} (hN : N ≤ 2 ^ Fintype.card ι) :
    ∃ S : Finset (ι → Bool),
      #S = N ∧ finrank K (LinearMap.range (lowDegreeRestrict K S a)) = rmMinDim a N := by
  obtain ⟨S₀, hcard, hrank⟩ := exists_finset_finrank_fin_eq K (Fintype.card ι) a hN
  let e := (Fintype.equivFin ι).symm
  refine ⟨S₀.map (reindexBoolEmb e), (card_map _).trans hcard, ?_⟩
  rw [← hrank, finrank_lowDegreeRestrict_congr e a S₀]

/-- Degree-`≤ a` multilinear monomial evaluation vector of a point `x : ι → Bool` over `K`. -/
@[expose] def evalMonoVec (K : Type*) [CommRing K] {ι : Type*} (a : ℕ) (x : ι → Bool) :
    {T : Finset ι // #T ≤ a} → K :=
  fun T => monomial K T.val x

/-- Range of the evaluation matrix `M x T = monomial K T x` agrees with `lowDegreeRestrict`, and
its transpose range agrees with the span of `{evalMonoVec K a x | x ∈ S}`. -/
private theorem sumChoose_le_finrank_span_evalMonoVec (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (a m : ℕ) (S : Finset (ι → Bool)) (hS : 2 ^ m ≤ #S) :
    ∑ i ∈ range (a + 1), m.choose i ≤
      finrank K (Submodule.span K (Set.range fun x : S => evalMonoVec K a x.val)) := by
  classical
  cases nonempty_fintype ι
  let M : Matrix S {T : Finset ι // #T ≤ a} K := Matrix.of fun x T => monomial K T.val x.val
  let res : ((ι → Bool) → K) →ₗ[K] (S → K) :=
    { toFun p x := p x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hcol : LinearMap.range M.mulVecLin = LinearMap.range (lowDegreeRestrict K S a) := by
    rw [Matrix.range_mulVecLin, show LinearMap.range (lowDegreeRestrict K S a) =
        (lowDegree K ι a).map res from by
          ext
          simp [lowDegreeRestrict, res],
      lowDegree, Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨T, hT, hy⟩ => ⟨_, ⟨T, hT, rfl⟩, hy⟩, fun ⟨_, ⟨T, hT, rfl⟩, hy⟩ => ⟨T, hT, hy⟩⟩
  have htr : finrank K (LinearMap.range M.mulVecLin) =
      finrank K (Submodule.span K (Set.range fun x : S => evalMonoVec K a x.val)) := by
    rw [Matrix.range_mulVecLin]
    exact (Matrix.rank_transpose M).symm
  rw [← htr, hcol]
  exact (sumChoose_le_rmMinDim hS a).trans (rmMinDim_le_finrank_lowDegreeRestrict a S)

private theorem exists_linearIndependent_evalMonoVec_finite (K : Type*) [Field K] {ι : Type*}
    [Finite ι] (a m : ℕ) (S : Finset (ι → Bool)) (hS : 2 ^ m ≤ #S) :
    ∃ xs : Fin (∑ i ∈ range (a + 1), m.choose i) → ι → Bool,
      (∀ j, xs j ∈ S) ∧ LinearIndependent K (fun j => evalMonoVec K a (xs j)) := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent K (Set.range fun x : S => evalMonoVec K a x.val)
  have hb_fin : b.Finite := (Set.finite_range _).subset hb_sub
  let bFin := hb_fin.toFinset
  have hle : ∑ i ∈ range (a + 1), m.choose i ≤ #bFin := by
    refine (sumChoose_le_finrank_span_evalMonoVec K a m S hS).trans ?_
    rw [← hb_span, ← hb_fin.coe_toFinset]
    exact (finrank_span_le_card (bFin : Set ({T : Finset ι // #T ≤ a} → K))).trans_eq (by simp)
  let emb : Fin (∑ i ∈ range (a + 1), m.choose i) ↪ bFin :=
    (Fin.castLEEmb hle).trans bFin.equivFin.symm.toEmbedding
  choose x_of hx_eq using fun j => hb_sub (hb_fin.mem_toFinset.1 (emb j).property)
  refine ⟨fun j => (x_of j).val, fun j => (x_of j).property, ?_⟩
  rw [show (fun j => evalMonoVec K a (x_of j).val) = fun j => (emb j).val from funext hx_eq]
  exact hb_li.comp (fun j => ⟨(emb j).val, hb_fin.mem_toFinset.1 (emb j).property⟩)
    fun _ _ h => emb.injective (Subtype.ext (Subtype.mk.inj h))

/-- **Linearly independent monomial evaluations in dense Boolean-cube subsets**: for any field
`K`, coordinate type `ι`, and parameters `a, m : ℕ`, every finite subset `S : Finset (ι → Bool)`
with `2 ^ m ≤ #S` contains `∑_{i ≤ a} C(m, i)` points whose degree-`≤ a` monomial evaluation
vectors are `K`-linearly independent. Follows from the truncated Reed–Muller dimension bound
[BenEliezerHodLovett2012, ECCC TR08-080, Lemma 4] (itself the dyadic specialization of the
restricted-dimension dual of [Wei1991, Theorem 3] and [Wei1991, Section V, Theorem 8]) via
row-rank equals column-rank, generalized here from `𝔽₂` to arbitrary fields `K` and arbitrary
coordinate types `ι`. -/
theorem exists_linearIndependent_evalMonoVec (K : Type*) [Field K] {ι : Type*}
    (a m : ℕ) (S : Finset (ι → Bool)) (hS : 2 ^ m ≤ #S) :
    ∃ xs : Fin (∑ i ∈ range (a + 1), m.choose i) → ι → Bool,
      (∀ j, xs j ∈ S) ∧ LinearIndependent K (fun j => evalMonoVec K a (xs j)) := by
  classical
  obtain ⟨I, hI⟩ := exists_finset_sep_coords S
  let π : (ι → Bool) → (I → Bool) := fun x i => x i.val
  obtain ⟨ys, hys_mem, hys_li⟩ :=
    exists_linearIndependent_evalMonoVec_finite K a m (S.image π)
      ((card_image_of_injOn hI).symm ▸ hS)
  choose xs hxs_mem hxs_eq using fun j => mem_image.1 (hys_mem j)
  let emb : I ↪ ι := Function.Embedding.subtype _
  let proj : ({T : Finset ι // #T ≤ a} → K) →ₗ[K] ({T : Finset I // #T ≤ a} → K) :=
    { toFun v T := v ⟨T.val.map emb, by simpa using T.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨xs, hxs_mem, LinearIndependent.of_comp proj ?_⟩
  rwa [show proj ∘ (fun j => evalMonoVec K a (xs j)) = fun j => evalMonoVec K a (ys j) from
    funext fun j => funext fun T => by simp [proj, evalMonoVec, monomial, emb, ← hxs_eq j, π]]

end Cslib.BitString
