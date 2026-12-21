/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Subadditive

/-!
# Strassen Semirings, Asymptotic Spectra, and `A`-Decomposability

This module formalizes Strassen preordered semirings, their compact Hausdorff asymptotic spectra in
the pointwise-convergence topology, `A`-decompositions, `A`-length, `A`-decomposable semirings,
Fekete's limit Equation (2), and `A`-good functions following Section 2 intro and Section 2.1
(pp. 12–13) of [VranaZuiddam2026].

Compared to `Cslib.SemiringSpectrum.points`
(`CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension`), which studies monotone
homomorphisms `T →+* ℝ≥0` as a set over partially ordered semirings (with character existence and
asymptotic comparison assuming `∀ x ≠ 0, 1 ≤ x`), `StrassenSemiring` works over a general
Archimedean `Preorder` without antisymmetry or `∀ s ≠ 0, 1 ≤ s` (covering `NNReal` and preordered
tensor semirings directly) and bundles `SpectralPoint S` as a compact Hausdorff space.

## Main definitions

* `Cslib.Algebra.StrassenSpectrum.StrassenSemiring`: commutative semiring equipped with a
  monotone, Archimedean preorder whose induced order on `ℕ` is the standard order
  ([VranaZuiddam2026], Section 2, p. 12; [Strassen1988]).
* `Cslib.Algebra.StrassenSpectrum.SpectralPoint`: monotone semiring homomorphisms `S → ℝ≥0`
  sending `1 ↦ 1`, equipped with the pointwise-convergence topology (`CompactSpace`, `T2Space`).
* `Cslib.Algebra.StrassenSpectrum.IsADecomp`, `Cslib.Algebra.StrassenSpectrum.aLength`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticALength`,
  `Cslib.Algebra.StrassenSpectrum.IsADecomposable`, `Cslib.Algebra.StrassenSpectrum.IsAGood`:
  `A`-decompositions, `A`-length `L_A`, asymptotic `A`-length, `A`-decomposable semirings, and
  `A`-good functions (Section 2.1, Definitions 2.1–2.2, pp. 12–13).

## Main results

* `Cslib.Algebra.StrassenSpectrum.SpectralPoint.instCompactSpace`: compactness of the asymptotic
  spectrum in the pointwise-convergence topology ([Strassen1988], Corollary 2.6;
  [VranaZuiddam2026], Section 2, p. 12).
* `Cslib.Algebra.StrassenSpectrum.IsADecomposable.tendsto_aLength`: Fekete limit
  `L_A(s^n)^{1/n} → 1` (Equation (2), p. 13).

## References

* [VranaZuiddam2026]: P. Vrana and J. Zuiddam, *The asymptotic spectrum of tensors is connected*,
  arXiv:2611.34664v1 (2026), Section 2 intro & Section 2.1, pp. 12–13.
* [Strassen1988]: V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384
  (1988), 102–152 (secondary citation via [VranaZuiddam2026]).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Cslib.Algebra.StrassenSpectrum

/-! ### Section 1: Strassen Semirings -/

/-- A **Strassen semiring** is a commutative semiring equipped with a preorder making addition and
multiplication monotone, extending the standard order on `ℕ`, and satisfying the Archimedean
property ([VranaZuiddam2026], Section 2, p. 12; [Strassen1988]). -/
class StrassenSemiring (S : Type*) extends CommSemiring S, Preorder S where
  /-- Every element is nonnegative (`0 ≤ s`). -/
  zero_le (s : S) : 0 ≤ s
  /-- Addition is monotone (`s ≤ t → s + u ≤ t + u`). -/
  add_le_add_left {s t : S} (h : s ≤ t) (u : S) : s + u ≤ t + u
  /-- Multiplication is monotone (`s ≤ t → u * s ≤ u * t`). -/
  mul_le_mul_of_nonneg_left {s t : S} (h : s ≤ t) (u : S) : u * s ≤ u * t
  /-- The induced preorder on `ℕ ⊆ S` agrees with the standard order on `ℕ`. -/
  natCast_le_natCast_iff {m n : ℕ} : (m : S) ≤ (n : S) ↔ m ≤ n
  /-- Archimedean axiom: for any nonzero `s` and any `t`, some natural multiple of `s` dominates
  `t`. -/
  archimedean {s : S} (hs : s ≠ 0) (t : S) : ∃ m : ℕ, t ≤ (m : S) * s

namespace StrassenSemiring

variable {S : Type*} [StrassenSemiring S]

attribute [simp] natCast_le_natCast_iff

/-- `1` is not less than or equal to `0` in a Strassen semiring. -/
theorem not_one_le_zero : ¬ ((1 : S) ≤ 0) := by
  intro h
  have h' : ((1 : ℕ) : S) ≤ ((0 : ℕ) : S) := by simpa only [Nat.cast_one, Nat.cast_zero] using h
  exact Nat.not_succ_le_zero 0 (natCast_le_natCast_iff.mp h')

/-- `1 ≠ 0` in every Strassen semiring. -/
theorem one_ne_zero : (1 : S) ≠ 0 := fun h => not_one_le_zero (by rw [h])

/-- Addition is monotone in both arguments. -/
theorem add_le_add {a b c d : S} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  refine (add_le_add_left h₁ c).trans ?_
  rw [add_comm b c, add_comm b d]
  exact add_le_add_left h₂ b

/-- Multiplication is monotone on the right. -/
theorem mul_le_mul_right {s t : S} (h : s ≤ t) (u : S) : s * u ≤ t * u := by
  rw [mul_comm s u, mul_comm t u]
  exact mul_le_mul_of_nonneg_left h u

/-- Multiplication is monotone in both arguments. -/
theorem mul_le_mul {a b c d : S} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_right h₁ c).trans (mul_le_mul_of_nonneg_left h₂ b)

/-- Powers are monotone in the base. -/
theorem pow_le_pow_left {s t : S} (h : s ≤ t) : ∀ n : ℕ, s ^ n ≤ t ^ n
  | 0 => by simp only [pow_zero, le_refl]
  | n + 1 => by
      simp only [pow_succ]
      exact mul_le_mul (pow_le_pow_left h n) h

/-- Every summand is at most the sum. -/
theorem le_add_right (s t : S) : s ≤ s + t := by
  have h := add_le_add (le_refl s) (zero_le t)
  rwa [add_zero] at h

/-- Every summand is at most the sum (second summand). -/
theorem le_add_left (s t : S) : t ≤ s + t := by
  rw [add_comm]
  exact le_add_right t s

/-- A single term of a finite sum is bounded above by the sum. -/
theorem single_le_sum {ι : Type*} (J : Finset ι) (f : ι → S) {i : ι} (hi : i ∈ J) :
    f i ≤ ∑ j ∈ J, f j := by
  classical
  induction J using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert a J ha ih =>
      rw [Finset.sum_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | hiJ
      · exact le_add_right _ _
      · exact (ih hiJ).trans (le_add_left _ _)

/-- Finite sums are monotone in the summand function. -/
theorem sum_le_sum {ι : Type*} (J : Finset ι) {f g : ι → S} (h : ∀ i ∈ J, f i ≤ g i) :
    ∑ i ∈ J, f i ≤ ∑ i ∈ J, g i := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, le_refl]
  | @insert a J ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_le_add (h a (Finset.mem_insert_self a J))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- No nonzero element is at most `0` ([VranaZuiddam2026], Section 2, p. 12). -/
@[simp]
theorem le_zero_iff {s : S} : s ≤ 0 ↔ s = 0 := by
  constructor
  · intro hs
    by_contra hne
    obtain ⟨m, hm⟩ := archimedean hne (1 : S)
    have h0 : (m : S) * s ≤ 0 := by
      simpa only [mul_zero] using mul_le_mul_of_nonneg_left hs (m : S)
    exact not_one_le_zero (hm.trans h0)
  · rintro rfl
    exact le_refl 0

/-- Products of nonzero elements are nonzero ([VranaZuiddam2026], Section 2, p. 12). -/
theorem mul_ne_zero {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) : s * t ≠ 0 := by
  intro hst
  obtain ⟨m₁, hm₁⟩ := archimedean hs (1 : S)
  obtain ⟨m₂, hm₂⟩ := archimedean ht (1 : S)
  have h1 : (1 : S) ≤ ((m₁ : S) * s) * ((m₂ : S) * t) := by
    simpa only [one_mul] using mul_le_mul hm₁ hm₂
  have h2 : ((m₁ : S) * s) * ((m₂ : S) * t) = (m₁ : S) * (m₂ : S) * (s * t) := by ring
  rw [h2, hst, mul_zero] at h1
  exact not_one_le_zero h1

/-- Powers of nonzero elements are nonzero. -/
theorem pow_ne_zero {s : S} (hs : s ≠ 0) : ∀ n : ℕ, s ^ n ≠ 0
  | 0 => by simpa only [pow_zero] using one_ne_zero (S := S)
  | n + 1 => by
      rw [pow_succ]
      exact mul_ne_zero (pow_ne_zero hs n) hs

/-- Adding any element to a nonzero element yields a nonzero element. -/
theorem add_ne_zero_of_left {s t : S} (hs : s ≠ 0) : s + t ≠ 0 := fun h =>
  hs (le_zero_iff.mp ((le_add_right s t).trans (by rw [h])))

/-- Every positive natural number maps to a nonzero element of `S`. -/
theorem natCast_ne_zero {m : ℕ} (hm : 1 ≤ m) : (m : S) ≠ 0 := by
  intro h
  have h1 : (1 : S) ≤ (m : S) := by
    simpa only [Nat.cast_one] using natCast_le_natCast_iff (S := S).mpr hm
  exact not_one_le_zero (h1.trans (by rw [h]))

/-- Every element of `S` is bounded above by some positive natural number. -/
theorem exists_le_natCast (s : S) : ∃ m : ℕ, 1 ≤ m ∧ s ≤ (m : S) := by
  obtain ⟨m, hm⟩ := archimedean (one_ne_zero (S := S)) s
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
  rw [mul_one] at hm
  exact hm.trans (natCast_le_natCast_iff.mpr (Nat.le_succ m))

/-- For every nonzero `s`, there is a positive natural number `n` with `1 ≤ n * s`. -/
theorem exists_one_le_natCast_mul {s : S} (hs : s ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 : S) ≤ (n : S) * s := by
  obtain ⟨n, hn⟩ := archimedean hs (1 : S)
  refine ⟨n, ?_, hn⟩
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [Nat.cast_zero, zero_mul] at hn
  exact not_one_le_zero hn

/-- Sum of a `flatMap` of pairwise products equals the product of list sums. -/
theorem list_flatMap_mul_sum {R : Type*} [Semiring R] (l₁ l₂ : List R) :
    (l₁.flatMap fun a => l₂.map fun b => a * b).sum = l₁.sum * l₂.sum := by
  induction l₁ with
  | nil => simp only [List.flatMap_nil, List.sum_nil, zero_mul]
  | cons a l₁ ih =>
      have hmap : ∀ l : List R, (l.map fun b => a * b).sum = a * l.sum := by
        intro l
        induction l with
        | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
        | cons b l ihl => simp only [List.map_cons, List.sum_cons, ihl, mul_add]
      simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, hmap, add_mul]

end StrassenSemiring

attribute [scoped grind =] StrassenSemiring.natCast_le_natCast_iff StrassenSemiring.le_zero_iff

scoped grind_pattern StrassenSemiring.zero_le => (0 : _) ≤ s

/-! ### Section 2: Asymptotic Spectrum and Pointwise-Convergence Topology -/

/-- A **spectral point** of a Strassen semiring `S` is a monotone semiring homomorphism
`f : S → ℝ≥0` satisfying `f 1 = 1` ([VranaZuiddam2026], Section 2, p. 12). -/
structure SpectralPoint (S : Type*) [StrassenSemiring S] where
  /-- Underlying real-valued function on `S`. -/
  toFun : S → ℝ
  /-- Values are nonnegative. -/
  nonneg' (s : S) : 0 ≤ toFun s
  /-- Preserves `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preserves `1`. -/
  map_one' : toFun 1 = 1
  /-- Preserves addition. -/
  map_add' (s t : S) : toFun (s + t) = toFun s + toFun t
  /-- Preserves multiplication. -/
  map_mul' (s t : S) : toFun (s * t) = toFun s * toFun t
  /-- Monotonicity with respect to the Strassen preorder. -/
  monotone' {s t : S} : s ≤ t → toFun s ≤ toFun t

namespace SpectralPoint

variable {S : Type*} [StrassenSemiring S]

instance instFunLike : FunLike (SpectralPoint S) S ℝ where
  coe := SpectralPoint.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : SpectralPoint S} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext f g h

/-- Every spectral point takes nonnegative values. -/
theorem nonneg (f : SpectralPoint S) (s : S) : 0 ≤ f s := f.nonneg' s

/-- Every spectral point maps `0` to `0`. -/
@[simp]
theorem map_zero (f : SpectralPoint S) : f 0 = 0 := f.map_zero'

/-- Every spectral point maps `1` to `1`. -/
@[simp]
theorem map_one (f : SpectralPoint S) : f 1 = 1 := f.map_one'

/-- Every spectral point is additive. -/
@[simp]
theorem map_add (f : SpectralPoint S) (s t : S) : f (s + t) = f s + f t := f.map_add' s t

/-- Every spectral point is multiplicative. -/
@[simp]
theorem map_mul (f : SpectralPoint S) (s t : S) : f (s * t) = f s * f t := f.map_mul' s t

/-- Every spectral point is monotone. -/
theorem monotone (f : SpectralPoint S) {s t : S} (h : s ≤ t) : f s ≤ f t := f.monotone' h

/-- Every spectral point fixes the embedded natural numbers. -/
@[simp]
theorem map_natCast (f : SpectralPoint S) : ∀ n : ℕ, f (n : S) = (n : ℝ)
  | 0 => by simp only [Nat.cast_zero, map_zero]
  | n + 1 => by simp only [Nat.cast_add, Nat.cast_one, map_add, f.map_natCast n, map_one]

/-- Every spectral point preserves natural powers. -/
@[simp]
theorem map_pow (f : SpectralPoint S) (s : S) : ∀ n : ℕ, f (s ^ n) = f s ^ n
  | 0 => by simp only [pow_zero, map_one]
  | n + 1 => by simp only [pow_succ, map_mul, f.map_pow s n]

/-- Every spectral point commutes with list sums. -/
@[simp]
theorem map_list_sum (f : SpectralPoint S) : ∀ l : List S, f l.sum = (l.map f).sum
  | [] => by simp only [List.sum_nil, List.map_nil, map_zero]
  | a :: l => by simp only [List.sum_cons, List.map_cons, map_add, f.map_list_sum l]

/-- Every spectral point commutes with `Finset.sum`. -/
@[simp]
theorem map_sum (f : SpectralPoint S) {ι : Type*} (J : Finset ι) (g : ι → S) :
    f (∑ i ∈ J, g i) = ∑ i ∈ J, f (g i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]
  | @insert a J ha ih => simp only [Finset.sum_insert ha, map_add, ih]

/-- Every spectral point commutes with `Finset.prod`. -/
@[simp]
theorem map_prod (f : SpectralPoint S) {ι : Type*} (J : Finset ι) (g : ι → S) :
    f (∏ i ∈ J, g i) = ∏ i ∈ J, f (g i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, map_one]
  | @insert a J ha ih => simp only [Finset.prod_insert ha, map_mul, ih]

/-- Uniform positive lower and finite upper bounds on `f s` for nonzero `s`
([VranaZuiddam2026], Section 2, p. 12). -/
theorem uniform_bounds {s : S} (hs : s ≠ 0) :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ ∀ f : SpectralPoint S, (n : ℝ)⁻¹ ≤ f s ∧ f s ≤ m := by
  obtain ⟨m, hm1, hsm⟩ := StrassenSemiring.exists_le_natCast s
  obtain ⟨n, hn1, hns⟩ := StrassenSemiring.exists_one_le_natCast_mul hs
  refine ⟨m, n, hm1, hn1, fun f => ⟨?_, ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ (n : ℝ) * f s := by
      simpa only [map_one, map_mul, map_natCast] using f.monotone hns
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (inv_le_iff_one_le_mul₀' hn_pos).mpr h1
  · simpa only [map_natCast] using f.monotone hsm

/-- Every spectral point is strictly positive on nonzero elements ([VranaZuiddam2026], p. 12). -/
theorem pos_of_ne_zero (f : SpectralPoint S) {s : S} (hs : s ≠ 0) : 0 < f s := by
  obtain ⟨_, n, _, hn1, hb⟩ := uniform_bounds hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact (inv_pos.mpr hn_pos).trans_le (hb f).1

/-- The pointwise-convergence topology on `SpectralPoint S` ([VranaZuiddam2026], p. 12). -/
instance instTopologicalSpace : TopologicalSpace (SpectralPoint S) :=
  TopologicalSpace.induced (fun f : SpectralPoint S => (f : S → ℝ)) inferInstance

/-- The coercion `SpectralPoint S → (S → ℝ)` is topologically inducing. -/
theorem isInducing_coeFn : IsInducing (fun f : SpectralPoint S => (f : S → ℝ)) := ⟨rfl⟩

/-- The coercion `SpectralPoint S → (S → ℝ)` is a topological embedding. -/
theorem isEmbedding_coeFn : IsEmbedding (fun f : SpectralPoint S => (f : S → ℝ)) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- The asymptotic spectrum is Hausdorff. -/
instance instT2Space : T2Space (SpectralPoint S) := isEmbedding_coeFn.t2Space

/-- Evaluation at each `s : S` is continuous on the asymptotic spectrum. -/
theorem continuous_eval (s : S) : Continuous (fun f : SpectralPoint S => f s) :=
  (continuous_apply s).comp continuous_induced_dom

/-- A map into `SpectralPoint S` is continuous iff its post-composition with every evaluation is
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {φ : X → SpectralPoint S} :
    Continuous φ ↔ ∀ s : S, Continuous (fun x => φ x s) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]
  rfl

/-- An Archimedean upper bound `m ≥ 1` with `s ≤ m` used to construct the Tychonoff box. -/
private def archBound (s : S) : ℕ :=
  (StrassenSemiring.exists_le_natCast s).choose

private theorem le_archBound (s : S) : s ≤ (archBound s : S) :=
  (StrassenSemiring.exists_le_natCast s).choose_spec.2

private theorem isClosed_range_coeFn :
    IsClosed (Set.range (fun f : SpectralPoint S => (f : S → ℝ))) := by
  have heq : Set.range (fun f : SpectralPoint S => (f : S → ℝ)) =
      (⋂ s : S, {g : S → ℝ | 0 ≤ g s}) ∩
      {g : S → ℝ | g 0 = 0} ∩
      {g : S → ℝ | g 1 = 1} ∩
      (⋂ s : S, ⋂ t : S, {g : S → ℝ | g (s + t) = g s + g t}) ∩
      (⋂ s : S, ⋂ t : S, {g : S → ℝ | g (s * t) = g s * g t}) ∩
      (⋂ s : S, ⋂ t : S, ⋂ (_ : s ≤ t), {g : S → ℝ | g s ≤ g t}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨⟨⟨⟨⟨f.nonneg, f.map_zero⟩, f.map_one⟩, f.map_add⟩, f.map_mul⟩,
        fun _ _ h => f.monotone h⟩
    · rintro ⟨⟨⟨⟨⟨hnn, h0⟩, h1⟩, hadd⟩, hmul⟩, hmono⟩
      exact ⟨⟨g, hnn, h0, h1, hadd, hmul, fun h => hmono _ _ h⟩, rfl⟩
  rw [heq]
  refine (((((isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (continuous_apply 0) continuous_const)).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter
    (isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (continuous_apply (s + t))
        ((continuous_apply s).add (continuous_apply t)))).inter
    (isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (continuous_apply (s * t))
        ((continuous_apply s).mul (continuous_apply t)))).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply s) (continuous_apply t))

/-- The asymptotic spectrum of a Strassen semiring is compact in the pointwise-convergence
topology ([Strassen1988], Corollary 2.6; [VranaZuiddam2026], Section 2, p. 12). -/
instance instCompactSpace : CompactSpace (SpectralPoint S) := by
  refine ⟨?_⟩
  rw [isEmbedding_coeFn.isCompact_iff, Set.image_univ]
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun s => isCompact_Icc (a := (0 : ℝ)) (b := (archBound s : ℝ)))
    isClosed_range_coeFn ?_
  rintro g ⟨f, rfl⟩ s _
  exact ⟨f.nonneg s, by simpa only [map_natCast] using f.monotone (le_archBound s)⟩

end SpectralPoint

attribute [scoped grind =] SpectralPoint.map_zero SpectralPoint.map_one SpectralPoint.map_add
  SpectralPoint.map_mul SpectralPoint.map_natCast SpectralPoint.map_pow
  SpectralPoint.map_list_sum SpectralPoint.map_sum SpectralPoint.map_prod

scoped grind_pattern SpectralPoint.nonneg => f s

/-! ### Section 3: `A`-Decompositions, `A`-Length, `IsADecomposable`, and `IsAGood` -/

section Decomposable

variable {S : Type*} [StrassenSemiring S]

/-- An **`A`-decomposition** of `s : S` is a list `l` of elements of `A` each at most `s` whose
sum dominates `s` ([VranaZuiddam2026], Section 2.1, p. 13). -/
@[expose] def IsADecomp (A : Set S) (s : S) (l : List S) : Prop :=
  (∀ a ∈ l, a ∈ A ∧ a ≤ s) ∧ s ≤ l.sum

/-- The **`A`-length** `L_A(s) ∈ ℕ∞` is the minimum length of an `A`-decomposition of `s`
([VranaZuiddam2026], Section 2.1, p. 13). -/
@[expose] def aLength (A : Set S) (s : S) : ℕ∞ :=
  ⨅ (l : List S) (_ : IsADecomp A s l), (l.length : ℕ∞)

/-- The **asymptotic `A`-length** `L̃_A(s) := inf_{n ≥ 1} L_A(s^n)^{1/n}`
([VranaZuiddam2026], Section 2.1, p. 13). Assumes finite `A`-length (`ENat.toNat ⊤ = 0`), which is
guaranteed (`aLength A (s ^ n) < ⊤` for all `n`) whenever `IsADecomposable A` holds. -/
@[expose] def asymptoticALength (A : Set S) (s : S) : ℝ :=
  sInf ((fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- The empty list is an `A`-decomposition of `0`. -/
theorem isADecomp_zero (A : Set S) : IsADecomp A 0 [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), by simp only [List.sum_nil, le_refl]⟩

/-- Any element `a ∈ A` has the singleton `A`-decomposition `[a]`. -/
theorem isADecomp_singleton {A : Set S} {a : S} (ha : a ∈ A) : IsADecomp A a [a] := by
  refine ⟨fun x hx => ?_, by simp only [List.sum_cons, List.sum_nil, add_zero, le_refl]⟩
  rw [List.mem_singleton.mp hx]
  exact ⟨ha, le_refl a⟩

/-- If `a ∈ A` satisfies `a ≤ s ≤ m * a`, then `m` copies of `a` form an `A`-decomposition of
`s`. -/
theorem isADecomp_replicate {A : Set S} {s a : S} {m : ℕ} (ha : a ∈ A) (has : a ≤ s)
    (hsm : s ≤ (m : S) * a) : IsADecomp A s (List.replicate m a) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hx]
    exact ⟨ha, has⟩
  · simpa only [List.sum_replicate, nsmul_eq_mul] using hsm

/-- Multiplying two `A`-decompositions yields an `A`-decomposition of the product when `A` is
multiplicatively closed ([VranaZuiddam2026], Section 2.1, p. 13). -/
theorem IsADecomp.mul {A : Set S} (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    {s t : S} {l₁ l₂ : List S} (h₁ : IsADecomp A s l₁) (h₂ : IsADecomp A t l₂) :
    IsADecomp A (s * t) (l₁.flatMap fun a => l₂.map fun b => a * b) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, hx⟩
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact ⟨hMul a (h₁.1 a ha).1 b (h₂.1 b hb).1,
      StrassenSemiring.mul_le_mul (h₁.1 a ha).2 (h₂.1 b hb).2⟩
  · rw [StrassenSemiring.list_flatMap_mul_sum]
    exact StrassenSemiring.mul_le_mul h₁.2 h₂.2

/-- The `A`-length of `0` is `0`. -/
@[simp, scoped grind =]
theorem aLength_zero (A : Set S) : aLength A 0 = 0 :=
  le_antisymm (iInf₂_le [] (isADecomp_zero A)) bot_le

/-- Any `A`-decomposition of `s` upper-bounds `aLength A s`. -/
theorem aLength_le_of_isADecomp {A : Set S} {s : S} {l : List S} (hl : IsADecomp A s l) :
    aLength A s ≤ l.length :=
  iInf₂_le l hl

/-- Every `A`-decomposition of a nonzero element has length at least `1`. -/
theorem one_le_length_of_isADecomp {A : Set S} {s : S} {l : List S} (hs : s ≠ 0)
    (hl : IsADecomp A s l) : 1 ≤ l.length := by
  cases l with
  | nil =>
      have h0 : s ≤ 0 := by simpa only [List.sum_nil] using hl.2
      exact absurd (StrassenSemiring.le_zero_iff.mp h0) hs
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Every nonzero element has `A`-length at least `1`. -/
theorem one_le_aLength_of_ne_zero {A : Set S} {s : S} (hs : s ≠ 0) : 1 ≤ aLength A s := by
  refine le_iInf fun l => le_iInf fun hl => ?_
  exact_mod_cast one_le_length_of_isADecomp hs hl

/-- Nonzero elements of `A` have `A`-length `1`. -/
theorem aLength_eq_one_of_mem {A : Set S} {a : S} (ha : a ∈ A) (ha0 : a ≠ 0) :
    aLength A a = 1 :=
  le_antisymm (aLength_le_of_isADecomp (isADecomp_singleton ha))
    (one_le_aLength_of_ne_zero ha0)

/-- When `aLength A s < ⊤`, the infimum is attained by an `A`-decomposition of `s`. -/
theorem exists_isADecomp_of_aLength_lt_top {A : Set S} {s : S} (h : aLength A s < ⊤) :
    ∃ l : List S, IsADecomp A s l ∧ (l.length : ℕ∞) = aLength A s := by
  have hex : ∃ n : ℕ, ∃ l : List S, IsADecomp A s l ∧ l.length = n := by
    by_contra hne
    push Not at hne
    have htop : aLength A s = ⊤ := by
      unfold aLength
      refine eq_top_iff.mpr (le_iInf fun l => le_iInf fun hl => ?_)
      exact absurd rfl (hne l.length l hl)
    exact h.ne htop
  classical
  let m := Nat.find hex
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  refine ⟨l, hl, le_antisymm ?_ (aLength_le_of_isADecomp hl)⟩
  rw [hlen]
  refine le_iInf fun l' => le_iInf fun hl' => ?_
  exact_mod_cast Nat.find_min' hex ⟨l', hl', rfl⟩

/-- If `s` lies above some `a ∈ A ⊆ S \ {0}`, then `s` has finite `A`-length
([VranaZuiddam2026], Section 2.1, p. 13). -/
theorem aLength_lt_top_of_exists_le {A : Set S} (hA : ∀ a ∈ A, a ≠ 0) {s : S}
    (ha : ∃ a ∈ A, a ≤ s) : aLength A s < ⊤ := by
  rcases ha with ⟨a, haA, has⟩
  obtain ⟨m, hsm⟩ := StrassenSemiring.archimedean (hA a haA) s
  have hle : aLength A s ≤ m := by
    have := aLength_le_of_isADecomp (isADecomp_replicate haA has hsm)
    rwa [List.length_replicate] at this
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top m)

/-- Submultiplicativity of `A`-length: `L_A(s * t) ≤ L_A(s) * L_A(t)` when `A` is
multiplicatively closed ([VranaZuiddam2026], Section 2.1, p. 13). -/
theorem aLength_mul_le {A : Set S} (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (s t : S) :
    aLength A (s * t) ≤ aLength A s * aLength A t := by
  by_cases hs : s = 0
  · subst hs
    simp only [zero_mul, aLength_zero, le_refl]
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, aLength_zero, le_refl]
  by_cases hst : aLength A s < ⊤ ∧ aLength A t < ⊤
  · obtain ⟨l₁, hl₁, heq₁⟩ := exists_isADecomp_of_aLength_lt_top hst.1
    obtain ⟨l₂, hl₂, heq₂⟩ := exists_isADecomp_of_aLength_lt_top hst.2
    have hprod := aLength_le_of_isADecomp (hl₁.mul hMul hl₂)
    have hlen : (l₁.flatMap fun a => l₂.map fun b => a * b).length = l₁.length * l₂.length := by
      simp only [List.length_flatMap, List.map_const', List.length_map, List.sum_replicate,
        smul_eq_mul]
    rw [hlen, Nat.cast_mul, heq₁, heq₂] at hprod
    exact hprod
  · rw [not_and_or, not_lt, not_lt, top_le_iff, top_le_iff] at hst
    rcases hst with htop | htop
    · have ht0 : aLength A t ≠ 0 := by
        intro h0
        have h1 : (1 : ℕ∞) ≤ 0 := h0 ▸ one_le_aLength_of_ne_zero ht
        exact absurd h1 (by decide)
      rw [htop, ENat.top_mul ht0]
      exact le_top
    · have hs0 : aLength A s ≠ 0 := by
        intro h0
        have h1 : (1 : ℕ∞) ≤ 0 := h0 ▸ one_le_aLength_of_ne_zero hs
        exact absurd h1 (by decide)
      rw [htop, ENat.mul_top hs0]
      exact le_top

/-- A Strassen semiring `S` is **`A`-decomposable** ([VranaZuiddam2026], Definition 2.1, p. 13). -/
structure IsADecomposable (A : Set S) : Prop where
  /-- Every element of `A` is nonzero. -/
  subset_ne_zero : ∀ a ∈ A, a ≠ 0
  /-- `A` is closed under multiplication. -/
  mul_mem : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A
  /-- Every positive natural number lies in `A`. -/
  natCast_mem : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A
  /-- Every nonzero element dominates some element of `A`. -/
  exists_le : ∀ s : S, s ≠ 0 → ∃ a ∈ A, a ≤ s
  /-- Every nonzero element has asymptotic `A`-length `1`. -/
  asymptoticALength_eq_one : ∀ s : S, s ≠ 0 → asymptoticALength A s = 1

namespace IsADecomposable

variable {A : Set S}

/-- `1 ∈ A` for any `A`-decomposable semiring. -/
theorem one_mem (hA : IsADecomposable A) : (1 : S) ∈ A := by
  simpa only [Nat.cast_one] using hA.natCast_mem 1 (le_refl 1)

/-- `A` is closed under natural powers. -/
theorem pow_mem (hA : IsADecomposable A) {a : S} (ha : a ∈ A) : ∀ n : ℕ, a ^ n ∈ A
  | 0 => by simpa only [pow_zero] using hA.one_mem
  | n + 1 => by
      rw [pow_succ]
      exact hA.mul_mem _ (hA.pow_mem ha n) _ ha

/-- Every element of an `A`-decomposable semiring has finite `A`-length. -/
theorem aLength_lt_top (hA : IsADecomposable A) (s : S) : aLength A s < ⊤ := by
  by_cases hs : s = 0
  · subst hs
    rw [aLength_zero]
    exact ENat.natCast_lt_top 0
  · exact aLength_lt_top_of_exists_le hA.subset_ne_zero (hA.exists_le s hs)

/-- For nonzero `s`, `(aLength A s).toNat ≥ 1`. -/
theorem one_le_aLength_toNat (hA : IsADecomposable A) {s : S} (hs : s ≠ 0) :
    1 ≤ (aLength A s).toNat := by
  have h1 : (1 : ℕ∞) ≤ aLength A s := one_le_aLength_of_ne_zero hs
  have hlt : aLength A s ≠ ⊤ := (hA.aLength_lt_top s).ne
  have hcoe : ((aLength A s).toNat : ℕ∞) = aLength A s := ENat.natCast_toNat hlt
  rw [← hcoe] at h1
  exact_mod_cast h1

/-- The real sequence `n ↦ (aLength A (s^n)).toNat` is submultiplicative for every `s : S`. -/
theorem submultiplicative_aLength (hA : IsADecomposable A) (s : S) :
    Submultiplicative (fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ)) := by
  intro m n
  dsimp only
  have hle := aLength_mul_le hA.mul_mem (s ^ m) (s ^ n)
  rw [← pow_add] at hle
  have hm := ENat.natCast_toNat (hA.aLength_lt_top (s ^ m)).ne
  have hn := ENat.natCast_toNat (hA.aLength_lt_top (s ^ n)).ne
  have hmn := ENat.natCast_toNat (hA.aLength_lt_top (s ^ (m + n))).ne
  rw [← hm, ← hn, ← hmn, ← Nat.cast_mul] at hle
  have hnat : (aLength A (s ^ (m + n))).toNat ≤
      (aLength A (s ^ m)).toNat * (aLength A (s ^ n)).toNat := by exact_mod_cast hle
  exact_mod_cast hnat

/-- Equation (2) of [VranaZuiddam2026] (p. 13): by submultiplicativity and Fekete's lemma,
`L_A(s^n)^{1/n} → 1` as `n → ∞` for every nonzero `s`. -/
theorem tendsto_aLength (hA : IsADecomposable A) {s : S} (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hsub := hA.submultiplicative_aLength s
  have hlim := hsub.tendsto_lim fun n => Nat.cast_nonneg _
  have heq : hsub.lim = 1 := hA.asymptoticALength_eq_one s hs
  rwa [heq] at hlim

/-- Constructor for `IsADecomposable` from the limit `L_A(s^n)^{1/n} → 1` via Fekete's lemma. -/
theorem of_tendsto (hsub : ∀ a ∈ A, a ≠ 0) (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hnat : ∀ m : ℕ, 1 ≤ m → (m : S) ∈ A) (hex : ∀ s : S, s ≠ 0 → ∃ a ∈ A, a ≤ s)
    (htend : ∀ s : S, s ≠ 0 →
      Tendsto (fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1)) :
    IsADecomposable A := by
  refine ⟨hsub, hmul, hnat, hex, fun s hs => ?_⟩
  have hfin : ∀ k : ℕ, aLength A (s ^ k) < ⊤ := fun k =>
    aLength_lt_top_of_exists_le hsub (hex (s ^ k) (StrassenSemiring.pow_ne_zero hs k))
  have hsm : Submultiplicative (fun n : ℕ => ((aLength A (s ^ n)).toNat : ℝ)) := by
    intro m n
    dsimp only
    have hle := aLength_mul_le hmul (s ^ m) (s ^ n)
    rw [← pow_add] at hle
    have hm := ENat.natCast_toNat (hfin m).ne
    have hn := ENat.natCast_toNat (hfin n).ne
    have hmn := ENat.natCast_toNat (hfin (m + n)).ne
    rw [← hm, ← hn, ← hmn, ← Nat.cast_mul] at hle
    have hnat' : (aLength A (s ^ (m + n))).toNat ≤
        (aLength A (s ^ m)).toNat * (aLength A (s ^ n)).toNat := by exact_mod_cast hle
    exact_mod_cast hnat'
  exact tendsto_nhds_unique (hsm.tendsto_lim fun n => Nat.cast_nonneg _) (htend s hs)

end IsADecomposable

/-- A function `w : S → ℝ` is **`A`-good** ([VranaZuiddam2026], Definition 2.2, p. 13) if on `A`
it is nonnegative, multiplicative, agrees with the identity on positive naturals, and satisfies
`a ≤ ∑ a_j → w a ≤ ∑ w a_j`. -/
structure IsAGood (A : Set S) (w : S → ℝ) : Prop where
  /-- Nonnegativity on `A`. -/
  nonneg : ∀ a ∈ A, 0 ≤ w a
  /-- Multiplicativity on `A`. -/
  map_mul : ∀ a ∈ A, ∀ b ∈ A, w (a * b) = w a * w b
  /-- Normalization on positive natural numbers. -/
  map_natCast : ∀ m : ℕ, 1 ≤ m → w (m : S) = (m : ℝ)
  /-- Subadditivity over `A`-sums. -/
  subadditive : ∀ a ∈ A, ∀ l : List S, (∀ x ∈ l, x ∈ A) → a ≤ l.sum → w a ≤ (l.map w).sum

namespace IsAGood

variable {A : Set S} {w : S → ℝ}

/-- An `A`-good function is monotone on `A`. -/
theorem monotone (hw : IsAGood A w) {a b : S} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≤ b) :
    w a ≤ w b := by
  have h := hw.subadditive a ha [b]
    (fun x hx => by rwa [List.mem_singleton.mp hx])
    (by simpa only [List.sum_cons, List.sum_nil, add_zero] using hab)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h

/-- An `A`-good function preserves `1`. -/
theorem map_one (hw : IsAGood A w) : w 1 = 1 := by
  simpa only [Nat.cast_one] using hw.map_natCast 1 (le_refl 1)

/-- An `A`-good function preserves powers of elements in `A`. -/
theorem map_pow (hw : IsAGood A w) (hMul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    {a : S} (ha : a ∈ A) : ∀ n : ℕ, w (a ^ n) = w a ^ n
  | 0 => by simp only [pow_zero, hw.map_one]
  | 1 => by simp only [pow_one]
  | n + 2 => by
      have hpow : ∀ k : ℕ, a ^ (k + 1) ∈ A := by
        intro k
        induction k with
        | zero => simpa only [zero_add, pow_one] using ha
        | succ k ih =>
            rw [pow_succ]
            exact hMul _ ih _ ha
      rw [pow_succ a (n + 1), pow_succ (w a) (n + 1), hw.map_mul _ (hpow n) _ ha,
        hw.map_pow hMul ha (n + 1)]

end IsAGood

/-- The restriction of any spectral point to `A` is `A`-good ([VranaZuiddam2026], p. 14). -/
theorem SpectralPoint.isAGood (f : SpectralPoint S) (A : Set S) : IsAGood A f where
  nonneg a _ := f.nonneg a
  map_mul a _ b _ := f.map_mul a b
  map_natCast m _ := f.map_natCast m
  subadditive a _ l _ h := by simpa only [f.map_list_sum] using f.monotone h

end Decomposable

/-! ### Inline non-vacuity witnesses -/

private example :
    ∃ (_ : StrassenSemiring NNReal),
      CompactSpace (SpectralPoint NNReal) ∧
      T2Space (SpectralPoint NNReal) ∧
      IsADecomposable ({x : NNReal | x ≠ 0}) := by
  let _ : StrassenSemiring NNReal :=
    { zero_le _ := bot_le
      add_le_add_left h u := add_le_add h (le_refl u)
      mul_le_mul_of_nonneg_left h u := mul_le_mul_of_nonneg_left h bot_le
      natCast_le_natCast_iff := Nat.cast_le
      archimedean {s} hs t := by
        obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (s : ℝ))
        have hs0 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
        exact ⟨m, by exact_mod_cast ((div_lt_iff₀ hs0).mp hm).le⟩ }
  let A : Set NNReal := {x : NNReal | x ≠ 0}
  have hA : IsADecomposable A :=
    IsADecomposable.of_tendsto (fun _ h => h) (fun _ ha _ hb => mul_ne_zero ha hb)
      (fun m hm => Nat.cast_ne_zero.mpr (by omega)) (fun s hs => ⟨s, hs, le_refl s⟩) fun s hs => by
        have h1 : ∀ n : ℕ, ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ = 1 := fun n => by
          rw [aLength_eq_one_of_mem (pow_ne_zero n hs) (pow_ne_zero n hs)]
          simp only [ENat.toNat_one, Nat.cast_one, Real.one_rpow]
        simp_rw [h1]
        exact tendsto_const_nhds
  let idF : SpectralPoint NNReal :=
    ⟨fun x => (x : ℝ), NNReal.coe_nonneg, NNReal.coe_zero, NNReal.coe_one,
      NNReal.coe_add, NNReal.coe_mul, fun h => NNReal.coe_le_coe.mpr h⟩
  have h2 : (2 : NNReal) ∈ A := by
    change (2 : NNReal) ≠ 0
    norm_num
  have _ := (idF.isAGood A).map_pow hA.mul_mem h2 3
  exact ⟨inferInstance, inferInstance, inferInstance, hA⟩

private example :
    ∃ (S : Type) (_ : StrassenSemiring S) (f g : SpectralPoint S),
      f ≠ g ∧ CompactSpace (SpectralPoint S) ∧ T2Space (SpectralPoint S) := by
  let P : Subsemiring (NNReal × NNReal) :=
    { carrier := {p | p = (0, 0) ∨ (1 ≤ p.1 ∧ 1 ≤ p.2)}
      zero_mem' := Or.inl rfl
      one_mem' := Or.inr ⟨le_refl 1, le_refl 1⟩
      add_mem' := by
        rintro a b (rfl | ⟨ha1, ha2⟩) hb
        · simpa only [Prod.mk_zero_zero, zero_add] using hb
        · exact Or.inr ⟨ha1.trans (le_add_right (le_refl _)), ha2.trans (le_add_right (le_refl _))⟩
      mul_mem' := by
        rintro a b (rfl | ⟨ha1, ha2⟩) (rfl | ⟨hb1, hb2⟩)
        · exact Or.inl (Prod.ext (zero_mul _) (zero_mul _))
        · exact Or.inl (Prod.ext (zero_mul _) (zero_mul _))
        · exact Or.inl (Prod.ext (mul_zero _) (mul_zero _))
        · exact Or.inr ⟨by simpa only [Prod.fst_mul, one_mul] using mul_le_mul' ha1 hb1,
            by simpa only [Prod.snd_mul, one_mul] using mul_le_mul' ha2 hb2⟩ }
  let _ : StrassenSemiring P :=
    { zero_le _ := ⟨bot_le, bot_le⟩
      add_le_add_left h u := ⟨add_le_add h.1 (le_refl _), add_le_add h.2 (le_refl _)⟩
      mul_le_mul_of_nonneg_left h _ :=
        ⟨mul_le_mul_of_nonneg_left h.1 bot_le, mul_le_mul_of_nonneg_left h.2 bot_le⟩
      natCast_le_natCast_iff := by
        intro m n
        change ((m : NNReal) ≤ n ∧ (m : NNReal) ≤ n) ↔ m ≤ n
        simp only [and_self, Nat.cast_le]
      archimedean {s} hs t := by
        have hge : 1 ≤ s.val.1 ∧ 1 ≤ s.val.2 := s.property.resolve_left fun h => hs (Subtype.ext h)
        obtain ⟨m₁, hm₁⟩ := exists_nat_ge t.val.1
        obtain ⟨m₂, hm₂⟩ := exists_nat_ge t.val.2
        refine ⟨max m₁ m₂, ?_⟩
        change t.val.1 ≤ ((max m₁ m₂ : ℕ) : NNReal) * s.val.1 ∧
          t.val.2 ≤ ((max m₁ m₂ : ℕ) : NNReal) * s.val.2
        have h0 : (0 : NNReal) ≤ ((max m₁ m₂ : ℕ) : NNReal) := bot_le
        exact ⟨hm₁.trans ((Nat.cast_le.mpr (le_max_left _ _)).trans
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge.1 h0)),
          hm₂.trans ((Nat.cast_le.mpr (le_max_right _ _)).trans
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge.2 h0))⟩ }
  let f₁ : SpectralPoint P :=
    ⟨fun p => p.val.1, fun p => NNReal.coe_nonneg _, by simp, by simp, by simp, by simp,
      fun h => NNReal.coe_le_coe.mpr h.1⟩
  let f₂ : SpectralPoint P :=
    ⟨fun p => p.val.2, fun p => NNReal.coe_nonneg _, by simp, by simp, by simp, by simp,
      fun h => NNReal.coe_le_coe.mpr h.2⟩
  refine ⟨P, inferInstance, f₁, f₂, ?_, inferInstance, inferInstance⟩
  intro h
  have h12 := congrArg (fun φ : SpectralPoint P => φ ⟨(1, 2), Or.inr ⟨le_refl 1, by norm_num⟩⟩) h
  change ((1 : NNReal) : ℝ) = ((2 : NNReal) : ℝ) at h12
  norm_num at h12

end Cslib.Algebra.StrassenSpectrum
