/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width-free permutation expander-mixing composition on `1^⊥`

This module develops the doubly-stochastic spectral algebra and width-free expander-mixing
composition step used by the spectrally-scheduled Impagliazzo–Nisan–Wigderson (INW) generator:

1. **Doubly-stochastic matrices and `1^⊥`-operator norm bounds (`IsDoublyStochastic`,
   `BilinearBoundOnZeroSum`, `PreservesLeftZeroSum`)**:
   Basic closure properties (bijective indicator matrices `fnMat`, products `matMul`, differences
   `matSub`), submultiplicativity on the mean-zero subspace `1^⊥`
   (`bilinearBoundOnZeroSum_matMul`), and conversion of a `1^⊥`-operator error bound `c` into an
   acceptance-probability error bound `(√w / 2) * c` (`abs_acceptProb_sub_le_of_bilinearBound`).
2. **Width-free permutation expander-mixing composition**:
   For any `D`-regular rotation map `G : RotationMap V D` and any two families of bijective state
   transitions `f, g : V → Fin w → Fin w`, the expander-coupled composition
   `inwStepMat G (fnMat ∘ f) (fnMat ∘ g)` differs from the independent product
   `(expectMat (fnMat ∘ f)) * (expectMat (fnMat ∘ g))` by at most `G.spectralExpansion` in
   `1^⊥`-operator norm (`bilinearBound_inwStepMat_sub_expectMat_perm`), eliminating the `√w`
   factor present in general-ROBP INW analyses. Combining this with triangle inequality and
   submultiplicativity gives the quadratic error recursion `λ + 2 α η + η ^ 2`
   (`bilinearBound_inwStepMat_sub_target_perm`).

## Main definitions

* `Cslib.Crypto.PRG.INW.IsDoublyStochastic`: `Prop`-valued structure asserting nonnegativity and
  unit row and column sums for a `w × w` real transition matrix.
* `Cslib.Crypto.PRG.INW.matMul`, `Cslib.Crypto.PRG.INW.matSub`, `Cslib.Crypto.PRG.INW.fnMat`:
  matrix multiplication, entrywise subtraction, and indicator transition matrix of a state map.
* `Cslib.Crypto.PRG.INW.BilinearBoundOnZeroSum`, `Cslib.Crypto.PRG.INW.PreservesLeftZeroSum`:
  `1^⊥`-operator norm bound and left-invariance of `1^⊥`.
* `Cslib.Crypto.PRG.INW.inwStepMat`, `Cslib.Crypto.PRG.INW.expectMat`: expander-coupled
  composition and uniform average of transition-matrix families.

## Main results

* `Cslib.Crypto.PRG.INW.bilinearBoundOnZeroSum_matMul`: submultiplicativity of
  `BilinearBoundOnZeroSum` on `1^⊥`.
* `Cslib.Crypto.PRG.INW.abs_acceptProb_sub_le_of_bilinearBound`: spectral-to-fooling conversion
  yielding acceptance error at most `(√w / 2) * c`.
* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm`: width-free single-step
  permutation expander-mixing composition bound.
* `Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm`: quadratic error recursion
  `G.spectralExpansion + 2 * α * η + η ^ 2` on `1^⊥`.

## Implementation notes

* Transition matrices are represented directly as functions `Fin w → Fin w → ℝ` rather than
  `Matrix (Fin w) (Fin w) ℝ` so that `sum_ring`, `Finset.expect`, and `RotationMap.walk` apply
  without matrix-coercion boilerplate.
* `IsDoublyStochastic` is a `Prop`-valued `structure` with named fields `nonneg`, `row_sum`, and
  `col_sum`, avoiding nested conjunction projections across callers.
* Bijectivity enters `bilinearBound_inwStepMat_sub_expectMat_perm` exclusively through the two
  `ℓ²`-isometry identities `sum_sq_vecMul_fnMat` and `sum_sq_mulVec_fnMat`, which allow
  Cauchy–Schwarz over the `w` intermediate states without incurring a `√w` blowup.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib.RotationMap Finset
open scoped BigOperators

section MatrixOps

variable {w : ℕ}

/-- A real `w × w` matrix (represented as a function `Fin w → Fin w → ℝ`) is doubly stochastic
if all entries are nonnegative and every row and column sums to `1`. -/
structure IsDoublyStochastic (M : Fin w → Fin w → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ M i j
  /-- Every row sums to `1`. -/
  row_sum : ∀ i, ∑ j, M i j = 1
  /-- Every column sums to `1`. -/
  col_sum : ∀ j, ∑ i, M i j = 1

/-- Matrix multiplication on `Fin w → Fin w → ℝ`. -/
@[expose] def matMul (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => ∑ m, A i m * B m j

/-- Entrywise matrix subtraction on `Fin w → Fin w → ℝ`. -/
@[expose] def matSub (A B : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => A i j - B i j

/-- Operator-norm bound `‖M|_{1^⊥}‖_{2→2} ≤ c` expressed directly via the bilinear form on
mean-zero vectors `u, v ∈ 1^⊥`. -/
@[expose] def BilinearBoundOnZeroSum (M : Fin w → Fin w → ℝ) (c : ℝ) : Prop :=
  ∀ u v : Fin w → ℝ, (∑ i, u i = 0) → (∑ j, v j = 0) →
    |∑ i, ∑ j, u i * M i j * v j| ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2)

/-- Predicate stating that left-multiplication `u ↦ uᵀ M` preserves mean-zero vectors. -/
@[expose] def PreservesLeftZeroSum (M : Fin w → Fin w → ℝ) : Prop :=
  ∀ u : Fin w → ℝ, (∑ i, u i = 0) → ∑ j, (∑ i, u i * M i j) = 0

/-- The indicator transition matrix of a state map `h : Fin w → Fin w`. -/
@[expose] def fnMat (h : Fin w → Fin w) : Fin w → Fin w → ℝ :=
  fun i j => if h i = j then 1 else 0

theorem isDoublyStochastic_fnMat {h : Fin w → Fin w} (hh : Function.Bijective h) :
    IsDoublyStochastic (fnMat h) where
  nonneg i j := by by_cases hij : h i = j <;> simp [fnMat, hij]
  row_sum _ := by simp [fnMat]
  col_sum j := by
    obtain ⟨i₀, rfl⟩ := hh.2 j
    simp [fnMat, hh.1.eq_iff]

theorem isDoublyStochastic_matMul {A B : Fin w → Fin w → ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (matMul A B) where
  nonneg i j := sum_nonneg fun m _ => mul_nonneg (hA.nonneg i m) (hB.nonneg m j)
  row_sum i := (sum_comm (f := fun j m => A i m * B m j)).trans <| by
    simp [← mul_sum, hB.row_sum, hA.row_sum]
  col_sum j := (sum_comm (f := fun i m => A i m * B m j)).trans <| by
    simp [← sum_mul, hA.col_sum, hB.col_sum]

theorem preservesLeftZeroSum_of_isDoublyStochastic {M : Fin w → Fin w → ℝ}
    (hM : IsDoublyStochastic M) : PreservesLeftZeroSum M := fun u hu =>
  (sum_comm (f := fun j i => u i * M i j)).trans (by simp [← mul_sum, hM.row_sum, hu])

theorem preservesLeftZeroSum_matSub {A B : Fin w → Fin w → ℝ}
    (hA : PreservesLeftZeroSum A) (hB : PreservesLeftZeroSum B) :
    PreservesLeftZeroSum (matSub A B) := fun u hu => by
  simp only [matSub, mul_sub, sum_sub_distrib, hA u hu, hB u hu, sub_self]

theorem bilinearBoundOnZeroSum_mono {M : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) (hM : BilinearBoundOnZeroSum M c₁) : BilinearBoundOnZeroSum M c₂ :=
  fun u v hu hv => (hM u v hu hv).trans (by gcongr)

theorem bilinearBoundOnZeroSum_zero :
    BilinearBoundOnZeroSum (fun (_ _ : Fin w) => (0 : ℝ)) 0 := fun _ _ _ _ => by simp

theorem bilinearBoundOnZeroSum_add {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hA : BilinearBoundOnZeroSum A c₁) (hB : BilinearBoundOnZeroSum B c₂) :
    BilinearBoundOnZeroSum (fun i j => A i j + B i j) (c₁ + c₂) := fun u v hu hv => by
  simp only [mul_add, add_mul, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hA u v hu hv) (hB u v hu hv))

theorem sqrt_sum_vecMul_sq_le_of_bilinearBound {M : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hpres : PreservesLeftZeroSum M) (hM : BilinearBoundOnZeroSum M c)
    {u : Fin w → ℝ} (hu : ∑ i, u i = 0) :
    Real.sqrt (∑ j, (∑ i, u i * M i j) ^ 2) ≤ c * Real.sqrt (∑ i, u i ^ 2) := by
  let y : Fin w → ℝ := fun j => ∑ i, u i * M i j
  have hform : ∑ j, y j ^ 2 = ∑ i, ∑ j, u i * M i j * y j :=
    (sum_congr rfl fun j _ => sq (y j)).trans (by
      change ∑ j, (∑ i, u i * M i j) * y j = ∑ i, ∑ j, u i * M i j * y j
      sum_ring)
  have hle : Real.sqrt (∑ j, y j ^ 2) ^ 2 ≤
      c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    exact hform.le.trans ((le_abs_self _).trans (hM u y hu (hpres u hu)))
  nlinarith [Real.sqrt_nonneg (∑ j, y j ^ 2), mul_nonneg hc (Real.sqrt_nonneg (∑ i, u i ^ 2))]

/-- Factoring the bilinear form of a matrix product across the intermediate index. -/
private theorem bilinear_matMul (P Q : Fin w → Fin w → ℝ) (u v : Fin w → ℝ) :
    ∑ i, ∑ j, u i * matMul P Q i j * v j =
      ∑ m, (∑ i, u i * P i m) * ∑ j, Q m j * v j := by
  calc ∑ i, ∑ j, u i * matMul P Q i j * v j
      = ∑ i, ∑ m, ∑ j, u i * P i m * (Q m j * v j) := sum_congr rfl fun i _ => by sum_ring [matMul]
    _ = ∑ m, ∑ i, ∑ j, u i * P i m * (Q m j * v j) := sum_comm
    _ = ∑ m, (∑ i, u i * P i m) * ∑ j, Q m j * v j := sum_congr rfl fun m _ => by sum_ring

/-- Submultiplicativity of `BilinearBoundOnZeroSum` on `1^⊥`. -/
theorem bilinearBoundOnZeroSum_matMul {A B : Fin w → Fin w → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpres : PreservesLeftZeroSum A)
    (hA : BilinearBoundOnZeroSum A c₁) (hB : BilinearBoundOnZeroSum B c₂) :
    BilinearBoundOnZeroSum (matMul A B) (c₁ * c₂) := fun u v hu hv => by
  rw [bilinear_matMul]
  simp_rw [mul_sum, ← mul_assoc]
  rw [mul_comm c₁ c₂, mul_assoc c₂ c₁]
  have h2 := sqrt_sum_vecMul_sq_le_of_bilinearBound hc₁ hpres hA hu
  exact (hB _ v (hpres u hu) hv).trans (by gcongr)

/-- Spectral-to-fooling conversion: for two doubly-stochastic matrices `M₁, M₂` whose difference
has `1^⊥`-operator norm at most `c`, any start state `s₀` and accepting predicate `acc` have
acceptance probabilities differing by at most `(√w / 2) * c`. -/
theorem abs_acceptProb_sub_le_of_bilinearBound {M₁ M₂ : Fin w → Fin w → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM₁ : IsDoublyStochastic M₁) (hM₂ : IsDoublyStochastic M₂)
    (hbound : BilinearBoundOnZeroSum (matSub M₁ M₂) c) (s₀ : Fin w) (acc : Fin w → Bool) :
    |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)| ≤
      Real.sqrt w / 2 * c := by
  have : Nonempty (Fin w) := ⟨s₀⟩
  let S : Finset (Fin w) := univ.filter fun j => acc j = true
  let u : Fin w → ℝ := fun i => (if i ∈ ({s₀} : Finset (Fin w)) then (1 : ℝ) else 0) -
    (#({s₀} : Finset (Fin w)) : ℝ) / Fintype.card (Fin w)
  let v : Fin w → ℝ := fun j => (if j ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / Fintype.card (Fin w)
  have hrow (i : Fin w) : ∑ j, matSub M₁ M₂ i j = 0 := by
    simp only [matSub, sum_sub_distrib, hM₁.row_sum, hM₂.row_sum, sub_self]
  have hform : ∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j =
      ∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0) := by
    simp only [v, S, mem_filter, mem_univ, true_and, mul_sub, sum_sub_distrib, ← sum_mul,
      ← mul_sum, hrow, mul_zero, zero_mul, sub_zero]
    rw [sum_comm]
    simp only [u, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, mem_singleton, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, matSub, hM₁.col_sum, hM₂.col_sum, sub_self,
      mul_zero, sub_zero]
  have hsu : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := Real.sqrt_le_one.2 <| by
    dsimp only [u]
    rw [Fintype.sum_sq_boole_mem_sub_card_div_card]
    simp only [card_singleton, Nat.cast_one, one_pow]
    linarith [show (0 : ℝ) ≤ 1 / Fintype.card (Fin w) by positivity]
  have hsv : Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt w / 2 :=
    (Real.sqrt_le_sqrt (Fintype.sum_sq_boole_mem_sub_card_div_card_le S)).trans_eq <| by
      rw [Fintype.card_fin, Real.sqrt_div (Nat.cast_nonneg w), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc |∑ j, (M₁ s₀ j - M₂ s₀ j) * (if acc j = true then (1 : ℝ) else 0)|
      = |∑ i, ∑ j, u i * matSub M₁ M₂ i j * v j| := by rw [hform]
    _ ≤ c * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ j, v j ^ 2) :=
        hbound u v (Fintype.sum_boole_mem_sub_card_div_card _)
          (Fintype.sum_boole_mem_sub_card_div_card _)
    _ ≤ c * 1 * (Real.sqrt w / 2) := by gcongr
    _ = Real.sqrt w / 2 * c := by ring

end MatrixOps

section ExpanderComposition

variable {V D : Type*} [Fintype V] [Fintype D] {w : ℕ}

/-- Expander-coupled single-step composition of two transition-matrix families along `G`. -/
@[expose] noncomputable def inwStepMat (G : RotationMap V D) (A B : V → Fin w → Fin w → ℝ) :
    Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, 𝔼 d, ∑ m, A v i m * B (G.neighbor v d) m j

/-- Uniform average of a family of transition matrices over `V`. -/
@[expose] noncomputable def expectMat (A : V → Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => 𝔼 v, A v i j

theorem isDoublyStochastic_expectMat [Nonempty V] {A : V → Fin w → Fin w → ℝ}
    (hA : ∀ v, IsDoublyStochastic (A v)) :
    IsDoublyStochastic (expectMat A) where
  nonneg i j := expect_nonneg fun v _ => (hA v).nonneg i j
  row_sum i := by
    simp only [expectMat, ← expect_sum_comm, (hA _).row_sum, Fintype.expect_const]
  col_sum j := by
    simp only [expectMat, ← expect_sum_comm, (hA _).col_sum, Fintype.expect_const]

theorem isDoublyStochastic_inwStepMat [Nonempty V] [Nonempty D]
    (G : RotationMap V D) {A B : V → Fin w → Fin w → ℝ}
    (hA : ∀ v, IsDoublyStochastic (A v)) (hB : ∀ v, IsDoublyStochastic (B v)) :
    IsDoublyStochastic (inwStepMat G A B) :=
  isDoublyStochastic_expectMat fun v =>
    isDoublyStochastic_expectMat fun d =>
      isDoublyStochastic_matMul (hA v) (hB (G.neighbor v d))

/-- Expander-mixing bound for a sum of one-step walk covariances across an index type `ι`. -/
private theorem abs_sum_cov_walk_le {ι : Type*} [Fintype ι] [Nonempty D]
    (G : RotationMap V D) (F H : ι → V → ℝ) :
    |∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y))| ≤
      G.spectralExpansion *
        Real.sqrt (∑ m, (𝔼 x, F m x ^ 2 - (𝔼 x, F m x) ^ 2)) *
        Real.sqrt (∑ m, (𝔼 y, H m y ^ 2 - (𝔼 y, H m y) ^ 2)) := by
  have hlam := G.spectralExpansion_nonneg
  have hvar (g : V → ℝ) : 0 ≤ 𝔼 x, g x ^ 2 - (𝔼 x, g x) ^ 2 :=
    sub_nonneg.2 (Finset.sq_expect_le_expect_sq univ g)
  calc |∑ m, (𝔼 x, F m x * G.walk (H m) x - (𝔼 x, F m x) * (𝔼 y, H m y))|
      ≤ ∑ m, G.spectralExpansion * (Real.sqrt (𝔼 x, F m x ^ 2 - (𝔼 x, F m x) ^ 2) *
          Real.sqrt (𝔼 y, H m y ^ 2 - (𝔼 y, H m y) ^ 2)) := (abs_sum_le_sum_abs ..).trans <|
        sum_le_sum fun m _ => abs_le_of_sq_le_sq
          (by simpa [mul_pow, Real.sq_sqrt (hvar _), mul_assoc] using
            G.sq_expect_mul_walk_pow_sub_le 1 (F m) (H m)) (by positivity)
    _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        gcongr
        exact Real.sum_sqrt_mul_sqrt_le univ (fun m => hvar (F m)) (fun m => hvar (H m))

/-- Left multiplication by a permutation indicator matrix preserves `ℓ²` norm. -/
private theorem sum_sq_vecMul_fnMat {f : Fin w → Fin w} (hf : Function.Bijective f)
    (u : Fin w → ℝ) :
    ∑ m, (∑ i, u i * fnMat f i m) ^ 2 = ∑ i, u i ^ 2 := by
  let e := Equiv.ofBijective f hf
  simpa [fnMat, show ∀ i m, f i = m ↔ i = e.symm m from fun _ _ => e.eq_symm_apply.symm] using
    Equiv.sum_comp e.symm (fun i => u i ^ 2)

/-- Right multiplication by a permutation indicator matrix preserves `ℓ²` norm. -/
private theorem sum_sq_mulVec_fnMat {g : Fin w → Fin w} (hg : Function.Bijective g)
    (v : Fin w → ℝ) :
    ∑ m, (∑ j, fnMat g m j * v j) ^ 2 = ∑ j, v j ^ 2 := by
  let e := Equiv.ofBijective g hg
  simpa [fnMat, e] using Equiv.sum_comp e (fun j => v j ^ 2)

/-- Expresses the bilinear form of `inwStepMat G A B - expectMat A * expectMat B` as a sum over
intermediate states `m : Fin w` of expander walk covariances. -/
private theorem bilinear_inwStepMat_sub_expectMat (G : RotationMap V D)
    (A B : V → Fin w → Fin w → ℝ) (u v : Fin w → ℝ) :
    ∑ i, ∑ j, u i * matSub (inwStepMat G A B) (matMul (expectMat A) (expectMat B)) i j * v j =
      ∑ m, (𝔼 x, (∑ i, u i * A x i m) * G.walk (fun y => ∑ j, B y m j * v j) x -
        (𝔼 x, ∑ i, u i * A x i m) * (𝔼 y, ∑ j, B y m j * v j)) := by
  simp only [matSub, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · simp only [inwStepMat, walk_apply, mul_expect, expect_mul, ← expect_sum_comm]
    exact expect_congr rfl fun x _ => expect_congr rfl fun d _ =>
      bilinear_matMul (A x) (B (G.neighbor x d)) u v
  · simp only [matMul, expectMat, mul_sum, sum_mul, expect_mul, mul_expect, ← expect_sum_comm]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
      simpa only [matMul, mul_sum, sum_mul] using bilinear_matMul (A y) (B x) u v

/-- **Width-free single-step permutation expander-mixing bound**:
for any `D`-regular rotation map `G` on `V` and any two families of bijective state maps
`f, g : V → Fin w → Fin w`, the expander-coupled composition `inwStepMat G (fnMat ∘ f) (fnMat ∘ g)`
differs from the independent product `(expectMat (fnMat ∘ f)) * (expectMat (fnMat ∘ g))` by at
most `G.spectralExpansion` in `1^⊥`-operator norm (with zero `√w` factor). -/
theorem bilinearBound_inwStepMat_sub_expectMat_perm [Nonempty D]
    (G : RotationMap V D) (f g : V → Fin w → Fin w)
    (hf : ∀ v, Function.Bijective (f v)) (hg : ∀ v, Function.Bijective (g v)) :
    BilinearBoundOnZeroSum
      (matSub (inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v)))
        (matMul (expectMat (fun v => fnMat (f v))) (expectMat (fun v => fnMat (g v)))))
      G.spectralExpansion := fun u v _ _ => by
  have hlam := G.spectralExpansion_nonneg
  rcases isEmpty_or_nonempty V with hV | hV
  · simpa [matSub, inwStepMat, matMul, expectMat] using
      mul_nonneg (mul_nonneg hlam (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let F : Fin w → V → ℝ := fun m x => ∑ i, u i * fnMat (f x) i m
  let H : Fin w → V → ℝ := fun m y => ∑ j, fnMat (g y) m j * v j
  have hsum_vf : ∑ m, (𝔼 x, F m x ^ 2 - (𝔼 x, F m x) ^ 2) ≤ ∑ i, u i ^ 2 :=
    (sum_le_sum fun m _ => sub_le_self _ (sq_nonneg _)).trans_eq <| by
      rw [← expect_sum_comm]
      simp [F, sum_sq_vecMul_fnMat (hf _)]
  have hsum_vh : ∑ m, (𝔼 y, H m y ^ 2 - (𝔼 y, H m y) ^ 2) ≤ ∑ j, v j ^ 2 :=
    (sum_le_sum fun m _ => sub_le_self _ (sq_nonneg _)).trans_eq <| by
      rw [← expect_sum_comm]
      simp [H, sum_sq_mulVec_fnMat (hg _)]
  rw [bilinear_inwStepMat_sub_expectMat]
  refine (abs_sum_cov_walk_le G F H).trans ?_
  gcongr

/-- **Inductive permutation error recursion on `1^⊥`**: if the left and right ideal transition
matrices `U₁, U₂` contract `1^⊥` by at most `α`, and the child generator averages differ from
`U₁, U₂` by at most `η` on `1^⊥`, then the expander-coupled composition differs from `U₁ U₂` by at
most `G.spectralExpansion + 2 * α * η + η ^ 2`. -/
theorem bilinearBound_inwStepMat_sub_target_perm [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (f g : V → Fin w → Fin w)
    (hf : ∀ v, Function.Bijective (f v)) (hg : ∀ v, Function.Bijective (g v))
    (U₁ U₂ : Fin w → Fin w → ℝ) (hU₁ : IsDoublyStochastic U₁)
    {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hU₁_bd : BilinearBoundOnZeroSum U₁ α) (hU₂_bd : BilinearBoundOnZeroSum U₂ α)
    (hE₁ : BilinearBoundOnZeroSum (matSub (expectMat (fun v => fnMat (f v))) U₁) η)
    (hE₂ : BilinearBoundOnZeroSum (matSub (expectMat (fun v => fnMat (g v))) U₂) η) :
    BilinearBoundOnZeroSum
      (matSub (inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v))) (matMul U₁ U₂))
      (G.spectralExpansion + 2 * α * η + η ^ 2) := by
  set M := inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v))
  set P₁ := expectMat (fun v => fnMat (f v))
  set P₂ := expectMat (fun v => fnMat (g v))
  set E₁ := matSub P₁ U₁
  set E₂ := matSub P₂ U₂
  have hpresU₁ := preservesLeftZeroSum_of_isDoublyStochastic hU₁
  have hpresE₁ := preservesLeftZeroSum_matSub
    (preservesLeftZeroSum_of_isDoublyStochastic
      (isDoublyStochastic_expectMat fun v => isDoublyStochastic_fnMat (hf v)))
    hpresU₁
  have hdecomp : matSub M (matMul U₁ U₂) = fun i j =>
      (matSub M (matMul P₁ P₂) i j + matMul E₁ E₂ i j) +
      (matMul E₁ U₂ i j + matMul U₁ E₂ i j) := by
    funext i j
    sum_ring [matSub, matMul, E₁, E₂]
  rw [hdecomp]
  exact bilinearBoundOnZeroSum_mono (le_of_eq (by ring)) <|
    bilinearBoundOnZeroSum_add
      (bilinearBoundOnZeroSum_add (bilinearBound_inwStepMat_sub_expectMat_perm G f g hf hg)
        (bilinearBoundOnZeroSum_matMul hη hη hpresE₁ hE₁ hE₂))
      (bilinearBoundOnZeroSum_add (bilinearBoundOnZeroSum_matMul hη hα hpresE₁ hE₁ hU₂_bd)
        (bilinearBoundOnZeroSum_matMul hα hη hpresU₁ hU₁_bd hE₂))

end ExpanderComposition

end Cslib.Crypto.PRG.INW
