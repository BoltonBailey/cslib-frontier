/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.GuruswamiSudanHasseJet
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.Linarith

/-!
# Definitions and Canonical Bridges for Folded Reed–Solomon Proximity Gaps

Core parameter structures, folded and multiplicity evaluation maps, polymatroidal nullity
conditions, Guruswami–Wang error parameters, shared elementary helpers, and bridges to
`Cslib.Code.reedSolomon`, `Cslib.Code.hasseJet`, and `hammingDist` for the theory of weighted
polymatroid list decoding and capacity-achieving mutual proximity gaps for Folded Reed–Solomon
(FRS) codes over arbitrary fields.

Univariate multiplicity block evaluation reuses canonical `Cslib.Code.hasseJet`, and finite
product grids use Mathlib's `Fintype.piFinset` directly.

## Main definitions

* `Cslib.Code.FoldedRSProximityGaps.FRSParams`: valid multiplicative folded Reed–Solomon parameter
  tuple `(s, k, γ, D)` over an arbitrary field `F`.
* `Cslib.Code.FoldedRSProximityGaps.frsEval`: folded block evaluation `j ↦ f(γ^j α)`.
* `Cslib.Code.FoldedRSProximityGaps.foldedRS`: the multiplicative folded Reed–Solomon linear code
  as a submodule of `P.D → Fin P.s → F`.
* `Cslib.Code.FoldedRSProximityGaps.frsAgreeSet`, `Cslib.Code.FoldedRSProximityGaps.frsWeightedAgr`,
  `Cslib.Code.FoldedRSProximityGaps.frsList`: block agreement sets, weighted agreements, and
  decoding lists.
* `Cslib.Code.FoldedRSProximityGaps.frsLocalKer`, `Cslib.Code.FoldedRSProximityGaps.multLocalKer`,
  `Cslib.Code.FoldedRSProximityGaps.multAgreeSet`: local evaluation kernels and multiplicity
  agreement sets (reusing `Cslib.Code.hasseJet`).
* `Cslib.Code.FoldedRSProximityGaps.MStar`: sharp double-echelon nullity constant `M*(k, s, d)`.
* `Cslib.Code.FoldedRSProximityGaps.IsHereditarilyBounded`: weighted polymatroid hereditary nullity
  condition.
* `Cslib.Code.FoldedRSProximityGaps.posSub`: real positive part `max ((a : ℝ) - b) 0`.
* `Cslib.Code.FoldedRSProximityGaps.PolyFamily`: `F`-linearly independent multivariate polynomial
  family of total degree `≤ Δ`.
* `Cslib.Code.FoldedRSProximityGaps.evalWordFamily`,
  `Cslib.Code.FoldedRSProximityGaps.evalPolyTuple`,
  `Cslib.Code.FoldedRSProximityGaps.corrAgreeSet`,
  `Cslib.Code.FoldedRSProximityGaps.canonicalList`: correlated specializations and canonical list.
* `Cslib.Code.FoldedRSProximityGaps.gwD1`, `Cslib.Code.FoldedRSProximityGaps.gwD0`,
  `Cslib.Code.FoldedRSProximityGaps.gwDMax`, `Cslib.Code.FoldedRSProximityGaps.gwDZ`,
  `Cslib.Code.FoldedRSProximityGaps.gwBZ`, `Cslib.Code.FoldedRSProximityGaps.sigmaIKS`,
  `Cslib.Code.FoldedRSProximityGaps.errIKS`, `Cslib.Code.FoldedRSProximityGaps.sigmaPts`,
  `Cslib.Code.FoldedRSProximityGaps.errPts`: Guruswami–Wang, IKS, and point-sampling parameters.
* `Cslib.Code.FoldedRSProximityGaps.mlFactor`: multilinear hypercube equality factor.
* `Cslib.Code.FoldedRSProximityGaps.frobNormWord`,
  `Cslib.Code.FoldedRSProximityGaps.frobNormCoeff`: Frobenius-norm RS counterexample words.
* `Cslib.Code.FoldedRSProximityGaps.affDim`: affine-span dimension of a finite subset.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.card_frsAgreeSet_add_hammingDist`: block agreement count plus
  Hamming distance equals `P.D.card`.
* `Cslib.Code.FoldedRSProximityGaps.mem_foldedRS_iff`: characterization of codewords of
  `foldedRS P`.
* `Cslib.Code.FoldedRSProximityGaps.mem_foldedRS_one_iff_reedSolomon`: at folding parameter
  `s = 1`, `foldedRS P` coincides with canonical `Cslib.Code.reedSolomon`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Cslib.Code

/-! ### Core Parameter Structures and Evaluations -/

/-- Valid multiplicative Folded Reed–Solomon parameters over an arbitrary field `F`. -/
structure FRSParams (F : Type*) [Field F] where
  /-- Folding parameter `s ≥ 1`. -/
  s : ℕ
  /-- Message degree bound `k ≥ 1` (polynomials of degree `< k`). -/
  k : ℕ
  /-- Nonzero multiplicative generator `γ ∈ Fˣ`. -/
  γ : F
  /-- Nonempty finite evaluation block-anchor domain `D ⊆ F \ {0}`. -/
  D : Finset F
  /-- Folding parameter is positive. -/
  hs : 1 ≤ s
  /-- Degree bound is positive. -/
  hk : 1 ≤ k
  /-- Generator is nonzero. -/
  hγ : γ ≠ 0
  /-- Evaluation domain is nonempty. -/
  hD : D.Nonempty
  /-- Powers `γ^0, …, γ^{k-1}` are distinct. -/
  hpow : Function.Injective (fun i : Fin k => γ ^ (i : ℕ))
  /-- All folded evaluation points `γ^j α` for `(α, j) ∈ D × Fin s` are distinct. -/
  horb : Function.Injective (fun p : D × Fin s => γ ^ (p.2 : ℕ) * (p.1 : F))
  /-- Zero does not belong to the evaluation domain `D`. -/
  hzero : (0 : F) ∉ D

/-- Folded block evaluation of `f : F[X]` at `α ∈ F`: `j ↦ f(γ^j * α)`. -/
@[expose] def frsEval {F : Type*} [CommSemiring F] (s : ℕ) (γ α : F) (f : F[X]) : Fin s → F :=
  fun j => f.eval (γ ^ (j : ℕ) * α)

/-- Linear evaluation map encoding `Polynomial.degreeLT F P.k` into the folded block space
`P.D → Fin P.s → F`. -/
@[expose] noncomputable def frsEncode {F : Type*} [Field F] (P : FRSParams F) :
    Polynomial.degreeLT F P.k →ₗ[F] (P.D → Fin P.s → F) :=
  (LinearMap.pi fun α : P.D => LinearMap.pi fun j : Fin P.s =>
    Polynomial.leval (P.γ ^ (j : ℕ) * (α : F))).comp (Polynomial.degreeLT F P.k).subtype

/-- The multiplicative Folded Reed–Solomon linear code `foldedRS P ≤ (P.D → Fin P.s → F)`. -/
@[expose] noncomputable def foldedRS {F : Type*} [Field F] (P : FRSParams F) :
    Submodule F (P.D → Fin P.s → F) :=
  LinearMap.range (frsEncode P)

/-- Agreement set of `f` with a folded received word `w`. -/
@[expose] def frsAgreeSet {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    (w : P.D → Fin P.s → F) (f : F[X]) : Finset P.D :=
  Finset.univ.filter (fun α => frsEval P.s P.γ (α : F) f = w α)

/-- Weighted agreement of `f` with a folded received word `w`. -/
@[expose] def frsWeightedAgr {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    (μ : P.D → ℝ) (w : P.D → Fin P.s → F) (f : F[X]) : ℝ :=
  ∑ α ∈ frsAgreeSet P w f, μ α

/-- Decoding list of polynomials of degree `< P.k` with at least `t` block agreements. -/
@[expose] def frsList {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    (w : P.D → Fin P.s → F) (t : ℕ) : Set F[X] :=
  {f | f ∈ Polynomial.degreeLT F P.k ∧ t ≤ (frsAgreeSet P w f).card}

/-- Local kernel of `frsEval` restricted to a subspace `V ≤ F[X]`. -/
@[expose] def frsLocalKer {F : Type*} [Field F] (s : ℕ) (γ α : F) (V : Submodule F F[X]) :
    Submodule F V where
  carrier := {v | frsEval s γ α v.val = 0}
  zero_mem' := by ext j; simp [frsEval]
  add_mem' {a b} ha hb := by
    ext j
    have h1 : (a.val).eval (γ ^ (j : ℕ) * α) = 0 := congr_fun ha j
    have h2 : (b.val).eval (γ ^ (j : ℕ) * α) = 0 := congr_fun hb j
    simp [frsEval, h1, h2]
  smul_mem' c a ha := by
    ext j
    have h1 : (a.val).eval (γ ^ (j : ℕ) * α) = 0 := congr_fun ha j
    simp [frsEval, h1]

/-- Local kernel of canonical univariate multiplicity evaluation `Cslib.Code.hasseJet` restricted
to a subspace `V ≤ F[X]`. -/
@[expose] noncomputable def multLocalKer {F : Type*} [Field F] (s : ℕ) (α : F)
    (V : Submodule F F[X]) : Submodule F V where
  carrier := {v | hasseJet s α v.val = 0}
  zero_mem' := by ext j; simp [hasseJet]
  add_mem' {a b} ha hb := by
    ext j
    have h1 : (Polynomial.hasseDeriv (j : ℕ) a.val).eval α = 0 := congr_fun ha j
    have h2 : (Polynomial.hasseDeriv (j : ℕ) b.val).eval α = 0 := congr_fun hb j
    simp [hasseJet, map_add, h1, h2]
  smul_mem' c a ha := by
    ext j
    have h1 : (Polynomial.hasseDeriv (j : ℕ) a.val).eval α = 0 := congr_fun ha j
    simp [hasseJet, map_smul, h1]

/-- Agreement set of `f` with a univariate multiplicity received word `w`, using canonical
`Cslib.Code.hasseJet`. -/
@[expose] noncomputable def multAgreeSet {F : Type*} [Field F] [DecidableEq F] (s : ℕ)
    (D : Finset F) (w : D → Fin s → F) (f : F[X]) : Finset D :=
  Finset.univ.filter (fun α => hasseJet s (α : F) f = w α)

/-- Sharp double-echelon nullity constant `M*(k, s, d)`. -/
@[expose] noncomputable def MStar (k s d : ℕ) : ℝ :=
  if d = 0 ∨ k = 0 then 0
  else max (((k : ℝ) - 1) / (s : ℝ)) (((k : ℝ) - (d : ℝ)) / ((s : ℝ) - (d : ℝ) + 1))

/-- Hereditary nullity (polymatroid) condition for a weighted subspace family.
The dimension interpretation assumes a finite-dimensional ambient space. On infinite-dimensional
subspaces `Module.finrank` returns zero, so these inequalities do not bound cardinal rank. -/
@[expose] noncomputable def IsHereditarilyBounded {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ) (M : ℝ) : Prop :=
  (∀ α ∈ D, 0 ≤ c α) ∧ 0 ≤ M ∧
  ∀ U : Submodule F V,
    ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) ≤
      M * (Module.finrank F U : ℝ)

/-- Positive part `max (a - b) 0` as a real number. -/
@[expose] noncomputable def posSub (a b : ℕ) : ℝ := max ((a : ℝ) - (b : ℝ)) 0

/-- An `F`-linearly independent family of `p + 1` multivariate polynomials in `ℓ` variables of
total degree at most `Δ`. -/
structure PolyFamily (F : Type*) [Field F] (ℓ p Δ : ℕ) where
  /-- The `p + 1` multivariate polynomials `φ₀, …, φ_p ∈ F[Z₀, …, Z_{ℓ-1}]`. -/
  φ : Fin (p + 1) → MvPolynomial (Fin ℓ) F
  /-- The polynomials are `F`-linearly independent. -/
  lindep : LinearIndependent F φ
  /-- Each polynomial has total degree at most `Δ`. -/
  deg_le : ∀ b, (φ b).totalDegree ≤ Δ

/-- Specialization of a batch of received words along a polynomial family. -/
@[expose] noncomputable def evalWordFamily {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (z : Fin ℓ → F) : P.D → Fin P.s → F :=
  fun α j => ∑ b : Fin (p + 1), MvPolynomial.eval z (Φ.φ b) * u b α j

/-- Specialization of a tuple of degree-`< k` polynomials along a polynomial family. -/
@[expose] noncomputable def evalPolyTuple {F : Type*} [Field F] {ℓ p Δ : ℕ}
    (Φ : PolyFamily F ℓ p Δ) (g : Fin (p + 1) → F[X]) (z : Fin ℓ → F) : F[X] :=
  ∑ b : Fin (p + 1), Polynomial.C (MvPolynomial.eval z (Φ.φ b)) * g b

/-- Correlated agreement set of a tuple `g` with received words `u`. -/
@[expose] def corrAgreeSet {F : Type*} [Field F] [DecidableEq F] {p : ℕ} (P : FRSParams F)
    (u : Fin (p + 1) → P.D → Fin P.s → F) (g : Fin (p + 1) → F[X]) : Finset P.D :=
  Finset.univ.filter (fun α => ∀ b : Fin (p + 1), frsEval P.s P.γ (α : F) (g b) = u b α)

/-- Canonical correlated-agreement list `L*(u, t)`. -/
@[expose] def canonicalList {F : Type*} [Field F] [DecidableEq F] {p : ℕ} (P : FRSParams F)
    (u : Fin (p + 1) → P.D → Fin P.s → F) (t : ℕ) : Set (Fin (p + 1) → F[X]) :=
  {g | (∀ b, g b ∈ Polynomial.degreeLT F P.k) ∧ t ≤ (corrAgreeSet P u g).card}

/-- Guruswami–Wang degree parameter `D₁`. -/
@[expose] def gwD1 (n k s r : ℕ) : ℕ :=
  (n * (s - r + 1) + 1 - k) / (r + 1) + 1

/-- Guruswami–Wang degree parameter `D₀ = D₁ + k - 1`. -/
@[expose] def gwD0 (n k s r : ℕ) : ℕ :=
  gwD1 n k s r + k - 1

/-- Maximum residual subspace dimension `d_max = min (r - 1) k`. -/
@[expose] def gwDMax (k r : ℕ) : ℕ := min (r - 1) k

/-- Symbolic interpolation `Z`-degree bound `d_Z`. -/
@[expose] def gwDZ (n k s r Δ : ℕ) : ℕ :=
  Δ * min (n * (s - r + 1)) (r * gwD1 n k s r)

/-- Single `k × k` Cramer system degree bound `B_Z = k * d_Z + Δ`. -/
@[expose] def gwBZ (n k s r Δ : ℕ) : ℕ :=
  k * gwDZ n k s r Δ + Δ

/-- Iterated-kernel-shrinkage density `σ_IKS(m)`. -/
@[expose] noncomputable def sigmaIKS (n k s r t m : ℕ) : ℝ :=
  ((t : ℝ) ^ m - (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m) / (n : ℝ) ^ m

/-- Iterated-kernel-shrinkage error numerator `E_IKS(m)`. -/
@[expose] noncomputable def errIKS (n k s r t Δ m : ℕ) : ℝ :=
  (k * gwDZ n k s r Δ : ℝ) +
    ((k * gwDZ n k s r Δ + (n - t + 1) * gwBZ n k s r Δ : ℝ)) / sigmaIKS n k s r t m

/-- Point-sampling density `σ_pts`. -/
@[expose] noncomputable def sigmaPts (n k s r t : ℕ) : ℝ :=
  (((s * t : ℝ) - (k : ℝ) + 1) / (s * n : ℝ)) ^ (gwDMax k r)

/-- Point-sampling error numerator `E_pts`. -/
@[expose] noncomputable def errPts (n k s r t Δ : ℕ) : ℝ :=
  (k * gwDZ n k s r Δ : ℝ) +
    ((k * gwDZ n k s r Δ + (n - t + 1) * gwBZ n k s r Δ : ℝ)) / sigmaPts n k s r t

/-- Multilinear equality indicator `eq_b(Z_i)` for `b : Bool`. -/
@[expose] noncomputable def mlFactor {F : Type*} [CommRing F] {ℓ : ℕ} (i : Fin ℓ) (b : Bool) :
    MvPolynomial (Fin ℓ) F :=
  if b then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Frobenius-norm RS counterexample curve `w_z(x) = x^{ℓq} (x + z)^ℓ`. -/
@[expose] def frobNormWord {F : Type*} [Field F] (q ℓ : ℕ) (z x : F) : F :=
  x ^ (ℓ * q) * (x + z) ^ ℓ

/-- Coefficient words `u_i(x) = C(ℓ, i) * x^{ℓq + ℓ - i}` of `frobNormWord`. -/
@[expose] def frobNormCoeff {F : Type*} [Field F] (q ℓ : ℕ) (i : Fin (ℓ + 1)) (x : F) : F :=
  (ℓ.choose (i : ℕ) : F) * x ^ (ℓ * q + ℓ - (i : ℕ))

/-- Affine-span dimension of a finite set `S ⊆ V` over `F`. -/
@[expose] noncomputable def affDim (F : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (S : Finset V) : ℕ :=
  Module.finrank F (vectorSpan F (S : Set V))

/-! ### Canonical Code & Hamming Bridges -/

/-- Block agreement count plus block Hamming distance equals `P.D.card`. -/
theorem card_frsAgreeSet_add_hammingDist {F : Type*} [Field F] [DecidableEq F] (P : FRSParams F)
    (w : P.D → Fin P.s → F) (f : F[X]) :
    (frsAgreeSet P w f).card + hammingDist (fun α : P.D => frsEval P.s P.γ (α : F) f) w =
      P.D.card := by
  have h := card_filter_eq_add_hammingDist (fun α : P.D => frsEval P.s P.γ (α : F) f) w
  simpa only [frsAgreeSet, Fintype.card_coe] using h

/-- Membership in `foldedRS P` characterizes folded evaluations of degree-`< P.k` polynomials. -/
theorem mem_foldedRS_iff {F : Type*} [Field F] (P : FRSParams F) (w : P.D → Fin P.s → F) :
    w ∈ foldedRS P ↔ ∃ f ∈ Polynomial.degreeLT F P.k,
      (fun α : P.D => frsEval P.s P.γ (α : F) f) = w := by
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩

/-- At folding parameter `s = 1`, `foldedRS P` coincides with canonical `Cslib.Code.reedSolomon`
evaluated on `P.D`. -/
theorem mem_foldedRS_one_iff_reedSolomon {F : Type*} [Field F] (P : FRSParams F) (hs1 : P.s = 1)
    (w : P.D → Fin P.s → F) :
    w ∈ foldedRS P ↔
      (fun α : P.D => w α ⟨0, by omega⟩) ∈ reedSolomon (fun α : P.D => (α : F)) P.k := by
  rw [mem_foldedRS_iff, mem_reedSolomon]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, Polynomial.mem_degreeLT.mp hf, ?_⟩
    funext α
    simp [frsEval]
  · rintro ⟨f, hf, hw⟩
    refine ⟨f, Polynomial.mem_degreeLT.mpr hf, ?_⟩
    funext α j
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simpa [frsEval] using congrFun hw α

/-! ### Shared Elementary Lemmas -/

/-- `posSub a b` is always nonnegative. -/
theorem posSub_nonneg (a b : ℕ) : 0 ≤ posSub a b := le_max_right _ _

/-- `posSub a b = 0` when `a ≤ b`. -/
theorem posSub_eq_zero_of_le {a b : ℕ} (h : a ≤ b) : posSub a b = 0 := by
  unfold posSub
  rw [max_eq_right]
  have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
  linarith

/-- `posSub a b = a - b` when `b ≤ a`. -/
theorem posSub_eq_sub_of_ge {a b : ℕ} (h : b ≤ a) : posSub a b = (a : ℝ) - (b : ℝ) := by
  unfold posSub
  rw [max_eq_left]
  have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h
  linarith

/-- Monotonicity of `posSub` in its first argument. -/
theorem posSub_le_posSub {a a' b : ℕ} (h : a ≤ a') : posSub a b ≤ posSub a' b := by
  unfold posSub
  exact max_le_max_right 0 (by have : (a : ℝ) ≤ a' := Nat.cast_le.mpr h; linarith)

/-- Nonnegativity of `MStar k s d` for `1 ≤ s`. -/
theorem MStar_nonneg {k s d : ℕ} (hs : 1 ≤ s) :
    0 ≤ MStar k s d := by
  unfold MStar
  split_ifs with h
  · exact le_rfl
  · push Not at h
    apply le_max_of_le_left
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    exact div_nonneg (by linarith) (le_of_lt hs0)

/-- The per-dimension ratio `(k - u) / (s - u + 1)` is bounded by `MStar k s d` for `1 ≤ u ≤ d`. -/
theorem psi_le_MStar {k s u d : ℕ} (hs : 1 ≤ s) (hu1 : 1 ≤ u) (hud : u ≤ d)
    (hdk : d ≤ k) (hds : d ≤ s) :
    ((k : ℝ) - (u : ℝ)) / ((s : ℝ) - (u : ℝ) + 1) ≤ MStar k s d := by
  unfold MStar
  have hne : ¬ (d = 0 ∨ k = 0) := by omega
  simp only [hne, ↓reduceIte]
  have hsu : (0 : ℝ) < (s : ℝ) - (u : ℝ) + 1 := by
    have : (u : ℝ) ≤ s := Nat.cast_le.mpr (hud.trans hds); linarith
  have hsd : (0 : ℝ) < (s : ℝ) - (d : ℝ) + 1 := by
    have : (d : ℝ) ≤ s := Nat.cast_le.mpr hds; linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  by_cases hks : k ≤ s
  · apply le_max_of_le_left
    rw [div_le_div_iff₀ hsu hs0]
    have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have h2 : (k : ℝ) ≤ s := Nat.cast_le.mpr hks
    nlinarith
  · apply le_max_of_le_right
    rw [div_le_div_iff₀ hsu hsd]
    have h1 : (u : ℝ) ≤ d := Nat.cast_le.mpr hud
    have h2 : (s : ℝ) + 1 ≤ k := by exact_mod_cast (show s + 1 ≤ k by omega)
    nlinarith

/-- Monotonicity of `MStar k s d` in `d`. -/
theorem MStar_mono {k s d1 d2 : ℕ} (hs : 1 ≤ s) (hd12 : d1 ≤ d2)
    (hd2k : d2 ≤ k) (hd2s : d2 ≤ s) :
    MStar k s d1 ≤ MStar k s d2 := by
  by_cases h1 : d1 = 0 ∨ k = 0
  · simp only [MStar, h1, ↓reduceIte]
    exact MStar_nonneg hs
  · have h2 : ¬ (d2 = 0 ∨ k = 0) := by omega
    conv_lhs => unfold MStar; simp only [h1, ↓reduceIte]
    apply max_le
    · unfold MStar; simp only [h2, ↓reduceIte]; exact le_max_left _ _
    · exact psi_le_MStar hs (by omega) hd12 hd2k hd2s

/-- `Polynomial.degreeLT F k` is finite-dimensional of `finrank = k`. -/
theorem degreeLT_finiteDimensional (F : Type*) [Field F] (k : ℕ) :
    FiniteDimensional F (Polynomial.degreeLT F k) ∧
      Module.finrank F (Polynomial.degreeLT F k) = k :=
  ⟨(Polynomial.degreeLTEquiv F k).symm.finiteDimensional,
    by rw [(Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]⟩

/-- `vectorSpan F Lset ≤ degreeLT F k` whenever every `f ∈ Lset` lies in `degreeLT F k`. -/
theorem vectorSpan_le_degreeLT {F : Type*} [Field F] {k : ℕ}
    (Lset : Finset F[X]) (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F k) :
    vectorSpan F (Lset : Set F[X]) ≤ Polynomial.degreeLT F k := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro x ⟨f, hf, g, hg, rfl⟩
  exact (Polynomial.degreeLT F k).sub_mem (hdeg f hf) (hdeg g hg)

/-- Number of roots of a nonzero polynomial in a finset over any integral domain. -/
theorem card_roots_in_finset_le_natDegree {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S : Finset F) (f : F[X]) (hf : f ≠ 0) :
    (S.filter (fun x => f.eval x = 0)).card ≤ f.natDegree := by
  have hsub : (S.filter (fun x => f.eval x = 0)).val ⊆ f.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    exact (Polynomial.mem_roots hf).mpr hx.2
  have hle : (S.filter (fun x => f.eval x = 0)).val ≤ f.roots :=
    (Multiset.le_iff_subset (Finset.nodup _)).mpr hsub
  exact (Multiset.card_le_card hle).trans (Polynomial.card_roots' f)

/-- Evaluation distributes over finite sums of polynomials. -/
theorem poly_eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Evaluating a mapped polynomial `q.map f` at `f x` equals `f (q.eval x)`. -/
theorem poly_eval_map_hom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A[X])
    (x : A) :
    (q.map f).eval (f x) = f (q.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

end Cslib.Code.FoldedRSProximityGaps
