/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded Poincaré Series, Homogeneous Quotients, and Hilbert–Serre Rationality

Unregistered foundational algebraic step infrastructure (`assert_not_exists Real`,
`assert_not_exists Complex`) for graded module lengths, formal Poincaré series in `ℤ⟦X⟧`, induced
canonical `ℕ`-gradings on homogeneous submodules and quotients, finite-length homogeneous pieces
over Artinian base rings, and Hilbert–Serre rationality steps (after `[AtiyahMacdonald1969]` and
`[Matsumura1986]`; bibliographic metadata only—primary books were not inspected locally, so no
chapter, theorem, or page locators are attributed here and no `CslibFrontierResults/` entries are
claimed).

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedLength`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries`: degree-`n` `R`-length and
  formal Hilbert–Poincaré series `∑_{n ≥ 0} ℓ_R(ℳ n) X^n` in `ℤ⟦X⟧`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogSubmodulePiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogQuotPiece`: canonical `ℕ`-gradings induced
  on a homogeneous submodule and its quotient.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedSMul_homogSubmodule`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedSMul_homogQuot`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.decompositionHomogSubmodule`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.decompositionHomogQuot`: induced
  `SetLike.GradedSMul` and `DirectSum.Decomposition` instances on homogeneous submodules and
  quotients.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.finite_gradedPiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.length_gradedPiece_ne_top`: every homogeneous
  piece `ℳ n` of a finitely generated graded module over a finitely generated `ℕ`-graded
  `R`-algebra is finitely generated and has finite `R`-length when `R` is Artinian.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_eq_add_of_homogSubmodule`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_smul_exact_eq`: Poincaré series
  additivity for homogeneous submodules and multiplication by homogeneous elements.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_serre_poincareSeries`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_serre_of_finiteType`: unregistered
  foundational Hilbert–Serre rationality steps `(∏ i, (1 - X ^ k i)) * P(M, X) ∈ ℤ[X]` over
  Artinian base rings (using `Module.length R` as the Artinian-base analogue of `dim_k`, specialized
  to `R := 𝒜 0` in `hilbert_serre_of_finiteType`; after `[AtiyahMacdonald1969]` and
  `[Matsumura1986]`).

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969]
  (bibliographic metadata only).
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986] (bibliographic metadata only).
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel

open scoped BigOperators DirectSum Pointwise

/-! ### 1. Graded pieces, lengths, Poincaré series, and homogeneous exact sequences -/

section LengthAndSeries

/-- The finite `R`-module length of the `n`-th homogeneous piece `ℳ n` (junk `0` when infinite). -/
def gradedLength (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) : ℕ :=
  (Module.length R (ℳ n)).toNat

/-- Equational lemma for `gradedLength`. -/
theorem gradedLength_eq (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    gradedLength R ℳ n = (Module.length R (ℳ n)).toNat := by
  rfl

/-- The formal Hilbert–Poincaré series `∑_{n ≥ 0} ℓ_R(ℳ n) X^n` in `PowerSeries ℤ`. -/
def poincareSeries (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (gradedLength R ℳ n : ℤ)

/-- The coefficient of `X ^ n` in `poincareSeries R ℳ` is `gradedLength R ℳ n`. -/
@[simp]
theorem poincareSeries_coeff (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    PowerSeries.coeff n (poincareSeries R ℳ) = (gradedLength R ℳ n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Every coefficient of `poincareSeries R ℳ` is nonnegative. -/
theorem poincareSeries_coeff_nonneg (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (poincareSeries R ℳ) := by
  simp only [poincareSeries_coeff, Nat.cast_nonneg]

/-- A subsingleton homogeneous piece has `gradedLength` equal to `0`. -/
theorem gradedLength_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) (n : ℕ) [Subsingleton (ℳ n)] :
    gradedLength R ℳ n = 0 := by
  simp only [gradedLength_eq, Module.length_eq_zero, ENat.toNat_zero]

/-- A subsingleton graded module has Poincaré series `0`. -/
theorem poincareSeries_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) [Subsingleton M] :
    poincareSeries R ℳ = 0 := by
  ext n
  have : Subsingleton (ℳ n) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  simp only [poincareSeries_coeff, gradedLength_eq_zero_of_subsingleton, Nat.cast_zero, map_zero]

/-- An `R`-linear equivalence on homogeneous degree-`n` pieces preserves `gradedLength`. -/
theorem gradedLength_eq_of_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ℕ → Submodule R M} {𝒩 : ℕ → Submodule R N} {n : ℕ}
    (e : ℳ n ≃ₗ[R] 𝒩 n) :
    gradedLength R ℳ n = gradedLength R 𝒩 n := by
  simp only [gradedLength_eq, e.length_eq]

/-- `gradedLength` is additive on short exact sequences of finite-length homogeneous pieces. -/
theorem gradedLength_eq_add_of_exact {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    {ℳ' : ℕ → Submodule R M'} {ℳ : ℕ → Submodule R M} {ℳ'' : ℕ → Submodule R M''} {n : ℕ}
    (f : ℳ' n →ₗ[R] ℳ n) (g : ℳ n →ₗ[R] ℳ'' n)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfin' : Module.length R (ℳ' n) ≠ ⊤) (hfin'' : Module.length R (ℳ'' n) ≠ ⊤) :
    gradedLength R ℳ n = gradedLength R ℳ' n + gradedLength R ℳ'' n := by
  simp only [gradedLength_eq, Module.length_eq_add_of_exact f g hf hg hfg]
  exact ENat.toNat_add hfin' hfin''

end LengthAndSeries

section FiniteLengthPieces

private lemma submodule_eq_top_of_smul_mem {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (W : Submodule R M) (hx_stab : ∀ i, ∀ w ∈ W, x i • w ∈ W)
    {U : Set M} (hUW : U ⊆ W) (hU : Submodule.span A U = ⊤) :
    W = ⊤ := by
  let S : Subalgebra R A :=
    { carrier := { a : A | ∀ w ∈ W, a • w ∈ W }
      mul_mem' := fun ha hb w hw => by rw [mul_smul]; exact ha _ (hb _ hw)
      one_mem' := fun w hw => by rwa [one_smul]
      add_mem' := fun ha hb w hw => by rw [add_smul]; exact W.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by rw [zero_smul]; exact W.zero_mem
      algebraMap_mem' := fun r w hw => by rw [algebraMap_smul]; exact W.smul_mem r hw }
  have htop : (⊤ : Subalgebra R A) ≤ S :=
    hx_gen ▸ Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hx_stab i)
  let W' : Submodule A M :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun a m hm => htop trivial m hm }
  have hW' : W' = ⊤ := eq_top_iff.mpr (hU ▸ Submodule.span_le.mpr hUW)
  exact eq_top_iff.mpr fun m _ => show m ∈ W' from hW' ▸ trivial

private lemma exists_homog_generators {R A M : Type*} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [Module.Finite A M] :
    ∃ T : Finset (ℕ × M), (∀ p ∈ T, p.2 ∈ ℳ p.1) ∧
      Submodule.span A (Prod.snd '' (T : Set (ℕ × M))) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
  let T : Finset (ℕ × M) :=
    S.biUnion fun m => (DirectSum.decompose ℳ m).support.image fun d =>
      (d, (DirectSum.decompose ℳ m d : M))
  refine ⟨T, ?_, ?_⟩
  · intro p hp
    simp only [T, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨m, _, d, _, rfl⟩ := hp
    exact (DirectSum.decompose ℳ m d).property
  · rw [eq_top_iff, ← hS, Submodule.span_le]
    intro m hm
    rw [← DirectSum.sum_support_decompose ℳ m]
    refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
    exact ⟨(d, (DirectSum.decompose ℳ m d : M)),
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩), rfl⟩

private lemma span_monomial_smul_generators_eq_top {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (T : Finset (ℕ × M)) (hT_span : Submodule.span A (Prod.snd '' (T : Set (ℕ × M))) = ⊤) :
    Submodule.span R { w : M | ∃ (e : Fin s → ℕ) (p : ℕ × M),
      p ∈ T ∧ w = (∏ i : Fin s, x i ^ e i) • p.2 } = ⊤ := by
  classical
  let W : Submodule R M := Submodule.span R { w : M | ∃ (e : Fin s → ℕ) (p : ℕ × M),
    p ∈ T ∧ w = (∏ i : Fin s, x i ^ e i) • p.2 }
  refine submodule_eq_top_of_smul_mem x hx_gen W (fun i w hw => ?_)
    (by rintro _ ⟨p, hp, rfl⟩; exact Submodule.subset_span ⟨0, p, hp, by simp⟩) hT_span
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e, p, hpT, rfl⟩ := h
    have hprod : x i * ∏ j : Fin s, x j ^ e j =
        ∏ j : Fin s, x j ^ Function.update e i (e i + 1) j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ e j) (Finset.mem_univ i),
        ← mul_assoc, ← pow_succ',
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (x i ^ (e i + 1) * ·) (Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [smul_smul, hprod]
    exact Submodule.subset_span ⟨Function.update e i (e i + 1), p, hpT, rfl⟩
  | zero => rw [smul_zero]; exact W.zero_mem
  | add _ _ _ _ hu hv => rw [smul_add]; exact W.add_mem hu hv
  | smul r _ _ hu => rw [smul_comm]; exact W.smul_mem r hu

private def gradedProj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] (n : ℕ) : M →ₗ[R] ℳ n :=
  (DirectSum.component R ℕ (fun i => ℳ i) n).comp (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

private lemma gradedProj_apply_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] {n : ℕ} (z : ℳ n) :
    gradedProj ℳ n z.val = z :=
  Subtype.ext (DirectSum.decompose_of_mem_same ℳ z.property)

private lemma gradedProj_apply_ne {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] {d n : ℕ} (hdn : d ≠ n)
    {w : M} (hw : w ∈ ℳ d) :
    gradedProj ℳ n w = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne ℳ hw hdn)

/-- Every homogeneous piece `ℳ n` of a finitely generated graded module over a finitely generated
`ℕ`-graded `R`-algebra is finitely generated over `R`. -/
theorem finite_gradedPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) (n : ℕ) :
    Module.Finite R (ℳ n) := by
  classical
  obtain ⟨T, hT_hom, hT_span⟩ := exists_homog_generators (A := A) ℳ
  let E : Finset (Fin s → ℕ) :=
    (Finset.univ : Finset (Fin s → Fin (n + 1))).image fun f i => (f i).val
  let G : Finset (ℳ n) :=
    ((E ×ˢ T).filter fun p => ∑ i : Fin s, p.1 i * k i + p.2.1 = n).image fun p =>
      gradedProj ℳ n ((∏ i : Fin s, x i ^ p.1 i) • p.2.2)
  refine ⟨⟨G, eq_top_iff.mpr fun z _ => ?_⟩⟩
  have htop := span_monomial_smul_generators_eq_top x hx_gen T hT_span
  have hz_map := Submodule.mem_map_of_mem (f := gradedProj ℳ n)
    (htop ▸ (Submodule.mem_top : z.val ∈ (⊤ : Submodule R M)))
  rw [gradedProj_apply_mem, Submodule.map_span] at hz_map
  refine Submodule.span_le.mpr (fun y hy => ?_) hz_map
  obtain ⟨w, ⟨e, p, hpT, rfl⟩, rfl⟩ := hy
  by_cases hdeg : ∑ i : Fin s, e i * k i + p.1 = n
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(e, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hpT⟩, hdeg⟩, rfl⟩))
    refine Finset.mem_image.mpr ⟨fun i => ⟨e i, ?_⟩, Finset.mem_univ _, rfl⟩
    have := Finset.single_le_sum (f := fun j => e j * k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have := Nat.mul_le_mul_left (e i) (hk i)
    omega
  · have hw_mem : (∏ i : Fin s, x i ^ e i) • p.2 ∈ ℳ (∑ i : Fin s, e i * k i + p.1) :=
      SetLike.GradedSMul.smul_mem
        (by simpa only [smul_eq_mul] using
          SetLike.prod_pow_mem_graded 𝒜 k x (F := Finset.univ) e fun i _ => hx_hom i)
        (hT_hom p hpT)
    rw [gradedProj_apply_ne ℳ hdeg hw_mem]
    exact Submodule.zero_mem _

/-- Every homogeneous piece `ℳ n` has finite `R`-module length when `R` is Artinian. -/
theorem length_gradedPiece_ne_top {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) (n : ℕ) :
    Module.length R (ℳ n) ≠ ⊤ := by
  have : Module.Finite R (ℳ n) := finite_gradedPiece 𝒜 ℳ x k hk hx_hom hx_gen n
  exact Module.length_ne_top

private lemma gradedPiece_subsingleton_of_annihilated {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [Module.Finite A M]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (hann : ∀ i : Fin s, ∀ w : M, x i • w = 0) :
    ∃ N : ℕ, ∀ n ≥ N, Subsingleton (ℳ n) := by
  classical
  obtain ⟨T, hT_hom, hT_span⟩ := exists_homog_generators (A := A) ℳ
  let W : Submodule R M := Submodule.span R (Prod.snd '' (T : Set (ℕ × M)))
  have hW : W = ⊤ := submodule_eq_top_of_smul_mem x hx_gen W
    (fun i w _ => by rw [hann i w]; exact W.zero_mem) Submodule.subset_span hT_span
  refine ⟨T.sup Prod.fst + 1, fun n hn => ⟨fun z₁ z₂ => ?_⟩⟩
  have hz0 : ∀ z : ℳ n, z = 0 := fun z => by
    have hz_map := Submodule.mem_map_of_mem (f := gradedProj ℳ n) (hW.symm ▸ trivial : (z : M) ∈ W)
    rw [gradedProj_apply_mem, Submodule.map_span] at hz_map
    have hbot : Submodule.span R (gradedProj ℳ n '' (Prod.snd '' (T : Set (ℕ × M)))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨_, ⟨p, hpT, rfl⟩, rfl⟩
      have hp_lt : p.1 < n := (Finset.le_sup hpT).trans_lt (Nat.lt_of_succ_le hn)
      exact gradedProj_apply_ne ℳ hp_lt.ne (hT_hom p hpT)
    exact (Submodule.mem_bot R).mp (hbot ▸ hz_map)
  exact (hz0 z₁).trans (hz0 z₂).symm

end FiniteLengthPieces

section HomogSubAndQuot

/-- The `n`-th homogeneous piece `(ℳ n).comap N.subtype` of a homogeneous submodule `N ≤ M`. -/
def homogSubmodulePiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) : Submodule R N :=
  (ℳ n).comap (N.restrictScalars R).subtype

/-- The `n`-th homogeneous piece `(ℳ n).map N.mkQ` of the quotient `M ⧸ N`. -/
def homogQuotPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) : Submodule R (M ⧸ N) :=
  (ℳ n).map (N.mkQ.restrictScalars R)

/-- Membership characterization for `homogSubmodulePiece ℳ N n`. -/
theorem mem_homogSubmodulePiece_iff {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) (x : N) :
    x ∈ homogSubmodulePiece ℳ N n ↔ (x : M) ∈ ℳ n :=
  Iff.rfl

/-- Membership characterization for `homogQuotPiece ℳ N n`. -/
theorem mem_homogQuotPiece_iff {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) (q : M ⧸ N) :
    q ∈ homogQuotPiece ℳ N n ↔ ∃ m ∈ ℳ n, Submodule.Quotient.mk m = q :=
  Submodule.mem_map

/-- The degree-`k` component of a finite sum of homogeneous elements `f i ∈ ℳ (deg i)` equals
`∑ i ∈ s, if deg i = k then f i else 0`. -/
theorem decompose_sum_of_mem {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] (s : Finset ι) (f : ι → M)
    (deg : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ ℳ (deg i)) (k : ℕ) :
    (DirectSum.decompose ℳ (∑ i ∈ s, f i) k : M) =
      ∑ i ∈ s, if deg i = k then f i else 0 := by
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with hik
  · subst hik; exact DirectSum.decompose_of_mem_same ℳ (hf i hi)
  · exact DirectSum.decompose_of_mem_ne ℳ (hf i hi) hik

private lemma isInternal_homogSubmodulePiece {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.IsInternal (homogSubmodulePiece ℳ N) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro d hd
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hd
    have hval : (∑ n ∈ d.support, ((d n : N) : M)) = 0 := by
      simpa only [Submodule.coe_sum, ZeroMemClass.coe_zero] using congrArg Subtype.val hd
    refine DirectSum.ext fun k => Subtype.ext (Subtype.ext ?_)
    have hproj := congrArg (fun w => (DirectSum.decompose ℳ w k : M)) hval
    rw [decompose_sum_of_mem ℳ d.support (fun n => ((d n : N) : M)) (fun n => n)
        (fun n _ => (d n).property) k, Finset.sum_ite_eq',
      DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hproj
    by_cases hk : k ∈ d.support
    · simpa only [hk, ↓reduceIte, DirectSum.zero_apply, ZeroMemClass.coe_zero] using hproj
    · simp [DFinsupp.notMem_support_iff.mp hk]
  · intro x
    refine ⟨∑ n ∈ (DirectSum.decompose ℳ x.val).support,
      DirectSum.of (fun i => homogSubmodulePiece ℳ N i) n
        ⟨⟨(DirectSum.decompose ℳ x.val n : M), hN n x.property⟩,
          (DirectSum.decompose ℳ x.val n).property⟩, Subtype.ext ?_⟩
    rw [map_sum, Submodule.coe_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose ℳ x.val]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [DirectSum.coeAddMonoidHom_of]

open Classical in
/-- `DirectSum.Decomposition` induced on a homogeneous submodule `N ≤ M`. -/
@[instance_reducible]
def decompositionHomogSubmodule {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.Decomposition (homogSubmodulePiece ℳ N) :=
  (isInternal_homogSubmodulePiece ℳ N hN).chooseDecomposition

/-- Graded scalar multiplication induced on a submodule `N ≤ M`. -/
instance gradedSMul_homogSubmodule {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule A M) :
    SetLike.GradedSMul 𝒜 (homogSubmodulePiece ℳ N) where
  smul_mem _ _ _ _ ha hm := SetLike.GradedSMul.smul_mem (B := ℳ) ha hm

private lemma isInternal_homogQuotPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.IsInternal (homogQuotPiece ℳ N) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro d hd
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hd
    choose m hm_piece hm_mk using fun n => (d n).property
    have hsum_mem : (∑ n ∈ d.support, m n) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N]
      change N.mkQ (∑ n ∈ d.support, m n) = 0
      rw [map_sum]
      calc ∑ n ∈ d.support, N.mkQ (m n)
          = ∑ n ∈ d.support, (d n : M ⧸ N) := Finset.sum_congr rfl fun n _ => hm_mk n
        _ = 0 := hd
    refine DirectSum.ext fun k => Subtype.ext ?_
    simp only [DirectSum.zero_apply]
    rw [ZeroMemClass.coe_zero]
    by_cases hk : k ∈ d.support
    · rw [← hm_mk k]
      change Submodule.Quotient.mk (m k) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hcomp := hN k hsum_mem
      rw [decompose_sum_of_mem ℳ d.support m (fun n => n) (fun n _ => hm_piece n) k,
        Finset.sum_ite_eq'] at hcomp
      simp only [hk, ↓reduceIte] at hcomp
      exact hcomp
    · rw [DFinsupp.notMem_support_iff] at hk
      simp only [hk, ZeroMemClass.coe_zero]
  · refine N.mkQ_surjective.forall.mpr fun m => ?_
    refine ⟨∑ n ∈ (DirectSum.decompose ℳ m).support,
      DirectSum.of (fun i => homogQuotPiece ℳ N i) n
        ⟨N.mkQ (DirectSum.decompose ℳ m n : M),
          ⟨(DirectSum.decompose ℳ m n : M), (DirectSum.decompose ℳ m n).property, rfl⟩⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose ℳ m]
    change (∑ n ∈ (DirectSum.decompose ℳ m).support, _) = N.mkQ _
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _

open Classical in
/-- `DirectSum.Decomposition` induced on the quotient `M ⧸ N` by a homogeneous submodule `N`. -/
@[instance_reducible]
def decompositionHomogQuot {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.Decomposition (homogQuotPiece ℳ N) :=
  (isInternal_homogQuotPiece ℳ N hN).chooseDecomposition

/-- Graded scalar multiplication induced on the quotient `M ⧸ N`. -/
instance gradedSMul_homogQuot {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule A M) :
    SetLike.GradedSMul 𝒜 (homogQuotPiece ℳ N) where
  smul_mem := by
    rintro _ _ a _ ha ⟨m, hm, rfl⟩
    exact ⟨a • m, SetLike.GradedSMul.smul_mem (B := ℳ) ha hm, N.mkQ.map_smul a m⟩

private lemma gradedLength_eq_add_homogSubmodule_homogQuot {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ)
    (hfin : Module.length R (ℳ n) ≠ ⊤) :
    gradedLength R ℳ n =
      gradedLength R (homogSubmodulePiece ℳ N) n + gradedLength R (homogQuotPiece ℳ N) n := by
  let incl : homogSubmodulePiece ℳ N n →ₗ[R] ℳ n :=
    ((N.restrictScalars R).subtype.comp (homogSubmodulePiece ℳ N n).subtype).codRestrict
      (ℳ n) fun x => x.property
  let proj : ℳ n →ₗ[R] homogQuotPiece ℳ N n :=
    ((N.mkQ.restrictScalars R).comp (ℳ n).subtype).codRestrict
      (homogQuotPiece ℳ N n) fun x => ⟨x.val, x.property, rfl⟩
  have hinj : Function.Injective incl := fun a b h => by
    have h' : (a.val : M) = (b.val : M) := congrArg (fun x : ℳ n => (x : M)) h
    exact Subtype.ext (Subtype.ext h')
  have hsurj : Function.Surjective proj := by
    rintro ⟨q, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, Subtype.ext rfl⟩
  have hex : Function.Exact incl proj := by
    rw [LinearMap.exact_iff]
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change (Submodule.Quotient.mk x : M ⧸ N) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hxN => ⟨⟨⟨x, hxN⟩, hx⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨y, hyN⟩, _⟩, hyx⟩
    exact hyx ▸ hyN
  have hfin_sub : Module.length R (homogSubmodulePiece ℳ N n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Module.length_le_of_injective incl hinj)
  have hfin_quot : Module.length R (homogQuotPiece ℳ N n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Module.length_le_of_surjective proj hsurj)
  exact gradedLength_eq_add_of_exact incl proj hinj hsurj hex hfin_sub hfin_quot

/-- Poincaré series additivity for a homogeneous submodule `N ≤ M` and its quotient `M ⧸ N`. -/
theorem poincareSeries_eq_add_of_homogSubmodule {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ =
      poincareSeries R (homogSubmodulePiece ℳ N) + poincareSeries R (homogQuotPiece ℳ N) := by
  ext n
  simp only [poincareSeries_coeff, map_add, gradedLength_eq_add_homogSubmodule_homogQuot ℳ N n
    (hfin n), Nat.cast_add]

private lemma decompose_smul_eq_ite {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (x : M) (m : ℕ) :
    (DirectSum.decompose ℳ (y • x) m : M) =
      if d ≤ m then y • (DirectSum.decompose ℳ x (m - d) : M) else 0 := by
  classical
  have hsum : y • x = ∑ i ∈ (DirectSum.decompose ℳ x).support,
      y • (DirectSum.decompose ℳ x i : M) := by
    rw [← Finset.smul_sum, DirectSum.sum_support_decompose ℳ x]
  rw [hsum, decompose_sum_of_mem ℳ _ (fun i => y • (DirectSum.decompose ℳ x i : M)) (d + ·)
    (fun i _ => SetLike.GradedSMul.smul_mem hy (DirectSum.decompose ℳ x i).property) m]
  split_ifs with hdm
  · have hite : ∀ i, (if d + i = m then y • (DirectSum.decompose ℳ x i : M) else 0) =
        if i = m - d then y • (DirectSum.decompose ℳ x (m - d) : M) else 0 := fun i => by
      rcases eq_or_ne i (m - d) with rfl | hne
      · simp [Nat.add_sub_cancel' hdm]
      · simp [show d + i ≠ m by omega, hne]
    rw [Finset.sum_congr rfl fun i _ => hite i, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero, smul_zero]
  · exact Finset.sum_eq_zero fun i _ => by split_ifs with heq <;> [omega; rfl]

private lemma decompose_smul_add {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (x : M) (n : ℕ) :
    (DirectSum.decompose ℳ (y • x) (d + n) : M) = y • (DirectSum.decompose ℳ x n : M) := by
  have h := decompose_smul_eq_ite 𝒜 ℳ hy x (d + n)
  simp only [Nat.le_add_right, ite_true] at h
  exact h.trans (congrArg (fun k => y • (DirectSum.decompose ℳ x k : M))
    (Nat.add_sub_cancel_left d n))

private lemma isHomogeneous_ker_lsmul {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) :
    (LinearMap.ker (LinearMap.lsmul A M y)).IsHomogeneous ℳ := by
  intro k m hm
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hm ⊢
  have hdec := decompose_smul_add 𝒜 ℳ hy m k
  rw [hm, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hdec
  exact hdec.symm

/-- Left multiplication by a homogeneous element `y ∈ 𝒜 d` has homogeneous image in `M`. -/
theorem isHomogeneous_range_lsmul {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) :
    (LinearMap.range (LinearMap.lsmul A M y)).IsHomogeneous ℳ := by
  rintro n _ ⟨m, rfl⟩
  rw [LinearMap.lsmul_apply, decompose_smul_eq_ite 𝒜 ℳ hy m n]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact Submodule.zero_mem _

private lemma homogSubmodulePiece_range_lsmul_lt {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d m : ℕ} (hmd : m < d) {y : A} (hy : y ∈ 𝒜 d) :
    Subsingleton (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) m) := by
  have hz0 : ∀ z : homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) m, z = 0 := by
    rintro ⟨⟨w, x, hxw⟩, hwm⟩
    refine Subtype.ext (Subtype.ext ?_)
    have hdec := decompose_smul_eq_ite 𝒜 ℳ hy x m
    have hwm' : w ∈ ℳ m := hwm
    simp only [not_le_of_gt hmd, ite_false] at hdec
    rw [← LinearMap.lsmul_apply, hxw, DirectSum.decompose_of_mem_same ℳ hwm'] at hdec
    exact hdec
  exact ⟨fun a b => (hz0 a).trans (hz0 b).symm⟩

private lemma lsmul_graded_surj {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (n : ℕ) :
    Function.Surjective
      (({ toFun := fun z : ℳ n => ⟨y • z.val, z.val, rfl⟩
          map_add' := fun a b => Subtype.ext (smul_add y a.val b.val)
          map_smul' := fun r a => Subtype.ext (smul_comm y r a.val) } :
          ℳ n →ₗ[R] LinearMap.range (LinearMap.lsmul A M y)).codRestrict
        (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) (d + n))
        fun z => SetLike.GradedSMul.smul_mem hy z.property) := by
  rintro ⟨⟨w, x, hxw⟩, hwm⟩
  refine ⟨DirectSum.decompose ℳ x n, Subtype.ext (Subtype.ext ?_)⟩
  have hdec := decompose_smul_add 𝒜 ℳ hy x n
  have hwm' : w ∈ ℳ (d + n) := hwm
  rw [← LinearMap.lsmul_apply, hxw, DirectSum.decompose_of_mem_same ℳ hwm'] at hdec
  exact hdec.symm

private lemma gradedLength_smul_add_eq {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (n : ℕ)
    (hfin_n : Module.length R (ℳ n) ≠ ⊤)
    (hfin_dn : Module.length R (ℳ (d + n)) ≠ ⊤) :
    (gradedLength R ℳ (d + n) : ℤ) - gradedLength R ℳ n =
      (gradedLength R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) (d + n) : ℤ) -
        gradedLength R (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M y))) n := by
  let K := LinearMap.ker (LinearMap.lsmul A M y)
  let Ry := LinearMap.range (LinearMap.lsmul A M y)
  let f : ℳ n →ₗ[R] Ry :=
    { toFun := fun z => ⟨y • z.val, z.val, rfl⟩
      map_add' := fun a b => Subtype.ext (smul_add y a.val b.val)
      map_smul' := fun r a => Subtype.ext (smul_comm y r a.val) }
  let g : ℳ n →ₗ[R] homogSubmodulePiece ℳ Ry (d + n) :=
    f.codRestrict (homogSubmodulePiece ℳ Ry (d + n)) fun z =>
      SetLike.GradedSMul.smul_mem hy z.property
  let inclK : homogSubmodulePiece ℳ K n →ₗ[R] ℳ n :=
    ((K.restrictScalars R).subtype.comp (homogSubmodulePiece ℳ K n).subtype).codRestrict
      (ℳ n) fun x => x.property
  have hinjK : Function.Injective inclK := fun a b h => by
    have h' : (a.val : M) = (b.val : M) := congrArg (fun x : ℳ n => (x : M)) h
    exact Subtype.ext (Subtype.ext h')
  have hsurj_g : Function.Surjective g := lsmul_graded_surj 𝒜 ℳ hy n
  have hex : Function.Exact inclK g := by
    rw [LinearMap.exact_iff]
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change y • x = 0 ↔ ∃ z : homogSubmodulePiece ℳ K n, (z.val : M) = x
    refine ⟨fun hxK => ⟨⟨⟨x, hxK⟩, hx⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨w, hwK⟩, _⟩, rfl⟩
    exact hwK
  have hfinK : Module.length R (homogSubmodulePiece ℳ K n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_n (Module.length_le_of_injective inclK hinjK)
  have hfinR : Module.length R (homogSubmodulePiece ℳ Ry (d + n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_n (Module.length_le_of_surjective g hsurj_g)
  have hlen : gradedLength R ℳ n =
      gradedLength R (homogSubmodulePiece ℳ K) n +
        gradedLength R (homogSubmodulePiece ℳ Ry) (d + n) := by
    simp only [gradedLength_eq, Module.length_eq_add_of_exact inclK g hinjK hsurj_g hex]
    exact ENat.toNat_add hfinK hfinR
  have h2 := gradedLength_eq_add_homogSubmodule_homogQuot ℳ Ry (d + n) hfin_dn
  dsimp only [K, Ry] at hlen h2
  omega

/-- Exact Hilbert–Serre step identity for homogeneous multiplication by `y ∈ 𝒜 d`:
`(1 - X^d) * P(M, X) = P(M / yM, X) - X^d * P(ker(y • ·), X)`. -/
theorem poincareSeries_smul_exact_eq {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * poincareSeries R ℳ =
      poincareSeries R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) -
        (PowerSeries.X : PowerSeries ℤ) ^ d *
          poincareSeries R (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M y))) := by
  ext m
  rw [sub_mul, one_mul, map_sub, map_sub,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hm : d ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, poincareSeries_coeff]
    exact gradedLength_smul_add_eq 𝒜 ℳ hy n (hfin n) (hfin (d + n))
  · have hlt : m < d := Nat.lt_of_not_le hm
    simp only [hm, ↓reduceIte, sub_zero, poincareSeries_coeff]
    have := homogSubmodulePiece_range_lsmul_lt 𝒜 ℳ hlt hy
    have hadd := gradedLength_eq_add_homogSubmodule_homogQuot ℳ
      (LinearMap.range (LinearMap.lsmul A M y)) m (hfin m)
    rw [gradedLength_eq_zero_of_subsingleton R
      (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) m, zero_add] at hadd
    exact congrArg Nat.cast hadd

end HomogSubAndQuot

/-! ### 2. Foundational Hilbert–Serre rationality steps -/

section HilbertSerre

private lemma hilbert_serre_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    [Module.Finite A M] (hann : ∀ i : Fin s, ∀ w : M, x i • w = 0) :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
      (∏ _i : Fin 0, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 0)) * poincareSeries R ℳ := by
  obtain ⟨N, hN⟩ := gradedPiece_subsingleton_of_annihilated ℳ x hx_gen hann
  refine ⟨∑ n ∈ Finset.range N, Polynomial.monomial n (gradedLength R ℳ n : ℤ), ?_⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  ext n
  rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_range, poincareSeries_coeff]
  split_ifs with hn
  · rfl
  · have := hN n (not_lt.mp hn)
    rw [gradedLength_eq_zero_of_subsingleton, Nat.cast_zero]

private lemma hilbert_serre_ann_ker_quot {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {s m : ℕ} (x : Fin s → A) (idx : Fin s)
    (hidx_eq : idx.val = m) (hann : ∀ i : Fin s, m + 1 ≤ i.val → ∀ w : M, x i • w = 0) :
    (∀ i : Fin s, m ≤ i.val → ∀ w : LinearMap.ker (LinearMap.lsmul A M (x idx)), x i • w = 0) ∧
      (∀ i : Fin s, m ≤ i.val →
        ∀ w : M ⧸ LinearMap.range (LinearMap.lsmul A M (x idx)), x i • w = 0) := by
  refine ⟨fun i hi w => Subtype.ext ?_, fun i hi w => ?_⟩
  · rcases Nat.eq_or_lt_of_le hi with him | him
    · have hidx : i = idx := Fin.ext (him.symm.trans hidx_eq.symm)
      subst hidx
      exact (LinearMap.mem_ker.mp w.property : x i • w.val = 0)
    · exact hann i him w.val
  · obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rcases Nat.eq_or_lt_of_le hi with him | him
    · have hidx : i = idx := Fin.ext (him.symm.trans hidx_eq.symm)
      subst hidx
      exact ⟨w₀, rfl⟩
    · rw [hann i him w₀]
      exact Submodule.zero_mem _

private lemma hilbert_serre_aux {R A : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ) (hk : ∀ i, 0 < k i)
    (hx_hom : ∀ i, x i ∈ 𝒜 (k i)) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∀ (m : ℕ) (hm : m ≤ s) {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
      [IsScalarTower R A M] (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
      [SetLike.GradedSMul 𝒜 ℳ] [Module.Finite A M],
      (∀ i : Fin s, m ≤ i.val → ∀ w : M, x i • w = 0) →
      ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
        (∏ i : Fin m,
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) *
            poincareSeries R ℳ := by
  intro m
  induction m with
  | zero =>
    intro hm M _ _ _ _ ℳ _ _ _ hann
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using
      hilbert_serre_zero x hx_gen ℳ fun i w => hann i (Nat.zero_le _) w
  | succ m ih =>
    classical
    intro hm M _ _ _ _ ℳ _ _ _ hann
    have hm_le : m ≤ s := Nat.le_of_succ_le hm
    let idx : Fin s := ⟨m, hm⟩
    let y : A := x idx
    let d : ℕ := k idx
    have hy : y ∈ 𝒜 d := hx_hom idx
    have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
      length_gradedPiece_ne_top 𝒜 ℳ x k hk hx_hom hx_gen
    let K := LinearMap.ker (LinearMap.lsmul A M y)
    let Ry := LinearMap.range (LinearMap.lsmul A M y)
    let : DirectSum.Decomposition (homogSubmodulePiece ℳ K) :=
      decompositionHomogSubmodule ℳ K (isHomogeneous_ker_lsmul 𝒜 ℳ hy)
    let : DirectSum.Decomposition (homogQuotPiece ℳ Ry) :=
      decompositionHomogQuot ℳ Ry (isHomogeneous_range_lsmul 𝒜 ℳ hy)
    have : Algebra.FiniteType R A := ⟨⟨Finset.univ.image x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hx_gen⟩⟩
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
    have : IsNoetherian A M := inferInstance
    have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have : Module.Finite A (M ⧸ Ry) := Module.Finite.quotient A Ry
    obtain ⟨hannK, hannQ⟩ := hilbert_serre_ann_ker_quot x idx rfl hann
    obtain ⟨fK, hfK⟩ := ih hm_le (homogSubmodulePiece ℳ K) hannK
    obtain ⟨fQ, hfQ⟩ := ih hm_le (homogQuotPiece ℳ Ry) hannQ
    refine ⟨fQ - Polynomial.X ^ d * fK, ?_⟩
    have hstep := poincareSeries_smul_exact_eq 𝒜 ℳ hy hfin
    let P_m : PowerSeries ℤ := ∏ i : Fin m,
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm_le⟩)
    have hprod_split :
        (∏ i : Fin (m + 1),
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) =
            P_m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) :=
      Fin.prod_univ_castSucc _
    rw [hprod_split, mul_assoc, hstep, mul_sub,
      mul_left_comm P_m ((PowerSeries.X : PowerSeries ℤ) ^ d), ← hfQ, ← hfK]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- Unregistered foundational algebraic step (after `[AtiyahMacdonald1969]` and
`[Matsumura1986]`; primary books not inspected locally, so this declaration is presented as a
step rather than a source-verified cited endpoint): for any finitely generated `ℕ`-graded module
`M` over an `ℕ`-graded `R`-algebra `A` generated over an Artinian commutative ring `R` by
homogeneous elements `x_0, ..., x_{s-1}` of positive degrees `k_0, ..., k_{s-1}`,
`(∏ i, (1 - X ^ k i)) * poincareSeries R ℳ` is a polynomial in `ℤ[X]`.

Relation to the classical Hilbert–Serre statement: classically the graded ring
`A = ⨁_{n ≥ 0} A_n` is finitely generated over an Artinian degree-`0` base ring `A_0` (commonly
a field `k`), and the Poincaré series records `length_{A_0}(M_n)` (specializing to `dim_k(M_n)`
over a field `k`). Here `R` plays the role of that Artinian base ring with `A` generated as an
`R`-algebra in positive degrees and coefficients `gradedLength R ℳ n` given by
`Module.length R (ℳ n)`; see `hilbert_serre_of_finiteType` for the `R := 𝒜 0` specialization
under `[IsArtinianRing (𝒜 0)]` and `[Algebra.FiniteType (𝒜 0) A]`. -/
theorem hilbert_serre_poincareSeries {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
      (∏ i : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k i)) * poincareSeries R ℳ :=
  hilbert_serre_aux 𝒜 x k hk hx_hom hx_gen s le_rfl ℳ (fun i hi => absurd hi (not_le_of_gt i.isLt))

/-- Unregistered foundational `Algebra.FiniteType` rationality step (after `[AtiyahMacdonald1969]`
and `[Matsumura1986]`; not a source-verified cited endpoint): any finitely generated graded
`(𝒜 0)`-module over an `ℕ`-graded `R`-algebra `A` that is of finite type over an Artinian
degree-`0` subring `𝒜 0` has a rational Poincaré series over `𝒜 0`. -/
theorem hilbert_serre_of_finiteType {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsArtinianRing (𝒜 0)]
    [Algebra.FiniteType (𝒜 0) A]
    [AddCommGroup M] [Module (𝒜 0) M] [Module A M]
    [IsScalarTower (𝒜 0) A M]
    (ℳ : ℕ → Submodule (𝒜 0) M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [Module.Finite A M] :
    ∃ (s : ℕ) (k : Fin s → ℕ) (f : Polynomial ℤ),
      (∀ i, 0 < k i) ∧
      (f : PowerSeries ℤ) =
        (∏ i : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k i)) * poincareSeries (𝒜 0) ℳ := by
  classical
  obtain ⟨S, hS_gen, hS_hom⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  let 𝒜₀ : ℕ → Submodule (𝒜 0) A := fun n =>
    { carrier := 𝒜 n
      add_mem' := fun ha hb => (𝒜 n).add_mem ha hb
      zero_mem' := (𝒜 n).zero_mem
      smul_mem' := fun r a ha => by
        rw [Algebra.smul_def, ← zero_add n]
        exact SetLike.mul_mem_graded (A := 𝒜) r.property ha }
  have : GradedRing 𝒜₀ :=
    { toGradedMonoid :=
        { one_mem := SetLike.one_mem_graded 𝒜
          mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb }
      toDecomposition :=
        { decompose' := DirectSum.decompose 𝒜
          left_inv := (DirectSum.decompose 𝒜).left_inv
          right_inv := (DirectSum.decompose 𝒜).right_inv } }
  have : SetLike.GradedSMul 𝒜₀ ℳ :=
    { smul_mem := fun _ _ _ _ ha hm => SetLike.GradedSMul.smul_mem (A := 𝒜) ha hm }
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → A := fun i => (e i).val
  have hk_ex : ∀ i : Fin S.card, ∃ n, n ≠ 0 ∧ x i ∈ 𝒜₀ n := fun i => hS_hom (e i).val (e i).property
  choose k hk_ne hx_hom using hk_ex
  have hx_gen : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    have hr : Set.range x = (S : Set A) := by
      ext a
      simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
        fun ha => ⟨e.symm ⟨a, ha⟩, by simp only [Equiv.apply_symm_apply]⟩⟩
    rw [hr, hS_gen]
  obtain ⟨f, hf⟩ := hilbert_serre_poincareSeries 𝒜₀ ℳ x k (fun i => Nat.pos_of_ne_zero (hk_ne i))
    hx_hom hx_gen
  exact ⟨S.card, k, f, fun i => Nat.pos_of_ne_zero (hk_ne i), hf⟩

end HilbertSerre
end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
