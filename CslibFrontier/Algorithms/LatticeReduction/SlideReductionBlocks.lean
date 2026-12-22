/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.HermiteConstant
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
import CslibFrontier.Tactic.LinarithCast

/-!
# Local blocks, reversed dual bases, and twin-reduction bounds for slide reduction

This module develops the local building blocks used by Gama–Nguyen and
Aggarwal–Li–Nguyen–Stephens-Davidowitz slide reduction following
[AggarwalLiNguyenStephensDavidowitz2019]: projected basis blocks `B_{[a..a+l)}`, reversed dual
bases `B^{-s}`, local `δ`-SVP/HSVP/DSVP/DHSVP and twin-reduction predicates, Fact 2.1, and
Lemma 2.2 (the gluing lemma). See `HermiteConstant` for Hermite's constant `γ_k`,
`SlideReductionLift` for `blockLift`, `IsBlockUpdate`, `slideDetPotential`, `IsDualSwapStep`, and
`slideSwapCount_le`, and `SlideReduction` for the global `IsSlideReduced`, `IsSmallSlideReduced`,
`IsGenSlideReduced` predicates, structural approximation bounds, convergence, and Mordell's
inequality.

Note on dual reduction: in `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8), the full
`δ`-DSVP-reduced predicate additionally bundles `1/3`-LLL-reducedness of the dual block solely to
bound intermediate bit-sizes; the geometric approximation bounds, gluing lemma, and round
potential decrease use only the dual-SVP condition `IsDualSVPReduced`, which we keep separate here
(see `IsReduced` / `IsSizeReduced` in `Reduced.lean` for LLL/size reduction).

## Main definitions

* `Cslib.Algorithms.LatticeReduction.projSubspace`,
  `Cslib.Algorithms.LatticeReduction.projVec`,
  `Cslib.Algorithms.LatticeReduction.projBlock`: orthogonal projected basis blocks `B_{[a..a+l)}`.
* `Cslib.Algorithms.LatticeReduction.revDualFamily`: reversed dual basis `B^{-s}`.
* `Cslib.Algorithms.LatticeReduction.IsSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsTwinReduced`: local block reduction conditions (§2.3).

## Main results

* `Cslib.Algorithms.LatticeReduction.IsTwinReduced.norm_zero_le`,
  `Cslib.Algorithms.LatticeReduction.IsTwinReduced.latticeDet_rpow_bounds`: Fact 2.1 (§2.3,
  eqs. (3)–(4)).
* `Cslib.Algorithms.LatticeReduction.gluing_svp`,
  `Cslib.Algorithms.LatticeReduction.gluing_hsvp`: Lemma 2.2 (the gluing lemma, §2.3).

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

open InnerProductSpace MeasureTheory Module ZLattice
open Cslib.ForMathlib.ZLattice Cslib.ForMathlib.InnerProductSpace
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.LatticeReduction

/-! ### 1. Projected blocks -/

private theorem mem_orthogonal_span_of {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} {S : Set E} (h : ∀ y ∈ S, ⟪x, y⟫_ℝ = 0) : x ∈ (Submodule.span ℝ S)ᗮ :=
  (Submodule.isOrtho_iff_le.1 ((Submodule.isOrtho_span (𝕜 := ℝ) (s := {x}) (t := S)).2
    fun _ hx _ hy => Set.mem_singleton_iff.1 hx ▸ h _ hy)) (Submodule.mem_span_singleton_self x)

section ProjectedBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The real linear span of the prefix vectors `b 0, …, b (a - 1)`. -/
@[expose] def projSubspace (b : Fin n → E) (a : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (b '' {i : Fin n | (i : ℕ) < a})

private theorem finiteDimensional_projSubspace (b : Fin n → E) (a : ℕ) :
    FiniteDimensional ℝ (projSubspace b a) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_range b).subset (Set.image_subset_range _ _))

/-- Orthogonal projection onto `(projSubspace b a)ᗮ`. -/
@[expose] noncomputable def projVec (b : Fin n → E) (a : ℕ) : E →L[ℝ] E :=
  have : FiniteDimensional ℝ (projSubspace b a) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range b).subset (Set.image_subset_range _ _))
  (projSubspace b a)ᗮ.starProjection

/-- The projected block `B_{[a..a+l)}`: the images of `b a, …, b (a + l - 1)` under the
orthogonal projection onto `(span ℝ {b₀, …, bₐ₋₁})ᗮ`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.2, p. 7). -/
@[expose] noncomputable def projBlock (b : Fin n → E) (a l : ℕ) (h : a + l ≤ n) : Fin l → E :=
  fun j => projVec b a (b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩)

@[simp]
theorem projSubspace_zero (b : Fin n → E) : projSubspace b 0 = ⊥ := by
  simp [projSubspace]

theorem projSubspace_eq_span_prefix (b : Fin n → E) {a : ℕ} (ha : a ≤ n) :
    projSubspace b a = Submodule.span ℝ (Set.range fun j : Fin a => b ⟨j, by omega⟩) := by
  refine congrArg (Submodule.span ℝ) (Set.ext fun x => ?_)
  exact ⟨fun ⟨i, hi, hix⟩ => ⟨⟨(i : ℕ), hi⟩, hix⟩,
    fun ⟨j, hjx⟩ => ⟨⟨(j : ℕ), by omega⟩, j.isLt, hjx⟩⟩

theorem span_Iio_eq_projSubspace (b : Fin n → E) (i : Fin n) :
    Submodule.span ℝ (b '' Set.Iio i) = projSubspace b i := by
  rw [projSubspace, show Set.Iio i = {j : Fin n | (j : ℕ) < i} from by ext j; exact Fin.lt_def]

theorem projVec_eq_starProjection (b : Fin n → E) (a : ℕ)
    [(projSubspace b a).HasOrthogonalProjection] :
    projVec b a = (projSubspace b a)ᗮ.starProjection :=
  rfl

theorem projVec_eq_sub_starProjection (b : Fin n → E) (a : ℕ)
    [(projSubspace b a).HasOrthogonalProjection] (x : E) :
    projVec b a x = x - (projSubspace b a).starProjection x :=
  Submodule.starProjection_orthogonal_val x

theorem sub_projVec_mem_projSubspace (b : Fin n → E) (a : ℕ) (x : E) :
    x - projVec b a x ∈ projSubspace b a := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  rw [projVec_eq_sub_starProjection, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ x

@[simp]
theorem projVec_zero (b : Fin n → E) (x : E) : projVec b 0 x = x := by
  have : FiniteDimensional ℝ (projSubspace b 0) := finiteDimensional_projSubspace b 0
  have hzero : (projSubspace b 0).starProjection x = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (projSubspace b 0)).2
      (by rw [projSubspace_zero, Submodule.mem_orthogonal']
          intro _ hu; rw [(Submodule.mem_bot ℝ).1 hu, inner_zero_right])
  rw [projVec_eq_sub_starProjection, hzero, sub_zero]

theorem projVec_mem_orthogonal (b : Fin n → E) (a : ℕ) (x : E) :
    projVec b a x ∈ (projSubspace b a)ᗮ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  exact Submodule.starProjection_apply_mem _ x

theorem norm_projVec_le (b : Fin n → E) (a : ℕ) (x : E) : ‖projVec b a x‖ ≤ ‖x‖ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  rw [projVec_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le _ x

theorem projVec_eq_zero_iff (b : Fin n → E) (a : ℕ) (x : E) :
    projVec b a x = 0 ↔ x ∈ projSubspace b a := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  rw [projVec_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

theorem projBlock_eq_projVec (b : Fin n → E) (a l : ℕ) (h : a + l ≤ n) (j : Fin l) :
    projBlock b a l h j =
      projVec b a (b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩) :=
  rfl

theorem projBlock_zero (b : Fin n → E) {l : ℕ} (h : 0 + l ≤ n) :
    projBlock b 0 l h = b ∘ Fin.castLE (by omega : l ≤ n) := by
  ext j
  simp only [projBlock_eq_projVec, projVec_zero, Function.comp_apply, Fin.castLE]
  congr 1
  ext
  simp

@[simp]
theorem projBlock_zero_self (b : Fin n → E) : projBlock b 0 n (by omega) = b := by
  ext j
  simp only [projBlock_eq_projVec, projVec_zero]
  congr 1
  ext
  simp

theorem projVec_eq_zero_of_lt (b : Fin n → E) {a : ℕ} {i : Fin n} (hi : (i : ℕ) < a) :
    projVec b a (b i) = 0 :=
  (projVec_eq_zero_iff b a _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)

private theorem starProjection_orthogonal_congr {U V : Submodule ℝ E}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (h : U = V) (x : E) :
    Uᗮ.starProjection x = Vᗮ.starProjection x := by
  subst h
  rfl

theorem projVec_congr_span {b c : Fin n → E} {a : ℕ} (ha : a ≤ n)
    (hsp : Submodule.span ℤ (Set.range fun j : Fin a => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩)) (x : E) :
    projVec c a x = projVec b a x := by
  have hsub : projSubspace c a = projSubspace b a := by
    rw [projSubspace_eq_span_prefix c ha, projSubspace_eq_span_prefix b ha,
      ← Submodule.span_span_of_tower ℤ ℝ (Set.range fun j : Fin a => c ⟨j, by omega⟩), hsp,
      Submodule.span_span_of_tower ℤ ℝ]
  have : FiniteDimensional ℝ (projSubspace c a) := finiteDimensional_projSubspace c a
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  exact starProjection_orthogonal_congr hsub x

/-- For a pairwise orthogonal family `e`, every projected block `projBlock e a l ha` restricts `e`
directly to `[a .. a + l)`. -/
theorem projBlock_of_orthogonal {n a l : ℕ} {e : Fin n → E}
    (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) (ha : a + l ≤ n) :
    projBlock e a l ha = fun t : Fin l => e ⟨a + t, by omega⟩ := by
  ext t
  have : FiniteDimensional ℝ (projSubspace e a) := finiteDimensional_projSubspace e a
  rw [projBlock_eq_projVec, projVec_eq_starProjection, Submodule.starProjection_eq_self_iff]
  refine mem_orthogonal_span_of fun _ ⟨j, hj, hjx⟩ => ?_
  rw [← hjx, real_inner_comm]
  exact he (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))))

theorem projBlock_congr_of_span {b c : Fin n → E} {a l : ℕ} (h : a + l ≤ n)
    (hsp : Submodule.span ℤ (Set.range fun j : Fin a => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩))
    (hblk : ∀ j : Fin l, c ⟨a + j, by omega⟩ = b ⟨a + j, by omega⟩) :
    projBlock c a l h = projBlock b a l h := by
  ext j
  rw [projBlock_eq_projVec, projBlock_eq_projVec, hblk j, projVec_congr_span (by omega) hsp]

private theorem starProjection_orthogonal_sup {U V W : Submodule ℝ E}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hUV : U = V ⊔ W) (hW : W ≤ Vᗮ) (x : E) :
    Uᗮ.starProjection x = Wᗮ.starProjection (Vᗮ.starProjection x) := by
  let y := Wᗮ.starProjection (Vᗮ.starProjection x)
  have hyV : y ∈ Vᗮ := by
    rw [show y = Vᗮ.starProjection x - W.starProjection (Vᗮ.starProjection x) from
      Submodule.starProjection_orthogonal_val _]
    exact Vᗮ.sub_mem (Submodule.starProjection_apply_mem Vᗮ x)
      (hW (Submodule.starProjection_apply_mem W _))
  have hyU : y ∈ Uᗮ := by
    rw [hUV, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hv hyV,
      Submodule.inner_left_of_mem_orthogonal hw (Submodule.starProjection_apply_mem Wᗮ _), add_zero]
  have hdiff : x - y ∈ U := by
    have hx : x - y = V.starProjection x + W.starProjection (Vᗮ.starProjection x) := by
      simp only [y, Submodule.starProjection_orthogonal_val]
      abel
    rw [hx, hUV]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (V.starProjection_apply_mem x))
      (Submodule.mem_sup_right (W.starProjection_apply_mem _))
  exact Submodule.eq_starProjection_of_mem_orthogonal hyU (U.le_orthogonal_orthogonal hdiff)

private theorem span_prefix_eq_sup_projBlock (b : Fin n → E) {a l a' : ℕ}
    (h : a + l ≤ n) (ha' : a' ≤ l) :
    projSubspace b (a + a') = projSubspace b a ⊔ projSubspace (projBlock b a l h) a' := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  let V := projSubspace b a
  refine le_antisymm (Submodule.span_le.2 ?_)
    (sup_le (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨i, hi, rfl⟩
    change (i : ℕ) < a + a' at hi
    by_cases hia : (i : ℕ) < a
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hia, rfl⟩)
    · let t : Fin l := ⟨i - a, by omega⟩
      have hti : (⟨a + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt a) h⟩ : Fin n) = i :=
        Fin.ext (by dsimp [t]; omega)
      have ht : (t : ℕ) < a' := by dsimp [t]; omega
      rw [← add_sub_cancel (V.starProjection (b i)) (b i),
        ← Submodule.starProjection_orthogonal_val (K := V) (b i)]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (V.starProjection_apply_mem (b i)))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, by
          simp [projBlock_eq_projVec, projVec_eq_starProjection, V, hti]⟩))
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right a a'), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    change (t : ℕ) < a' at ht
    let idx : Fin n := ⟨a + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt a) h⟩
    have hVle : V ≤ projSubspace b (a + a') := Submodule.span_mono
      fun _ ⟨i, hi, hix⟩ => ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right a a'), hix⟩
    rw [projBlock_eq_projVec, projVec_eq_sub_starProjection]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨idx, by simp [idx]; omega, rfl⟩)
      (hVle (V.starProjection_apply_mem (b idx)))

private theorem projSubspace_projBlock_le_orthogonal (b : Fin n → E) {a l a' : ℕ}
    (h : a + l ≤ n) : projSubspace (projBlock b a l h) a' ≤ (projSubspace b a)ᗮ :=
  Submodule.span_le.2 fun _ ⟨_, _, hx⟩ => hx ▸ projVec_mem_orthogonal b a _

theorem projBlock_projBlock (b : Fin n → E) {a l a' l' : ℕ} (h : a + l ≤ n)
    (h' : a' + l' ≤ l) :
    projBlock (projBlock b a l h) a' l' h' = projBlock b (a + a') l' (by omega) := by
  have : FiniteDimensional ℝ (projSubspace b (a + a')) := finiteDimensional_projSubspace b (a + a')
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  have : FiniteDimensional ℝ (projSubspace (projBlock b a l h) a') :=
    finiteDimensional_projSubspace (projBlock b a l h) a'
  ext j
  simp only [projBlock_eq_projVec, projVec_eq_starProjection]
  rw [← starProjection_orthogonal_sup
    (span_prefix_eq_sup_projBlock b h (Nat.le_trans (Nat.le_add_right _ _) h'))
    (projSubspace_projBlock_le_orthogonal b h)]
  have hidx : (⟨a + (a' + ↑j), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a') h') a) h⟩ : Fin n) =
      ⟨a + a' + ↑j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (a + a')) (by omega)⟩ :=
    Fin.ext (Nat.add_assoc a a' j).symm
  rw [hidx]

theorem gramSchmidt_projBlock (b : Fin n → E) {a l : ℕ} (h : a + l ≤ n) (j : Fin l) :
    gramSchmidt ℝ (projBlock b a l h) j =
      gramSchmidt ℝ b ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩ := by
  have : FiniteDimensional ℝ (projSubspace b a) := finiteDimensional_projSubspace b a
  let idx : Fin n := ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩
  let v := gramSchmidt ℝ b idx
  let V := projSubspace b a
  have hspan_idx : Submodule.span ℝ (b '' Set.Iio idx) =
      V ⊔ Submodule.span ℝ (projBlock b a l h '' Set.Iio j) := by
    rw [span_Iio_eq_projSubspace, span_Iio_eq_projSubspace]
    exact span_prefix_eq_sup_projBlock b h j.isLt.le
  have hW_orth : Submodule.span ℝ (projBlock b a l h '' Set.Iio j) ≤ Vᗮ := by
    rw [span_Iio_eq_projSubspace]
    exact projSubspace_projBlock_le_orthogonal b h
  have hv_orth_idx := gramSchmidt_mem_orthogonal_span_Iio ℝ b idx
  have hv_orth_W : v ∈ (Submodule.span ℝ (projBlock b a l h '' Set.Iio j))ᗮ :=
    Submodule.orthogonal_le (hspan_idx ▸ le_sup_right) hv_orth_idx
  have hv_orth_V : v ∈ Vᗮ := Submodule.orthogonal_le (hspan_idx ▸ le_sup_left) hv_orth_idx
  have hdiff_orth : v - projBlock b a l h j ∈ Vᗮ :=
    Vᗮ.sub_mem hv_orth_V (projVec_mem_orthogonal b a _)
  have hdiff_sup : v - projBlock b a l h j ∈
      V ⊔ Submodule.span ℝ (projBlock b a l h '' Set.Iio j) := by
    have h1 : v - projBlock b a l h j = (v - b idx) + V.starProjection (b idx) := by
      simp only [projBlock_eq_projVec, projVec_eq_sub_starProjection, idx, V]
      abel
    rw [h1, ← hspan_idx]
    exact Submodule.add_mem _ (gramSchmidt_sub_mem_span_Iio ℝ b idx)
      (hspan_idx ▸ Submodule.mem_sup_left (V.starProjection_apply_mem (b idx)))
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.1 hdiff_sup
  have hu₁_zero : u₁ = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint V) _ hu₁
    (by rw [eq_sub_of_add_eq hu_eq]; exact Vᗮ.sub_mem hdiff_orth (hW_orth hu₂))
  rw [hu₁_zero, zero_add] at hu_eq
  exact (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal (hu_eq ▸ hu₂) hv_orth_W).symm

/-- The first vector of `projBlock b a l h` equals the Gram–Schmidt vector `b*_a`. -/
theorem projBlock_zero_eq_gramSchmidt (b : Fin n → E) {a l : ℕ} (h : a + l ≤ n) (hl : 0 < l) :
    projBlock b a l h ⟨0, hl⟩ = gramSchmidt ℝ b ⟨a, by omega⟩ := by
  rw [← gramSchmidt_mk_zero ℝ (projBlock b a l h) hl, gramSchmidt_projBlock]
  simp

theorem linearIndependent_projBlock {b : Fin n → E} (hli : LinearIndependent ℝ b) {a l : ℕ}
    (h : a + l ≤ n) : LinearIndependent ℝ (projBlock b a l h) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
    det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  rw [gramSchmidt_projBlock]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero _ hli))

/-- The lattice determinant of a projected block `B_{[a..a+l)}` equals the product of its
Gram–Schmidt norms `∏ j < l, ‖b*_{a+j}‖`. -/
theorem latticeDet_span_projBlock {b : Fin n → E} (hli : LinearIndependent ℝ b) {a l : ℕ}
    (h : a + l ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b a l h))) =
      ∏ j : Fin l, ‖gramSchmidt ℝ b
        ⟨a + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt a) h⟩‖ := by
  have hli_p := linearIndependent_projBlock hli h
  let bZ : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range (projBlock b a l h))) :=
    Basis.span (hli_p.restrict_scalars' ℤ)
  rw [latticeDet_eq_prod_norm_gramSchmidt bZ]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbZ : (fun t : Fin l => (bZ t : E)) = projBlock b a l h :=
    funext fun t => congrArg Subtype.val (Basis.span_apply (hli_p.restrict_scalars' ℤ) t)
  rw [hbZ, gramSchmidt_projBlock]

theorem latticeDet_span_projBlock_add {b : Fin n → E} (hli : LinearIndependent ℝ b)
    {a l₁ l₂ : ℕ} (h : a + (l₁ + l₂) ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b a (l₁ + l₂) h))) =
      latticeDet (Submodule.span ℤ (Set.range (projBlock b a l₁ (by omega)))) *
        latticeDet
          (Submodule.span ℤ (Set.range (projBlock b (a + l₁) l₂ (by omega)))) := by
  rw [latticeDet_span_projBlock hli, latticeDet_span_projBlock hli, latticeDet_span_projBlock hli,
    Fin.prod_univ_add]
  congr 1
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (fun idx => ‖gramSchmidt ℝ b idx‖) (Fin.ext (by simp [Fin.natAdd, add_assoc]))

theorem latticeDet_span_projBlock_congr {n a₁ a₂ l₁ l₂ : ℕ} (b : Fin n → E)
    (ha : a₁ = a₂) (hl : l₁ = l₂) (h₁ : a₁ + l₁ ≤ n) (h₂ : a₂ + l₂ ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b a₁ l₁ h₁))) =
      latticeDet (Submodule.span ℤ (Set.range (projBlock b a₂ l₂ h₂))) := by
  subst ha hl
  rfl

theorem latticeDet_span_projBlock_succ_left {b : Fin n → E} (hli : LinearIndependent ℝ b)
    {a l : ℕ} (h : a + (1 + l) ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b a (1 + l) h))) =
      ‖gramSchmidt ℝ b ⟨a, by omega⟩‖ *
        latticeDet (Submodule.span ℤ (Set.range (projBlock b (a + 1) l (by omega)))) := by
  rw [latticeDet_span_projBlock_congr b rfl (Nat.add_comm 1 l) h (by omega),
    latticeDet_span_projBlock hli, Fin.prod_univ_succ, latticeDet_span_projBlock hli]
  congr 1
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (fun idx => ‖gramSchmidt ℝ b idx‖) (Fin.ext (by simp; omega))

theorem latticeDet_span_projBlock_succ_right {b : Fin n → E} (hli : LinearIndependent ℝ b)
    {a l : ℕ} (h : a + (l + 1) ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b a (l + 1) h))) =
      latticeDet (Submodule.span ℤ (Set.range (projBlock b a l (by omega)))) *
        ‖gramSchmidt ℝ b ⟨a + l, by omega⟩‖ := by
  rw [latticeDet_span_projBlock hli, Fin.prod_univ_castSucc, latticeDet_span_projBlock hli]
  rfl

end ProjectedBlocks

/-! ### 2. Reversed dual bases -/

section ReversedDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    Fin l → E :=
  let V := Submodule.span ℝ (Set.range u)
  let bV : Basis (Fin l) ℝ V := Basis.span hli
  fun i => (LinearMap.BilinForm.dualBasis (innerₗ V) innerₗ_nondegenerate bV i : E)

/-- The reversed dual basis `B^{-s}` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.1, p. 7):
the dual basis of `u` in reverse order. -/
noncomputable def revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) : Fin l → E :=
  fun i => dualFamily hli (Fin.rev i)

private theorem dualFamily_mem_span {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) : dualFamily hli i ∈ Submodule.span ℝ (Set.range u) :=
  (LinearMap.BilinForm.dualBasis (innerₗ _) innerₗ_nondegenerate (Basis.span hli) i).property

private theorem inner_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i j : Fin l) : ⟪dualFamily hli i, u j⟫_ℝ = if i = j then 1 else 0 := by
  let V := Submodule.span ℝ (Set.range u)
  let bV : Basis (Fin l) ℝ V := Basis.span hli
  have hbV : (bV j : E) = u j := congrArg Subtype.val (Basis.span_apply hli j)
  have hp := LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate bV i j
  rw [innerₗ_apply_apply, Submodule.coe_inner, hbV] at hp
  simpa only [dualFamily, eq_comm] using hp

private theorem linearIndependent_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    LinearIndependent ℝ (dualFamily hli) :=
  ((LinearMap.BilinForm.dualBasis (innerₗ _) innerₗ_nondegenerate
    (Basis.span hli)).linearIndependent).map' _ (Submodule.ker_subtype _)

/-- Linear independence of the reversed dual basis `B^{-s}`. -/
theorem linearIndependent_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    LinearIndependent ℝ (revDualFamily hli) :=
  (linearIndependent_dualFamily hli).comp Fin.rev Fin.rev_injective

private theorem span_real_dualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    Submodule.span ℝ (Set.range (dualFamily hli)) = Submodule.span ℝ (Set.range u) := by
  let V := Submodule.span ℝ (Set.range u)
  have hle : Submodule.span ℝ (Set.range (dualFamily hli)) ≤ V :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ dualFamily_mem_span hli i
  have hfin : finrank ℝ (Submodule.span ℝ (Set.range (dualFamily hli))) = finrank ℝ V := by
    rw [finrank_span_eq_card (linearIndependent_dualFamily hli), Fintype.card_fin,
      finrank_span_eq_card hli, Fintype.card_fin]
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  exact Submodule.eq_of_le_of_finrank_le hle hfin.ge

/-- The reversed dual basis spans the same real subspace as `u`. -/
theorem span_real_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    Submodule.span ℝ (Set.range (revDualFamily hli)) = Submodule.span ℝ (Set.range u) := by
  have hrange : Set.range (revDualFamily hli) = Set.range (dualFamily hli) := by
    change Set.range ((dualFamily hli) ∘ Fin.rev) = Set.range (dualFamily hli)
    rw [Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ]
  rw [hrange]
  exact span_real_dualFamily hli

theorem revDualFamily_mem_span {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) : revDualFamily hli i ∈ Submodule.span ℝ (Set.range u) :=
  dualFamily_mem_span hli (Fin.rev i)

theorem inner_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i j : Fin l) : ⟪revDualFamily hli i, u j⟫_ℝ = if Fin.rev i = j then 1 else 0 :=
  inner_dualFamily hli (Fin.rev i) j

private theorem dualFamily_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    dualFamily (linearIndependent_revDualFamily hli) i = u (Fin.rev i) := by
  let V := Submodule.span ℝ (Set.range (revDualFamily hli))
  let bV : Basis (Fin l) ℝ V := Basis.span (linearIndependent_revDualFamily hli)
  have hV : V = Submodule.span ℝ (Set.range u) := span_real_revDualFamily hli
  let w : Fin l → V := fun k => ⟨u (Fin.rev k), hV ▸ Submodule.subset_span ⟨Fin.rev k, rfl⟩⟩
  have hw : LinearMap.BilinForm.dualBasis (innerₗ V) innerₗ_nondegenerate bV = w := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro a b
    have hb : (bV b : E) = revDualFamily hli b :=
      congrArg Subtype.val (Basis.span_apply (linearIndependent_revDualFamily hli) b)
    rw [innerₗ_apply_apply, Submodule.coe_inner, hb, real_inner_comm, inner_revDualFamily hli]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Ne.symm hab]
  exact congrArg Subtype.val (congrFun hw i)

/-- Reversed dual is an involution: `(B^{-s})^{-s} = B`. -/
@[simp]
theorem revDualFamily_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    revDualFamily (linearIndependent_revDualFamily hli) = u := by
  ext i
  simp [revDualFamily, dualFamily_revDualFamily hli]

private theorem inner_dualFamily_gramSchmidt_of_lt {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) {i j : Fin l} (hlt : j < i) :
    ⟪dualFamily hli i, gramSchmidt ℝ u j⟫_ℝ = 0 := by
  have hmem : gramSchmidt ℝ u j ∈ Submodule.span ℝ (u '' Set.Iic j) :=
    span_gramSchmidt_Iic ℝ u j ▸ Submodule.subset_span ⟨j, Set.mem_Iic.2 le_rfl, rfl⟩
  have horth : dualFamily hli i ∈ (Submodule.span ℝ (u '' Set.Iic j))ᗮ :=
    mem_orthogonal_span_of fun _ ⟨t, ht, htx⟩ => by
      rw [← htx, inner_dualFamily hli,
        ite_eq_right (fun hti => (lt_of_le_of_lt ht hlt).ne' hti)]
  exact Submodule.inner_left_of_mem_orthogonal hmem horth

/-- The Gram–Schmidt vectors of `B^{-s}` are `(B^{-s})*_i = (‖b*_{l-1-i}‖²)⁻¹ • b*_{l-1-i}`. -/
theorem gramSchmidt_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    gramSchmidt ℝ (revDualFamily hli) i =
      (‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2)⁻¹ • gramSchmidt ℝ u (Fin.rev i) := by
  let v : E := (‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2)⁻¹ • gramSchmidt ℝ u (Fin.rev i)
  have hnsq : ‖gramSchmidt ℝ u (Fin.rev i)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero _ hli))
  have hv_orth : v ∈ (Submodule.span ℝ (revDualFamily hli '' Set.Iio i))ᗮ :=
    mem_orthogonal_span_of fun _ ⟨j, hj, hjx⟩ => by
      rw [← hjx, revDualFamily, real_inner_smul_left, real_inner_comm,
        inner_dualFamily_gramSchmidt_of_lt hli (Fin.rev_lt_rev.2 hj), mul_zero]
  have hv_memV : v - revDualFamily hli i ∈ Submodule.span ℝ (Set.range (revDualFamily hli)) := by
    refine Submodule.sub_mem _ ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [span_real_revDualFamily hli]
    exact Submodule.smul_mem _ _ (span_gramSchmidt ℝ u ▸ Submodule.subset_span ⟨Fin.rev i, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv_memV
  have hc_eq (t : Fin l) : c t = 0 ∨ t < i := by
    by_cases hti : i ≤ t
    · left
      have hct : c t = ⟪v - revDualFamily hli i, u (Fin.rev t)⟫_ℝ := by
        rw [← hc, sum_inner, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
        · simp [real_inner_smul_left, inner_revDualFamily hli]
        · intro s _ hst
          simp [real_inner_smul_left, inner_revDualFamily hli, Fin.rev_injective.ne hst]
      rw [hct, inner_sub_left, real_inner_smul_left,
        real_inner_comm (u (Fin.rev t)) (gramSchmidt ℝ u (Fin.rev i)), inner_revDualFamily hli]
      rcases eq_or_lt_of_le hti with rfl | hlt
      · simp only [↓reduceIte]
        rw [real_inner_comm, inner_gramSchmidt_self_right, RCLike.ofReal_real_eq_id, id_eq,
          inv_mul_cancel₀ hnsq, sub_self]
      · have hrev : Fin.rev t < Fin.rev i := Fin.rev_lt_rev.2 hlt
        rw [ite_eq_right (fun h => (hrev.ne' h).elim), real_inner_comm,
          gramSchmidt_inv_triangular ℝ u hrev, mul_zero, sub_self]
    · exact Or.inr (lt_of_not_ge hti)
  have hsub : v - revDualFamily hli i ∈ Submodule.span ℝ (revDualFamily hli '' Set.Iio i) := by
    rw [← hc]
    refine Submodule.sum_mem _ fun t _ => ?_
    rcases hc_eq t with h0 | hlt
    · simp [h0]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hlt, rfl⟩)
  exact (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal hsub hv_orth).symm

/-- `‖(B^{-s})*_i‖ = ‖b*_{l-1-i}‖⁻¹`. -/
theorem norm_gramSchmidt_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    (i : Fin l) :
    ‖gramSchmidt ℝ (revDualFamily hli) i‖ = ‖gramSchmidt ℝ u (Fin.rev i)‖⁻¹ := by
  have hn : 0 < ‖gramSchmidt ℝ u (Fin.rev i)‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)
  rw [gramSchmidt_revDualFamily hli i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_eq_div, sq, div_mul_eq_div_div, div_self hn.ne', one_div]

/-- The first vector of `B^{-s}` has norm `‖(B^{-s})₀‖ = ‖b*_{l-1}‖⁻¹`. -/
theorem norm_revDualFamily_zero {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    ‖revDualFamily hli ⟨0, hl⟩‖ = ‖gramSchmidt ℝ u ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖⁻¹ := by
  rw [← gramSchmidt_mk_zero ℝ (revDualFamily hli) hl, norm_gramSchmidt_revDualFamily hli,
    show Fin.rev ⟨0, hl⟩ = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ from Fin.ext (by simp [Fin.rev])]

/-- Determinant inversion for the reversed dual basis: `det(B^{-s}) = det(B)⁻¹`. -/
theorem latticeDet_span_revDualFamily {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u) :
    latticeDet (Submodule.span ℤ (Set.range (revDualFamily hli))) =
      (latticeDet (Submodule.span ℤ (Set.range u)))⁻¹ := by
  let bU : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range u)) :=
    Basis.span (hli.restrict_scalars' ℤ)
  let bD : Basis (Fin l) ℤ (Submodule.span ℤ (Set.range (revDualFamily hli))) :=
    Basis.span ((linearIndependent_revDualFamily hli).restrict_scalars' ℤ)
  have hbU : (fun i : Fin l => (bU i : E)) = u :=
    funext fun i => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) i)
  have hbD : (fun i : Fin l => (bD i : E)) = revDualFamily hli :=
    funext fun i => congrArg Subtype.val
      (Basis.span_apply ((linearIndependent_revDualFamily hli).restrict_scalars' ℤ) i)
  rw [latticeDet_eq_prod_norm_gramSchmidt bD, latticeDet_eq_prod_norm_gramSchmidt bU, hbD, hbU]
  calc ∏ i : Fin l, ‖gramSchmidt ℝ (revDualFamily hli) i‖
      = ∏ i : Fin l, ‖gramSchmidt ℝ u (Fin.rev i)‖⁻¹ :=
        Finset.prod_congr rfl fun i _ => norm_gramSchmidt_revDualFamily hli i
    _ = (∏ i : Fin l, ‖gramSchmidt ℝ u (Fin.rev i)‖)⁻¹ :=
        Finset.prod_inv_distrib (s := Finset.univ)
          (f := fun i : Fin l => ‖gramSchmidt ℝ u (Fin.rev i)‖)
    _ = (∏ i : Fin l, ‖gramSchmidt ℝ u i‖)⁻¹ := by
        congr 1; exact Fintype.prod_equiv Fin.revPerm _ _ fun _ => rfl

private theorem restrictToSpan_span_eq {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) :
    (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range u))).map
        ((LinearEquiv.ofEq _ _ (Submodule.span_span_of_tower ℤ ℝ _)).toLinearMap.restrictScalars
          ℤ) =
      Submodule.span ℤ (Set.range (Basis.span hli)) := by
  have hbV : ∀ j : Fin l, (Basis.span hli j : E) = u j := fun j =>
    congrArg Subtype.val (Basis.span_apply hli j)
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, Subtype.ext_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩, rfl⟩
    exact ⟨c, by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbV] using hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨⟨x, Submodule.span_span_of_tower ℤ ℝ (Set.range u) ▸ hx⟩, ⟨c, ?_⟩, rfl⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbV] using hc

/-- The integer span of `revDualFamily hli` equals the dual lattice of `span ℤ (range u)` inside
`V = span ℝ (range u)`. -/
theorem restrictToSpan_revDualFamily_eq_dualSubmodule {l : ℕ} {u : Fin l → E}
    (hli : LinearIndependent ℝ u) :
    (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range (revDualFamily hli)))).map
        ((LinearEquiv.ofEq _ _ (by
          rw [Submodule.span_span_of_tower ℤ ℝ,
            span_real_revDualFamily hli])).toLinearMap.restrictScalars ℤ) =
      LinearMap.BilinForm.dualSubmodule (innerₗ (Submodule.span ℝ (Set.range u)))
        ((ZLattice.restrictToSpan (Submodule.span ℤ (Set.range u))).map
          ((LinearEquiv.ofEq _ _
            (Submodule.span_span_of_tower ℤ ℝ _)).toLinearMap.restrictScalars ℤ)) := by
  rw [restrictToSpan_span_eq hli, LinearMap.BilinForm.dualSubmodule_span_of_basis
    (innerₗ (Submodule.span ℝ (Set.range u))) innerₗ_nondegenerate (Basis.span hli)]
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply, Subtype.ext_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨c, hc⟩, rfl⟩
    refine ⟨fun i => c (Fin.rev i), ?_⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    calc ∑ i, c (Fin.rev i) • (LinearMap.BilinForm.dualBasis
            (innerₗ (Submodule.span ℝ (Set.range u))) innerₗ_nondegenerate (Basis.span hli) i : E)
        = ∑ i, c i • revDualFamily hli i := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
          dsimp only [revDualFamily, dualFamily]; simp
      _ = y := hc
  · rintro ⟨c, hc⟩
    refine ⟨⟨x, by rw [Submodule.span_span_of_tower ℤ ℝ, span_real_revDualFamily hli]; exact hx⟩,
      ⟨fun i => c (Fin.rev i), ?_⟩, rfl⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hc
    calc ∑ i, c (Fin.rev i) • revDualFamily hli i
        = ∑ i, c i • (LinearMap.BilinForm.dualBasis (innerₗ (Submodule.span ℝ (Set.range u)))
            innerₗ_nondegenerate (Basis.span hli) i : E) := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
          dsimp only [revDualFamily, dualFamily]; simp
      _ = x := hc

/-- Characterization of membership in `span ℤ (range (revDualFamily hli))` via integral inner
products against `span ℤ (range u)`. -/
theorem mem_span_revDualFamily_iff {l : ℕ} {u : Fin l → E} (hli : LinearIndependent ℝ u)
    {x : E} :
    x ∈ Submodule.span ℤ (Set.range (revDualFamily hli)) ↔
      x ∈ Submodule.span ℝ (Set.range u) ∧
        ∀ m ∈ Submodule.span ℤ (Set.range u), ∃ z : ℤ, ⟪x, m⟫_ℝ = z := by
  have heq := restrictToSpan_revDualFamily_eq_dualSubmodule hli
  have hmem_iff (hx : x ∈ Submodule.span ℝ (Set.range u)) :
      (⟨x, hx⟩ : Submodule.span ℝ (Set.range u)) ∈
          (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range (revDualFamily hli)))).map
            ((LinearEquiv.ofEq _ _ (by
              rw [Submodule.span_span_of_tower ℤ ℝ,
                span_real_revDualFamily hli])).toLinearMap.restrictScalars ℤ) ↔
        x ∈ Submodule.span ℤ (Set.range (revDualFamily hli)) := by
    simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofEq_apply, Subtype.ext_iff]
    exact ⟨fun ⟨_, hy, hyx⟩ => hyx ▸ hy,
      fun hx' => ⟨⟨x, by
        rw [Submodule.span_span_of_tower ℤ ℝ, span_real_revDualFamily hli]; exact hx⟩, hx', rfl⟩⟩
  have hmem_u (m : Submodule.span ℝ (Set.range u)) :
      m ∈ (ZLattice.restrictToSpan (Submodule.span ℤ (Set.range u))).map
          ((LinearEquiv.ofEq _ _
            (Submodule.span_span_of_tower ℤ ℝ _)).toLinearMap.restrictScalars ℤ) ↔
        (m : E) ∈ Submodule.span ℤ (Set.range u) := by
    simp only [Submodule.mem_map, ZLattice.restrictToSpan, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofEq_apply, Subtype.ext_iff]
    exact ⟨fun ⟨_, hy, hym⟩ => hym ▸ hy,
      fun hm => ⟨⟨m, by rw [Submodule.span_span_of_tower ℤ ℝ]; exact m.property⟩, hm, rfl⟩⟩
  constructor
  · intro hx
    have hxV : x ∈ Submodule.span ℝ (Set.range u) :=
      (Submodule.span_le (p := (Submodule.span ℝ (Set.range u)).restrictScalars ℤ)).2
        (Set.range_subset_iff.2 (revDualFamily_mem_span hli)) hx
    have hdual := (LinearMap.BilinForm.mem_dualSubmodule _).1 (heq ▸ (hmem_iff hxV).2 hx)
    refine ⟨hxV, fun m hm => ?_⟩
    have hmV : m ∈ Submodule.span ℝ (Set.range u) :=
      Submodule.span_span_of_tower ℤ ℝ (Set.range u) ▸ Submodule.subset_span hm
    obtain ⟨z, hz⟩ := Submodule.mem_one.1 (hdual ⟨m, hmV⟩ ((hmem_u ⟨m, hmV⟩).2 hm))
    exact ⟨z, by simpa [innerₗ_apply_apply, Submodule.coe_inner] using hz.symm⟩
  · rintro ⟨hxV, hint⟩
    refine (hmem_iff hxV).1 (heq ▸ (LinearMap.BilinForm.mem_dualSubmodule _).2 ?_)
    intro m hm
    obtain ⟨z, hz⟩ := hint m ((hmem_u m).1 hm)
    exact Submodule.mem_one.2 ⟨z, by simpa [innerₗ_apply_apply, Submodule.coe_inner] using hz.symm⟩

/-- Equal `ℤ`-spans induce equal `ℤ`-spans on the corresponding reversed dual bases. -/
theorem span_revDualFamily_eq_of_span_eq {l : ℕ} {u v : Fin l → E}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (hsp : Submodule.span ℤ (Set.range u) = Submodule.span ℤ (Set.range v)) :
    Submodule.span ℤ (Set.range (revDualFamily hu)) =
      Submodule.span ℤ (Set.range (revDualFamily hv)) := by
  have hV : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range v) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range u), hsp,
      Submodule.span_span_of_tower ℤ ℝ (Set.range v)]
  ext x
  rw [mem_span_revDualFamily_iff hu, mem_span_revDualFamily_iff hv, hV, hsp]

end ReversedDual

/-! ### 3. Local block reduction conditions, Fact 2.1, and Lemma 2.2 -/

section LocalConditions

section

variable {E : Type*} [NormedAddCommGroup E]

/-- `b : Fin l → E` is `δ`-SVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`0 < l` and `‖b 0‖ ≤ δ · λ₁(span ℤ (range b))`. -/
@[expose] def IsSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ h : 0 < l, ‖b ⟨0, h⟩‖ ≤ δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))

theorem IsSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hδ : δ ≤ δ') : IsSVPReduced δ' b :=
  let ⟨h, hle⟩ := hb
  ⟨h, hle.trans (mul_le_mul_of_nonneg_right hδ (ZLattice.minimum_nonneg _))⟩

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `b : Fin l → E` is `δ`-HSVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`0 < l` and `‖b 0‖ ≤ δ · det(span ℤ (range b))^{1/l}`. -/
@[expose] def IsHSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ h : 0 < l, ‖b ⟨0, h⟩‖ ≤ δ * latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)

theorem IsHSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsHSVPReduced δ b) (hδ : δ ≤ δ') : IsHSVPReduced δ' b :=
  let ⟨h, hle⟩ := hb
  ⟨h, hle.trans (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (latticeDet_nonneg _) _))⟩

theorem IsHSVPReduced.pos {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsHSVPReduced δ b) (hli : LinearIndependent ℝ b) : 0 < δ := by
  obtain ⟨hl, hle⟩ := hb
  have hpos : 0 < ‖b ⟨0, hl⟩‖ := norm_pos_iff.2 (hli.ne_zero ⟨0, hl⟩)
  have hdet : 0 ≤ latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) :=
    Real.rpow_nonneg (latticeDet_nonneg _) _
  by_contra hle0
  linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle0) hdet]

/-- `b : Fin l → E` is `δ`-dual-SVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3,
p. 8): `b` is `ℝ`-linearly independent and its reversed dual `revDualFamily` is `δ`-SVP-reduced.
(The source's `δ`-DSVP-reduced predicate additionally requires `1/3`-LLL-reducedness for bit-size
growth; the geometric approximation and round-potential proofs require only this dual-SVP bound.) -/
@[expose] def IsDualSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ hli : LinearIndependent ℝ b, IsSVPReduced δ (revDualFamily hli)

/-- `b : Fin l → E` is `δ`-DHSVP-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8):
`b` is `ℝ`-linearly independent and its reversed dual `revDualFamily` is `δ`-HSVP-reduced. -/
@[expose] def IsDualHSVPReduced (δ : ℝ) {l : ℕ} (b : Fin l → E) : Prop :=
  ∃ hli : LinearIndependent ℝ b, IsHSVPReduced δ (revDualFamily hli)

theorem IsDualSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualSVPReduced δ b) (hδ : δ ≤ δ') : IsDualSVPReduced δ' b :=
  let ⟨hli, hsvp⟩ := hb
  ⟨hli, hsvp.mono hδ⟩

theorem IsDualHSVPReduced.mono {δ δ' : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualHSVPReduced δ b) (hδ : δ ≤ δ') : IsDualHSVPReduced δ' b :=
  let ⟨hli, hhsvp⟩ := hb
  ⟨hli, hhsvp.mono hδ⟩

theorem IsSVPReduced.one_le {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hli : LinearIndependent ℝ b) : 1 ≤ δ := by
  obtain ⟨hl, hle⟩ := hb
  obtain ⟨_, _, hu0, hu_min⟩ := exists_shortest_vector_span hli hl
  have hmin_pos : 0 < ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    hu_min ▸ norm_pos_iff.2 hu0
  have hmin_le : ZLattice.minimum (Submodule.span ℤ (Set.range b)) ≤ ‖b ⟨0, hl⟩‖ :=
    ZLattice.minimum_le_norm (Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩) (hli.ne_zero ⟨0, hl⟩)
  by_contra! hlt
  nlinarith

/-- Every `δ`-SVP-reduced linearly independent family is `(δ · √(γ_l))`-HSVP-reduced. -/
theorem IsSVPReduced.isHSVPReduced {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsSVPReduced δ b) (hli : LinearIndependent ℝ b) :
    IsHSVPReduced (δ * Real.sqrt (hermiteConstant l)) b := by
  have hδ : 0 ≤ δ := le_trans zero_le_one (hb.one_le hli)
  obtain ⟨hl, hle⟩ := hb
  refine ⟨hl, hle.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (minimum_le_sqrt_hermiteConstant_mul_latticeDet hl hli) hδ

/-- Every `δ`-dual-SVP-reduced family is `(δ · √(γ_l))`-DHSVP-reduced. -/
theorem IsDualSVPReduced.isDualHSVPReduced {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualSVPReduced δ b) :
    IsDualHSVPReduced (δ * Real.sqrt (hermiteConstant l)) b :=
  let ⟨hli, hsvp⟩ := hb
  ⟨hli, hsvp.isHSVPReduced (linearIndependent_revDualFamily hli)⟩

/-- Explicit characterization of `IsDualHSVPReduced` via `det(B)^{1/l} ≤ δ · ‖b*_{l-1}‖`. -/
theorem IsDualHSVPReduced.latticeDet_rpow_le {δ : ℝ} {l : ℕ} {b : Fin l → E}
    (hb : IsDualHSVPReduced δ b) :
    ∃ (hl : 0 < l) (_ : LinearIndependent ℝ b),
      latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) ≤
        δ * ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ := by
  obtain ⟨hli, ⟨hl, hle⟩⟩ := hb
  refine ⟨hl, hli, ?_⟩
  rw [norm_revDualFamily_zero hl hli, latticeDet_span_revDualFamily hli] at hle
  have hdet_pos : 0 < latticeDet (Submodule.span ℤ (Set.range b)) := latticeDet_span_pos hli
  have hrpow_pos : 0 < latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos hdet_pos _
  have hgs_pos : 0 < ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)
  rw [Real.inv_rpow hdet_pos.le, ← one_div, ← one_div] at hle
  calc latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)
      = (1 / ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖) *
          (‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ *
            latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)) := by
        field_simp [hgs_pos.ne']
    _ ≤ (δ * (1 / latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹))) *
          (‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ *
            latticeDet (Submodule.span ℤ (Set.range b)) ^ ((l : ℝ)⁻¹)) := by gcongr
    _ = δ * ‖gramSchmidt ℝ b ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩‖ := by
        field_simp [hrpow_pos.ne']

/-- A family `b : Fin (d + 1) → E` is `δ`-twin-reduced (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3, p. 8) if `b` is `ℝ`-linearly independent, `B_{[0..d)}` is `δ`-HSVP-reduced, and
`B_{[1..d+1)}` is `δ`-DHSVP-reduced. -/
structure IsTwinReduced (δ : ℝ) {d : ℕ} (b : Fin (d + 1) → E) : Prop where
  /-- The vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- The primal prefix block `B_{[0..d)}` is `δ`-HSVP-reduced. -/
  primal : IsHSVPReduced δ (projBlock b 0 d (by omega))
  /-- The dual suffix block `B_{[1..d+1)}` is `δ`-DHSVP-reduced. -/
  dual : IsDualHSVPReduced δ (projBlock b 1 d (by omega))

theorem IsTwinReduced.pos {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) : 0 < δ :=
  hb.primal.pos (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := d) (by omega))

/-- Power form of `IsHSVPReduced`: `‖b 0‖^l ≤ δ^l · det(B)`. -/
theorem isHSVPReduced_pow_le {δ : ℝ} {l : ℕ} (hl : 0 < l) {b : Fin l → E}
    (hb : IsHSVPReduced δ b) :
    ‖b ⟨0, hl⟩‖ ^ l ≤ δ ^ l * latticeDet (Submodule.span ℤ (Set.range b)) := by
  obtain ⟨_, hle⟩ := hb
  have hp := pow_le_pow_left₀ (norm_nonneg _) hle l
  rwa [mul_pow, Real.rpow_inv_natCast_pow (latticeDet_nonneg _) hl.ne'] at hp

private theorem twinReduced_pow_bounds {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) :
    ‖b 0‖ ^ (d - 1) ≤ δ ^ d * latticeDet
        (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) ∧
      latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) ≤
        δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
  have hd0 : 0 < d := hb.primal.1
  have hb0_pos : 0 < ‖b 0‖ := norm_pos_iff.2 (hb.linearIndependent.ne_zero 0)
  have hpow1 := isHSVPReduced_pow_le hd0 hb.primal
  rw [show projBlock b 0 d (by omega) ⟨0, hd0⟩ = b 0 by simp [projBlock_eq_projVec, projVec_zero],
    latticeDet_span_projBlock_congr b rfl (show d = 1 + (d - 1) by omega) (by omega) (by omega),
    latticeDet_span_projBlock_succ_left hb.linearIndependent (a := 0) (l := d - 1) (by omega),
    gramSchmidt_mk_zero ℝ b (Nat.succ_pos d)] at hpow1
  have hpow1' : ‖b 0‖ ^ (d - 1) * ‖b 0‖ ≤ (δ ^ d * latticeDet
      (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) * ‖b 0‖ := by
    calc ‖b 0‖ ^ (d - 1) * ‖b 0‖ = ‖b 0‖ ^ d := by
          rw [← pow_sub_mul_pow ‖b 0‖ (by omega : 1 ≤ d), pow_one]
      _ ≤ δ ^ d * (‖b 0‖ * latticeDet
            (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) := hpow1
      _ = (δ ^ d * latticeDet
            (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega))))) * ‖b 0‖ := by ring
  obtain ⟨_, _, hdual⟩ := hb.dual.latticeDet_rpow_le
  rw [gramSchmidt_projBlock,
    show (⟨1 + (d - 1 : ℕ), _⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
      Fin.ext (by simp; omega)] at hdual
  have hgsd_pos : 0 < ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hb.linearIndependent)
  have hpow2 := pow_le_pow_left₀ (Real.rpow_nonneg (latticeDet_nonneg _) _) hdual d
  rw [Real.rpow_inv_natCast_pow (latticeDet_nonneg _) hd0.ne', mul_pow,
    latticeDet_span_projBlock_congr b rfl (show d = (d - 1) + 1 by omega) (by omega) (by omega),
    latticeDet_span_projBlock_succ_right hb.linearIndependent (a := 1) (l := d - 1) (by omega),
    show (⟨1 + (d - 1), _⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
      Fin.ext (by simp; omega)] at hpow2
  have hpow2' : latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ≤
      (δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
    calc latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (d - 1) (by omega)))) *
          ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖
        ≤ δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ d := hpow2
      _ = (δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1)) *
            ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd0]
  exact ⟨le_of_mul_le_mul_right hpow1' hb0_pos, le_of_mul_le_mul_right hpow2' hgsd_pos⟩

/-- **Fact 2.1, Eq. (3)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8): if
`b : Fin (d + 1) → E` (`d ≥ 2`) is `δ`-twin-reduced, then
`‖b 0‖ ≤ δ ^ (2 * d / (d - 1)) * ‖b*_d‖`. -/
theorem IsTwinReduced.norm_zero_le {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    ‖b 0‖ ≤ δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hδ : 0 < δ := hb.pos
  obtain ⟨h1, h2⟩ := twinReduced_pow_bounds hb
  have hcomb : ‖b 0‖ ^ (d - 1) ≤
      δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ.le _)).trans_eq (by
      rw [← mul_assoc, ← pow_add, ← two_mul]))
  have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith
  have hrhs : (δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) ^ (d - 1) =
      δ ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ (d - 1) := by
    rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le,
      show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
      div_mul_cancel₀ _ hd1, ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast]
  rw [← hrhs] at hcomb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by omega)).1 hcomb

/-- **Fact 2.1, Eq. (4)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8): if
`b : Fin (d + 1) → E` (`d ≥ 2`) is `δ`-twin-reduced, then
`δ ^ (-d / (d - 1)) * ‖b 0‖ ≤ det(B)^{1/(d+1)} ≤ δ ^ (d / (d - 1)) * ‖b*_d‖`. -/
theorem IsTwinReduced.latticeDet_rpow_bounds {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    δ ^ (-(d : ℝ) / ((d : ℝ) - 1)) * ‖b 0‖ ≤
        latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ∧
      latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤
        δ ^ ((d : ℝ) / ((d : ℝ) - 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
  have hd0 : 0 < d := by omega
  have hδ : 0 < δ := hb.pos
  have hgap := hb.norm_zero_le hd
  have hdet_nn : 0 ≤ latticeDet (Submodule.span ℤ (Set.range b)) := latticeDet_nonneg _
  have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith
  have hexp_mul : δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) * δ ^ (d : ℝ) =
      (δ ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ (d + 1) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le, Nat.cast_add_one]
    congr 1; field_simp [hd1]; ring
  constructor
  · have hpr := isHSVPReduced_pow_le hd0 hb.primal
    rw [show projBlock b 0 d (by omega) ⟨0, hd0⟩ = b 0 by simp [projBlock_eq_projVec, projVec_zero]]
      at hpr
    have hsplit : latticeDet (Submodule.span ℤ (Set.range b)) =
        latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
          ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
      conv_lhs => rw [← projBlock_zero_self b]
      simpa using latticeDet_span_projBlock_succ_right hb.linearIndependent (a := 0) (l := d)
        (by omega)
    have hpow : ‖b 0‖ ^ (d + 1) ≤ (δ ^ ((d : ℝ) / ((d : ℝ) - 1)) *
        latticeDet (Submodule.span ℤ (Set.range b)) ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^ (d + 1) := by
      calc ‖b 0‖ ^ (d + 1) = ‖b 0‖ * ‖b 0‖ ^ d := by rw [pow_succ']
        _ ≤ (δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) *
              (δ ^ d * latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) :=
            mul_le_mul hgap hpr (by positivity) (by positivity)
        _ = (δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) * δ ^ (d : ℝ)) *
              latticeDet (Submodule.span ℤ (Set.range b)) := by rw [Real.rpow_natCast, hsplit]; ring
        _ = _ := by
          rw [hexp_mul, mul_pow, Real.rpow_inv_natCast_pow hdet_nn (Nat.succ_ne_zero d)]
    rw [neg_div, Real.rpow_neg hδ.le]
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hδ _)).2
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (Nat.succ_ne_zero d)).1 hpow)
  · obtain ⟨_, _, hdu⟩ := hb.dual.latticeDet_rpow_le
    rw [gramSchmidt_projBlock, show (⟨1 + (d - 1 : ℕ), _⟩ : Fin (d + 1)) =
      ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by simp; omega)] at hdu
    have hdu_pow := pow_le_pow_left₀ (Real.rpow_nonneg (latticeDet_nonneg _) _) hdu d
    rw [Real.rpow_inv_natCast_pow (latticeDet_nonneg _) hd0.ne', mul_pow] at hdu_pow
    have hsplit : latticeDet (Submodule.span ℤ (Set.range b)) =
        ‖b 0‖ * latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 d (by omega)))) := by
      conv_lhs => rw [← projBlock_zero_self b]
      rw [latticeDet_span_projBlock_congr b rfl (show d + 1 = 1 + d by omega) (by omega)
        (by omega), latticeDet_span_projBlock_succ_left hb.linearIndependent (a := 0) (l := d)
        (by omega), gramSchmidt_mk_zero ℝ b (Nat.succ_pos d), latticeDet_span_projBlock_congr b
        (zero_add 1) rfl (by omega) (by omega), show (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = 0 from
        Fin.ext (by simp)]
    have hpow : latticeDet (Submodule.span ℤ (Set.range b)) ≤
        (δ ^ ((d : ℝ) / ((d : ℝ) - 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) ^ (d + 1) := by
      calc latticeDet (Submodule.span ℤ (Set.range b))
          = ‖b 0‖ * latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 d (by omega)))) := hsplit
        _ ≤ (δ ^ (2 * (d : ℝ) / ((d : ℝ) - 1)) * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) *
              (δ ^ d * ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ d) :=
            mul_le_mul hgap hdu_pow (latticeDet_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow, ← hexp_mul, Real.rpow_natCast, pow_succ']; ring
    exact (Real.rpow_le_rpow hdet_nn hpow (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero d))

/-- Prefix-determinant bound extracted from Fact 2.1 Eq. (4): for a `δ`-twin-reduced family
`b : Fin (d + 1) → E` (`d ≥ 2`), `det(B_{[0..d)}) ≤ δ ^ (d(d+1)/(d-1)) * ‖b*_d‖^d`. -/
theorem IsTwinReduced.latticeDet_prefix_le {δ : ℝ} {d : ℕ} {b : Fin (d + 1) → E}
    (hb : IsTwinReduced δ b) (hd : 2 ≤ d) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) ≤
      δ ^ ((d : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ d := by
  have hδ : 0 < δ := hb.pos
  have hupp := (hb.latticeDet_rpow_bounds hd).2
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (latticeDet_nonneg _) _) hupp (d + 1)
  have hsplit : latticeDet (Submodule.span ℤ (Set.range b)) =
      latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
    conv_lhs => rw [← projBlock_zero_self b]
    simpa using latticeDet_span_projBlock_succ_right hb.linearIndependent (a := 0) (l := d)
      (by omega)
  rw [Real.rpow_inv_natCast_pow (latticeDet_nonneg _) (Nat.succ_ne_zero d), hsplit,
    mul_pow, pow_succ (‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖) d,
    ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le,
    show (d : ℝ) / ((d : ℝ) - 1) * ((d + 1 : ℕ) : ℝ) =
      (d : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) - 1) by rw [Nat.cast_add_one]; ring] at hpow
  have hpow' : latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
      ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ≤
      (δ ^ ((d : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ ^ d) *
        ‖gramSchmidt ℝ b ⟨d, Nat.lt_succ_self d⟩‖ := by
    calc _ ≤ _ := hpow
      _ = _ := by ring
  exact le_of_mul_le_mul_right hpow'
    (norm_pos_iff.2 (gramSchmidt_ne_zero _ hb.linearIndependent))

/-- Any vector in `span ℤ (range b)` outside `span ℤ B_{[0..d)}` projects nonzero onto
`(projSubspace b d)ᗮ`. -/
theorem projVec_ne_zero_of_not_mem_prefix {n d : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdn : d ≤ n) {u : E}
    (hu_mem : u ∈ Submodule.span ℤ (Set.range b))
    (hu_not_mem : u ∉ Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) :
    projVec b d u ≠ 0 := by
  intro h0
  have hu_in_V : u ∈ projSubspace b d := (projVec_eq_zero_iff b d u).1 h0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hu_mem
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (projSubspace_eq_span_prefix b hdn ▸ hu_in_V)
  let r' : Fin n → ℝ := fun i => if hi : (i : ℕ) < d then r ⟨i, hi⟩ else 0
  have hr' : ∑ i : Fin n, r' i • b i = u := by
    rw [← hr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < d)]
    have h0' : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < d), r' i • b i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [r', Finset.mem_filter.1 hi |>.2]
    rw [h0', add_zero]
    refine Finset.sum_bij (fun i hi => ⟨(i : ℕ), (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j _ => ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      fun i hi => by simp [r', (Finset.mem_filter.1 hi).2]
  have hdiff : ∑ i : Fin n, ((c i : ℝ) - r' i) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul ℝ, hc, hr', sub_self]
  have hcoeff := Fintype.linearIndependent_iff.1 hli _ hdiff
  apply hu_not_mem
  rw [projBlock_zero b (by omega), ← hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hid : (i : ℕ) < d
  · exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨⟨i, hid⟩, rfl⟩)
  · have hc0 : c i = 0 := by
      have hi := sub_eq_zero.1 (hcoeff i)
      simp only [r', hid, ↓reduceDIte] at hi
      exact Int.cast_eq_zero.1 hi
    rw [hc0, zero_smul]
    exact Submodule.zero_mem _

/-- Orthogonal projection along `B_{[0..d)}` maps `span ℤ B` into `span ℤ B_{[d..n)}`. -/
theorem projVec_mem_span_tail {n d : ℕ} {b : Fin n → E} (hdn : d ≤ n) {u : E}
    (hu_mem : u ∈ Submodule.span ℤ (Set.range b)) :
    projVec b d u ∈ Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hu_mem
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  by_cases hid : (i : ℕ) < d
  · rw [projVec_eq_zero_of_lt b hid, smul_zero]
    exact Submodule.zero_mem _
  · let t : Fin (n - d) := ⟨i - d, by omega⟩
    have hti : (⟨d + t, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [t]; omega)
    exact Submodule.smul_mem _ (c i)
      (Submodule.subset_span ⟨t, by simp [projBlock_eq_projVec, hti]⟩)

/-- If `λ₁(B) < λ₁(B_{[0..d)})` and `B_{[d..n)}` is `β`-SVP-reduced, then `‖b*_d‖ ≤ β · λ₁(B)`. -/
theorem norm_gramSchmidt_le_of_isSVPReduced_tail {n d : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdn : d < n) {β : ℝ}
    (hbeta : IsSVPReduced β (projBlock b d (n - d) (by omega)))
    (hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) :
    ‖gramSchmidt ℝ b ⟨d, hdn⟩‖ ≤ β * ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hdn
  have hβ_pos : 0 < β :=
    lt_of_lt_of_le zero_lt_one (hbeta.one_le (linearIndependent_projBlock hli _))
  obtain ⟨u, hu_mem, hu0, hu_min⟩ := exists_shortest_vector_span hli hn0
  have hu_not_mem : u ∉ Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))) := fun hm =>
    hlt.not_ge (hu_min ▸ ZLattice.minimum_le_norm hm hu0)
  have hπu0 : projVec b d u ≠ 0 := projVec_ne_zero_of_not_mem_prefix hli hdn.le hu_mem hu_not_mem
  have hπu_mem := projVec_mem_span_tail hdn.le hu_mem
  obtain ⟨hnd, hβ_le⟩ := hbeta
  rw [projBlock_zero_eq_gramSchmidt b (by omega) hnd] at hβ_le
  have hmin_le :
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega)))) ≤
      ‖projVec b d u‖ := ZLattice.minimum_le_norm hπu_mem hπu0
  exact hβ_le.trans (mul_le_mul_of_nonneg_left
    (hmin_le.trans ((norm_projVec_le b d u).trans_eq hu_min)) hβ_pos.le)

/-- **Lemma 2.2(1) (The gluing lemma, SVP)** of `[AggarwalLiNguyenStephensDavidowitz2019]`
(§2.3, p. 9): if `b : Fin n → E` is `ℝ`-linearly independent, `0 < d < n`, `B_{[d..n)}` is
`β`-SVP-reduced, `‖b 0‖ ≤ α · ‖b*_d‖`, and `λ₁(B) < λ₁(B_{[0..d)})`, then `b` is
`(α · β)`-SVP-reduced. -/
theorem gluing_svp {n d : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hdn : d < n) {α β : ℝ}
    (hbeta : IsSVPReduced β (projBlock b d (n - d) (by omega)))
    (hgap : ‖b ⟨0, lt_trans hd0 hdn⟩‖ ≤ α * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖)
    (hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) :
    IsSVPReduced (α * β) b := by
  have hn0 : 0 < n := lt_trans hd0 hdn
  have hgs_le := norm_gramSchmidt_le_of_isSVPReduced_tail hli hdn hbeta hlt
  have hα0 : 0 ≤ α := by
    have hpos : 0 < ‖gramSchmidt ℝ b ⟨d, hdn⟩‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)
    have hb0_pos : 0 < ‖b ⟨0, hn0⟩‖ := norm_pos_iff.2 (hli.ne_zero _)
    by_contra! hlt0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hlt0.le hpos.le]
  refine ⟨hn0, hgap.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hgs_le hα0

private theorem latticeDet_span_eq_projBlock_add_tail {n d : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdn : d ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range b)) =
      latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
        latticeDet (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega)))) := by
  conv_lhs => rw [← projBlock_zero_self b]
  rw [latticeDet_span_projBlock_congr b rfl (Nat.add_sub_of_le hdn).symm (by omega) (by omega),
    latticeDet_span_projBlock_add hli (a := 0) (l₁ := d) (l₂ := n - d) (by omega),
    latticeDet_span_projBlock_congr b (zero_add d) rfl (by omega) (by omega)]

/-- **Lemma 2.2(2) (The gluing lemma, HSVP)** of `[AggarwalLiNguyenStephensDavidowitz2019]`
(§2.3, p. 9): if `b : Fin n → E` is `ℝ`-linearly independent, `0 < d < n`, `0 ≤ η`,
`B_{[0..d)}` is `η^(d-1)`-HSVP-reduced, `B_{[d..n)}` is `η^(n-d-1)`-HSVP-reduced, and
`‖b 0‖ ≤ η^(2d) · ‖b*_d‖`, then `b` is `η^(n-1)`-HSVP-reduced. -/
theorem gluing_hsvp {n d : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hdn : d < n) {η : ℝ} (hη : 0 ≤ η)
    (hp1 : IsHSVPReduced (η ^ ((d : ℝ) - 1)) (projBlock b 0 d (by omega)))
    (hp2 : IsHSVPReduced (η ^ (((n - d : ℕ) : ℝ) - 1)) (projBlock b d (n - d) (by omega)))
    (hgap : ‖b ⟨0, lt_trans hd0 hdn⟩‖ ≤ η ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖) :
    IsHSVPReduced (η ^ ((n : ℝ) - 1)) b := by
  have hn0 : 0 < n := lt_trans hd0 hdn
  have hnd : 0 < n - d := Nat.sub_pos_of_lt hdn
  have h1_pow := isHSVPReduced_pow_le hd0 hp1
  rw [show projBlock b 0 d (by omega) ⟨0, hd0⟩ = b ⟨0, hn0⟩ by
    simp [projBlock_eq_projVec, projVec_zero]] at h1_pow
  have h2_pow := isHSVPReduced_pow_le hnd hp2
  rw [projBlock_zero_eq_gramSchmidt b (by omega) hnd] at h2_pow
  have hη_pos : 0 < η := by
    by_contra! hle0
    have h0 : η = 0 := le_antisymm hle0 hη
    rw [h0, zero_pow (by omega), zero_mul] at hgap
    exact hli.ne_zero ⟨0, hn0⟩ (norm_eq_zero.1 (le_antisymm hgap (norm_nonneg _)))
  have hcoeff_eq : (η ^ (2 * d)) ^ (n - d) * (η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
      (η ^ ((d : ℝ) - 1)) ^ d = (η ^ ((n : ℝ) - 1)) ^ n := by
    rw [← pow_mul, ← Real.rpow_natCast η (2 * d * (n - d)),
      ← Real.rpow_natCast (η ^ (((n - d : ℕ) : ℝ) - 1)) (n - d),
      ← Real.rpow_natCast (η ^ ((d : ℝ) - 1)) d, ← Real.rpow_natCast (η ^ ((n : ℝ) - 1)) n,
      ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hη_pos.le,
      ← Real.rpow_add hη_pos, ← Real.rpow_add hη_pos]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdn.le]
    ring
  have hpow_n : ‖b ⟨0, hn0⟩‖ ^ n ≤
      (η ^ ((n : ℝ) - 1)) ^ n * latticeDet (Submodule.span ℤ (Set.range b)) := by
    calc ‖b ⟨0, hn0⟩‖ ^ n
        = ‖b ⟨0, hn0⟩‖ ^ (n - d) * ‖b ⟨0, hn0⟩‖ ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hdn.le]
      _ ≤ (η ^ (2 * d) * ‖gramSchmidt ℝ b ⟨d, hdn⟩‖) ^ (n - d) *
            ((η ^ ((d : ℝ) - 1)) ^ d *
              latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) := by gcongr
      _ ≤ (η ^ (2 * d)) ^ (n - d) *
            ((η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
              latticeDet (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))))) *
            ((η ^ ((d : ℝ) - 1)) ^ d *
              latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega))))) := by
          rw [mul_pow]; gcongr
          exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hη_pos.le _) _) (latticeDet_nonneg _)
      _ = ((η ^ (2 * d)) ^ (n - d) * (η ^ (((n - d : ℕ) : ℝ) - 1)) ^ (n - d) *
            (η ^ ((d : ℝ) - 1)) ^ d) *
            (latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 d (by omega)))) *
              latticeDet (Submodule.span ℤ (Set.range (projBlock b d (n - d) (by omega))))) := by
          ring
      _ = (η ^ ((n : ℝ) - 1)) ^ n *
            latticeDet (Submodule.span ℤ (Set.range b)) := by
          rw [hcoeff_eq, latticeDet_span_eq_projBlock_add_tail hli hdn.le]
  have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_n
    (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) hn0.ne',
    Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hη _) _) (latticeDet_nonneg _),
    Real.pow_rpow_inv_natCast (Real.rpow_nonneg hη _) hn0.ne'] at hrpow
  exact ⟨hn0, hrpow⟩

end LocalConditions

end Cslib.Algorithms.LatticeReduction
