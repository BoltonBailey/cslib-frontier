/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degree filtration under affine hyperplane cuts

Multiplication by an affine linear form injective on the previous degree piece embeds it
in the kernel of restriction to the hyperplane. Rank-nullity controls the size of
the new filtration without requiring the section to be smooth.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.evalFiltration` is the image of the polynomials of bounded total
  degree.

## Main results

* `Cslib.ForMathlib.MvPolynomial.finrank_section_add_le` gives the first-difference bound at each
  hyperplane cut.
* `Cslib.ForMathlib.MvPolynomial.lift_section_growth` sums lower bounds for the successive
  differences.
* `Cslib.ForMathlib.MvPolynomial.multiplicity_le_of_section_chain` controls the leading coefficient
  after repeated cuts.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Module

variable {k I A B : Type*}

section
variable [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B]

/-- Degree-at-most-N polynomial functions in the given affine coordinates. -/
noncomputable abbrev evalFiltration (k : Type*) [CommSemiring k] {A I : Type*}
    [CommSemiring A] [Algebra k A]
    (x : I → A) (N : ℕ) : Submodule k A :=
  (restrictTotalDegree I k N).map (aeval x).toLinearMap

/-- Evaluation commutes with mapping a filtered piece into another algebra. -/
theorem map_evalFiltration (φ : A →ₐ[k] B) (x : I → A) (N : ℕ) :
    (evalFiltration k x N).map φ.toLinearMap = evalFiltration k (φ ∘ x) N := by
  have h : φ.toLinearMap.comp (aeval x).toLinearMap = (aeval (φ ∘ x)).toLinearMap :=
    LinearMap.ext fun P => comp_aeval_apply x φ P
  rw [evalFiltration, ← Submodule.map_comp, h]

/-- Mapping the coordinates to a new algebra can only decrease the filtered dimensions. -/
theorem finrank_evalFiltration_comp_le [StrongRankCondition k] [Finite I]
    (φ : A →ₐ[k] B) (x : I → A) (N : ℕ) :
    finrank k (evalFiltration k (φ ∘ x) N) ≤ finrank k (evalFiltration k x N) := by
  rw [← map_evalFiltration]
  exact Submodule.finrank_map_le _ _

end

variable [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- An affine linear form vanishing on a section bounds its Hilbert function by the first
difference of the original one when multiplication is injective on the degree-`N` piece. -/
theorem finrank_section_add_le [Finite I] (φ : A →ₐ[k] B) (x : I → A)
    (L : MvPolynomial I k) (hL : L.totalDegree ≤ 1)
    (N : ℕ) (hreg : Set.InjOn (fun a : A => aeval x L * a) (evalFiltration k x N))
    (hzero : φ (aeval x L) = 0) :
    finrank k (evalFiltration k (φ ∘ x) (N + 1)) + finrank k (evalFiltration k x N) ≤
      finrank k (evalFiltration k x (N + 1)) := by
  let W := evalFiltration k x (N + 1)
  let f := φ.toLinearMap.domRestrict W
  let μ := LinearMap.mulLeft k (aeval x L)
  have hμ : ∀ a ∈ evalFiltration k x N, μ a ∈ W := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨L * P, (mem_restrictTotalDegree _ _ _).mpr ?_, (aeval x).map_mul _ _⟩
    have hp := (mem_restrictTotalDegree _ _ _).mp hP
    exact (totalDegree_mul ..).trans ((Nat.add_le_add hL hp).trans_eq (Nat.add_comm 1 N))
  let g := μ.restrict hμ
  have hg : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨a, rfl⟩
    change φ (aeval x L * a.val) = 0
    rw [map_mul, hzero, zero_mul]
  have hgi : Function.Injective g := fun a b hh =>
    Subtype.ext (hreg a.prop b.prop (congrArg Subtype.val hh))
  have he : LinearMap.range f = evalFiltration k (φ ∘ x) (N + 1) := by
    rw [← map_evalFiltration]
    exact LinearMap.range_domRestrict ..
  have h := f.finrank_range_add_finrank_ker
  rw [he] at h
  have hle := (LinearEquiv.ofInjective g hgi).finrank_eq.le.trans (Submodule.finrank_mono hg)
  exact h ▸ Nat.add_le_add_left hle _

/-- Sum the lower bounds for the successive differences of a filtration, allowing a fixed
shift at the preceding section. -/
theorem lift_section_growth (F G : ℕ → ℕ) {s e q : ℕ}
    (h : ∀ N, G (N + 1) + F N ≤ F (N + 1))
    (hg : ∀ N, q * (N + e).choose e ≤ G (N + s)) :
    ∀ N, q * (N + (e + 1)).choose (e + 1) ≤ F (N + (s + 1)) := by
  have hs (N : ℕ) : q * (N + e).choose e ≤ G (N + (s + 1)) := by
    have he : N + e ≤ (N + 1) + e := by omega
    exact (Nat.mul_le_mul_left q (Nat.choose_le_choose e he)).trans (by
      simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 s] using hg (N + 1))
  intro N
  induction N with
  | zero =>
    have hq := hs 0
    simp only [Nat.zero_add, Nat.choose_self, Nat.mul_one] at hq ⊢
    exact hq.trans ((Nat.le_add_right _ _).trans (h s))
  | succ N ih =>
    have hc := h (N + (s + 1))
    have hq := hs (N + 1)
    rw [show (N + 1) + (e + 1) = (N + (e + 1)) + 1 by omega, Nat.choose_succ_succ, Nat.mul_add]
    have he : N + 1 + e = N + (e + 1) := by omega
    rw [he] at hq
    rw [show N + 1 + (s + 1) = (N + (s + 1)) + 1 by omega] at hq ⊢
    exact (Nat.add_le_add hq ih).trans hc

/-- If the initial filtration grows at most like degree `d` in `r + e` parameters and
each of `r` cuts satisfies the first-difference bound, then the coefficient `q` in the
shifted degree-`e` lower bound for the last section is at most `d ^ (r + e)`. -/
theorem multiplicity_le_of_section_chain (H : ℕ → ℕ → ℕ) {r e d q s : ℕ}
    (hroot : ∀ N, H 0 N ≤ (N * d + (r + e)).choose (r + e))
    (hcut : ∀ i < r, ∀ N, H (i + 1) (N + 1) + H i N ≤ H i (N + 1))
    (hleaf : ∀ N, q * (N + e).choose e ≤ H r (N + s)) : q ≤ d ^ (r + e) := by
  suffices aux : ∀ j ≤ r, ∃ c, ∀ N, q * (N + (j + e)).choose (j + e) ≤ H (r - j) (N + c) by
    obtain ⟨c, hc⟩ := aux r le_rfl
    rw [Nat.sub_self] at hc
    apply le_pow_of_shifted_choose_bound (r + e) d q (c * d)
    intro N
    simpa only [Nat.sub_self, Nat.add_mul, Nat.add_assoc] using (hc N).trans (hroot (N + c))
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨s, by simpa only [Nat.zero_add, Nat.sub_zero] using hleaf⟩
  | succ j ih =>
    intro hj
    obtain ⟨c, hc⟩ := ih (by omega)
    have hi : r - (j + 1) < r := by omega
    have he : r - (j + 1) + 1 = r - j := by omega
    have h := lift_section_growth _ _ (fun N => he ▸ hcut _ hi N) hc
    exact ⟨c + 1, by simpa only [Nat.succ_add] using h⟩

end Cslib.ForMathlib.MvPolynomial
