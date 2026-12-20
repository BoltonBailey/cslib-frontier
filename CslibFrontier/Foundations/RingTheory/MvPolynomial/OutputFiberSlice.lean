/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.AffineLinearSlice
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Linear slices after fixing output coordinates

Fixing the outputs of a finitely generated algebra leaves the remaining chart
coordinates as generators. Thus the same grid bound as in `AffineLinearSlice`
cuts a proper fiber to a nonzero finite algebra. The chosen ideal may impose
additional relations, as in the reduced fiber used for advice.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_outputFiber_linear_slice` gives the forms in the original
  chart coordinates.
* `Cslib.ForMathlib.MvPolynomial.outputFiberIdeal_ne_top` witnesses properness using a marked point.
-/

public section

open Algebra Set _root_.MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] {I O : Type*}

/-- The coordinate ideal of the prescribed output fiber in an affine chart. -/
@[expose] def outputFiberIdeal (o : O → R) (c : O → k) : Ideal R :=
  Ideal.span (Set.range fun i => o i - algebraMap k R (c i))

/-- A point with the marked outputs makes their fiber algebra nontrivial. -/
theorem outputFiberIdeal_ne_top {A : Type*} [CommRing A] [Nontrivial A] [Algebra k A]
    (o : O → R) (c : O → k) (ξ : R →ₐ[k] A)
    (hξ : ∀ i, ξ (o i) = algebraMap k A (c i)) : outputFiberIdeal o c ≠ ⊤ := by
  apply (lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr (RingHom.ker_ne_top ξ.toRingHom))).ne
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change ξ (o i - algebraMap k R (c i)) = 0
  simp [hξ]

/-- Once the marked outputs are specialized, the other chart coordinates generate
the entire fiber algebra. -/
private theorem adjoin_outputFiber_coordinates (o : O → R) (c : O → k) (z : I → R)
    (J : Ideal R) (hIJ : outputFiberIdeal o c ≤ J)
    (hgen : adjoin k (range (Sum.elim o z)) = ⊤) :
    adjoin k (range ((Ideal.Quotient.mk J) ∘ z)) = ⊤ := by
  let π := Ideal.Quotient.mkₐ k J
  let S := adjoin k (range (π ∘ z))
  have he (i : O) : π (o i) = algebraMap k (R ⧸ J) (c i) := by
    have hz : π (o i - algebraMap k R (c i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ (Ideal.subset_span (Set.mem_range_self i)))
    simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using hz
  have h : adjoin k (range (Sum.elim o z)) ≤ S.comap π := by
    apply adjoin_le
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i =>
      change π (o i) ∈ S
      rw [he]
      exact S.algebraMap_mem _
    | inr i => exact subset_adjoin ⟨i, rfl⟩
  rw [hgen] at h
  apply top_unique
  intro b _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J b
  exact h (show a ∈ (⊤ : Subalgebra k R) from trivial)

section Slice

variable {F E : Type*} [Field F] [Algebra F R] [CommSemiring E] [Algebra E F]
  [FaithfulSMul E F] [Algebra E R] [IsScalarTower E F R]

/-- Fixing the output coordinates leaves at most one linear cut per remaining generator.
Only dependent tuples of linear forms in the fiber need a bounded relation. -/
theorem exists_outputFiber_linear_slice {h : ℕ} (z : Fin h → R) (o : O → R) (c : O → F)
    (hgen : adjoin F (range (Sum.elim o z)) = ⊤)
    (J : Ideal R) (hIJ : outputFiberIdeal o c ≤ J) (hp : J ≠ ⊤)
    (hrel : ∀ r ≤ h, ∀ w : Fin r → Fin h → E,
      let y := fun i => Ideal.Quotient.mk J (∑ j, w i j • z j)
      ¬AlgebraicIndependent F y → ∃ (P : MvPolynomial (Fin r) F) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree < G.card) :
    ∃ r ≤ h, ∃ w : Fin r → Fin h → E,
      let H := Ideal.span (range fun i => Ideal.Quotient.mk J (∑ j, w i j • z j))
      H ≠ ⊤ ∧ Module.Finite F ((R ⧸ J) ⧸ H) := by
  let π := Ideal.Quotient.mkₐ E J
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hp
  have he (w : Fin h → E) : π (∑ j, w j • z j) = ∑ j, w j • (π ∘ z) j := by
    simp only [map_sum, map_smul, Function.comp_apply]
  have hz : adjoin F (range (π ∘ z)) = ⊤ := adjoin_outputFiber_coordinates o c z J hIJ hgen
  obtain ⟨r, hr, w, hw⟩ := exists_subsemiring_linear_slice (E := E) (π ∘ z) hz (by
    intro r hr y hy hdep
    choose w hw using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (hy i)
    have hEq : (fun i => π (∑ j, w i j • z j)) = y := funext fun i => (he _).trans (hw i)
    exact hEq ▸ hrel r hr w (hEq.symm ▸ hdep))
  refine ⟨r, hr, w, ?_⟩
  have eq : (fun i => Ideal.Quotient.mk J (∑ j, w i j • z j)) =
      fun i => ∑ j, w i j • (π ∘ z) j := funext fun i => he (w i)
  exact eq.symm ▸ hw

end Slice

end Cslib.ForMathlib.MvPolynomial
