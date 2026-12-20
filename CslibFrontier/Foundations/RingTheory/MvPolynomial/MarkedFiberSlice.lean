/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.OutputFiberSlice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Foundations.RingTheory.FiniteGeometricPoints

/-!
# Geometric points of a linear slice with prescribed outputs

`Cslib.ForMathlib.MvPolynomial.exists_marked_fiber_slice_of_ideal` chooses linear forms over a
coefficient semiring which cut the given output fiber down to a finite nonempty
set of points over every algebraically closed extension of the base field.

The degree bounds may be checked in any quotient between the output ideal and
its radical. In particular one can work in the reduced fiber without changing
the set of points in the conclusion.
-/

public section

open Algebra Set _root_.MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {k R E O : Type*} [Field k] [CommRing R] [Algebra k R]
variable [CommSemiring E] [Algebra E k] [FaithfulSMul E k] [Algebra E R] [IsScalarTower E k R]

/-- Choose at most one linear form per remaining coordinate to cut the prescribed
output fiber to a finite nonempty set of geometric points. The choice works
simultaneously over all algebraically closed extension fields. -/
theorem exists_marked_fiber_slice_of_ideal {h : ℕ} (z : Fin h → R) (o : O → R)
    (c : O → k) (hgen : adjoin k (range (Sum.elim o z)) = ⊤)
    (J : Ideal R) (hIJ : outputFiberIdeal o c ≤ J) (hJI : J ≤ (outputFiberIdeal o c).radical)
    (hp : J ≠ ⊤)
    (hrel : ∀ r ≤ h, ∀ w : Fin r → Fin h → E,
      let y := fun i => Ideal.Quotient.mk J (∑ j, w i j • z j)
      ¬AlgebraicIndependent k y → ∃ (P : MvPolynomial (Fin r) k) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree < G.card) :
    ∃ r ≤ h, ∃ w : Fin r → Fin h → E,
      ∀ (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K],
      let pts := {g : R →ₐ[k] K | (∀ i, g (o i) = algebraMap k K (c i)) ∧
        ∀ i, g (∑ j, w i j • z j) = 0}
      pts.Finite ∧ pts.Nonempty := by
  obtain ⟨r, hr, w, hH, hfin⟩ := exists_outputFiber_linear_slice z o c hgen J hIJ hp hrel
  refine ⟨r, hr, w, fun K _ _ _ => ?_⟩
  let π := Ideal.Quotient.mkₐ k J
  let H := Ideal.span (range fun i => π (∑ j, w i j • z j))
  let f (g : (R ⧸ J) →ₐ[k] K) := g.comp π
  have : Module.Finite k ((R ⧸ J) ⧸ H) := hfin
  have hfp := Cslib.ForMathlib.Ideal.finite_geometric_fiber (k := k) (K := K) H
  have hnp := Cslib.ForMathlib.Ideal.nonempty_geometric_fiber (k := k) (K := K) H hH
  let pts := {g : R →ₐ[k] K | (∀ i, g (o i) = algebraMap k K (c i)) ∧
    ∀ i, g (∑ j, w i j • z j) = 0}
  have hpts : f '' {g | H ≤ RingHom.ker g.toRingHom} = pts := by
    ext g
    constructor
    · rintro ⟨b, hb, rfl⟩
      constructor
      · intro i
        have h0 : π (o i - algebraMap k R (c i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ (Ideal.subset_span (Set.mem_range_self i)))
        have hh : π (o i) = algebraMap k (R ⧸ J) (c i) := by
          simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using h0
        exact (congrArg b hh).trans (b.commutes _)
      · intro i
        exact hb (Ideal.subset_span (Set.mem_range_self i))
    · rintro ⟨ho, hz⟩
      have hJ : J ≤ RingHom.ker g.toRingHom := by
        apply hJI.trans ((RingHom.ker_isPrime g.toRingHom).radical_le_iff.mpr ?_)
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change g (o i - algebraMap k R (c i)) = 0
        simp [ho]
      let b := Ideal.Quotient.liftₐ J g hJ
      have hb : f b = g := Ideal.Quotient.liftₐ_comp J g hJ
      refine ⟨b, Ideal.span_le.mpr ?_, hb⟩
      rintro _ ⟨i, rfl⟩
      change (f b) (∑ j, w i j • z j) = 0
      rw [hb, hz]
  change pts.Finite ∧ pts.Nonempty
  rw [← hpts]
  exact ⟨hfp.image f, hnp.image f⟩

end Cslib.ForMathlib.MvPolynomial
