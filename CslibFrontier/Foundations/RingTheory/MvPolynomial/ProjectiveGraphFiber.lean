/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CurveValuation
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface

/-!
# A point of the projective graph over a prescribed affine output

A valuation dominating the output point places all homogeneous ratios in one standard
chart. The Nullstellensatz then specializes their residues back to the algebraically
closed base field. These ratios can include points at parameter infinity.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial IsLocalRing
open Cslib.ForMathlib.ValuationSubring (exists_valuation_at_coordinate_values)
variable {k K I J : Type*} [Field k] [Field K] [Algebra k K]

private theorem exists_regular_chart [Finite I] (V : ValuationSubring K)
    (w : I → K) (hw : ∃ i, w i ≠ 0) :
    ∃ j, w j ≠ 0 ∧ ∀ i, w i / w j ∈ V := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨l, hl⟩ := hw
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => V.valuation (w i))
    ⟨l, Finset.mem_univ _⟩
  have hj' : 0 < V.valuation (w j) :=
    lt_of_lt_of_le ((V.valuation.pos_iff).mpr hl) (hj l (Finset.mem_univ _))
  refine ⟨j, (V.valuation.pos_iff).mp hj', fun i => (V.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀, div_le_one₀ hj']
  exact hj i (Finset.mem_univ i)

/-- One chart of the projective graph has a base-field point above the specified
output. Its coordinates satisfy every relation among the generic ratios and outputs. -/
theorem exists_projective_graph_fiber [IsAlgClosed k] [Finite I]
    (w : I → K) (hw : ∃ i, w i ≠ 0) (y : J → K) (b : J → k)
    (hb : ∀ P : MvPolynomial J k, aeval y P = 0 → eval b P = 0) :
    ∃ j, w j ≠ 0 ∧ ∃ z : I → k, z j = 1 ∧ ∀ P : MvPolynomial (I ⊕ J) k,
      aeval (Sum.elim (fun i => w i / w j) y) P = 0 → eval (Sum.elim z b) P = 0 := by
  obtain ⟨V, σ, hσ, hlift⟩ := exists_valuation_at_coordinate_values y b hb
  choose v hv hr using hlift
  obtain ⟨j, hj, hreg⟩ := exists_regular_chart V w hw
  let u (i : I) : V := ⟨w i / w j, hreg i⟩
  let e := eval₂Hom σ (Sum.elim u v)
  let f := (residue V).comp (eval₂Hom σ u)
  obtain ⟨M, hM, le⟩ := (RingHom.ker f).exists_le_maximal (RingHom.ker_ne_top f)
  obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
  have hpoint (P : MvPolynomial I k) (h : f P = 0) : eval z P = 0 := by
    exact (mem_vanishingIdeal_singleton_iff z P).mp (hz ▸ le h)
  have hmap : V.subtype.comp e = (aeval (R := k) (Sum.elim (fun i => w i / w j) y)).toRingHom := by
    rw [show e = _ from rfl, comp_eval₂Hom]
    congr 1
    · exact RingHom.ext hσ
    · funext i
      cases i with
      | inl i => rfl
      | inr i => exact hv i
  let specialize : MvPolynomial (I ⊕ J) k →+* MvPolynomial I k :=
    eval₂Hom C (Sum.elim X (C ∘ b))
  have hf : f.comp specialize = (residue V).comp e := by
    apply ringHom_ext
    · intro r
      simp [specialize, f, e]
    · rintro (i | i)
      · simp [specialize, f, e]
      · simpa [specialize, f, e] using (hr i).symm
  have he : (eval z).comp specialize = eval (Sum.elim z b) := by
    apply ringHom_ext
    · intro r
      simp [specialize]
    · rintro (i | i) <;> simp [specialize]
  have himg (P : MvPolynomial (I ⊕ J) k) (h : aeval (Sum.elim (fun i => w i / w j) y) P = 0) :
      eval (Sum.elim z b) P = 0 := by
    rw [← he, RingHom.comp_apply]
    apply hpoint
    have hzero : e P = 0 := Subtype.ext ((RingHom.congr_fun hmap P).trans h)
    rw [← RingHom.comp_apply, hf, RingHom.comp_apply, hzero, map_zero]
  refine ⟨j, hj, z, ?_, himg⟩
  have h := himg (X (.inl j) - 1) (by simp [hj])
  simpa only [map_sub, eval_X, Sum.elim_inl, map_one, sub_eq_zero] using h

/-- A point in the affine closure of a polynomial image lifts to a standard chart of
the projective parameter graph. The extra homogeneous coordinate is indexed by `none`. -/
theorem exists_chart_point_of_mem_imageClosure {σ τ : Type*} [Finite σ]
    [IsAlgClosed k] (Y : τ → MvPolynomial σ k) (b : τ → k)
    (hb : b ∈ zeroLocus k (vanishingIdeal k
      (Set.range fun x : σ → k => fun i => eval x (Y i)))) :
    let K := FractionRing (MvPolynomial σ k)
    let φ := algebraMap (MvPolynomial σ k) K
    let w : Option σ → K := Option.elim' 1 (fun i => φ (X i))
    ∃ j, w j ≠ 0 ∧ ∃ z : Option σ → k, z j = 1 ∧ ∀ P : MvPolynomial (Option σ ⊕ τ) k,
      aeval (Sum.elim (fun i => w i / w j) (fun i => φ (Y i))) P = 0 →
        eval (Sum.elim z b) P = 0 := by
  let K := FractionRing (MvPolynomial σ k)
  let φ := algebraMap (MvPolynomial σ k) K
  let w : Option σ → K := Option.elim' 1 (fun i => φ (X i))
  apply exists_projective_graph_fiber w ⟨none, one_ne_zero⟩
  intro P hP
  rw [← ker_aeval_eq_vanishingIdeal_range] at hb
  apply hb P
  change aeval Y P = 0
  apply IsFractionRing.injective (MvPolynomial σ k) K
  rw [map_zero]
  exact (comp_aeval_apply Y (IsScalarTower.toAlgHom k (MvPolynomial σ k) K) P).trans hP

end Cslib.ForMathlib.MvPolynomial
