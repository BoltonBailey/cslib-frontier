/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageProjection
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageParameters
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHeight
import CslibFrontier.Tactic.TotalDegree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Bounded-degree separation of a polynomial image

For a polynomial map with `h` parameters and coordinate degrees at most `d ≥ 1`,
a formal equation separating a point from the image can be replaced by one of
degree at most `d ^ h`. This holds over every field, even for an infinite family
of coordinates, since each equation mentions only finitely many coordinates.

Over an infinite field, formal relations are precisely the equations vanishing
on the image, so the degree bound gives a test for membership in its affine closure.
Independent parameters complete the image to full dimension. Successive projections
preserve the exterior point and the algebraic dimension, giving a hypersurface
whose equation is bounded by filtered dimension comparison. To handle arbitrary
fields, extend scalars to an infinite field and descend the equation by applying
a linear functional to its coefficients.

This gives the bounded-relation criterion used at the start of the proof
of prime descent in [OpenAI2026HamiltonianPermanent, Section 17]. Here the
maps are polynomial and the field need not be algebraically closed.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_bounded_image_separator` replaces any separating relation
  by one of bounded degree.
* `Cslib.ForMathlib.MvPolynomial.mem_imageClosure_iff_bounded_relations` characterizes membership
  in the affine closure over an infinite field using only those bounded relations.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Algebra Set

variable {K : Type*} [Field K]

section

variable [Infinite K]

private theorem exists_separator_of_spanning {m h d : ℕ} (Y : Fin m → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)]
    (F : MvPolynomial (Fin m) K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial (Fin m) K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  have hm : h + 1 ≤ m := by
    by_contra! hh
    have hcard : m ≤ h := by omega
    have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K Y
      (by simpa only [Cardinal.mk_fin, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_natCast,
        Nat.cast_le] using hcard)
    exact hc (hi.1.eq_zero_of_aeval_eq_zero F hF ▸ map_zero _)
  obtain ⟨L, P, hL, hL0, -, hP, hP0, hs⟩ :=
    exists_projection_to_succ_of_separator_preserving_span hm Y F hF hc
  have := hs inferInstance
  refine exists_separator_of_hypersurface_projection Y hY L hL 0
    (height_ker_aeval_eq_one_of_spanning _) ?_
  rw [_root_.funext hL0]
  intro hmem
  exact hP0 (hmem P (by rwa [← ker_aeval_eq_vanishingIdeal_range]))

private theorem exists_separator_of_finite_spanning {ι : Type*} [Finite ι] {h d : ℕ}
    (Y : ι → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)]
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  let e := Finite.equivFin ι
  let Z := Y ∘ e.symm
  have : Algebra.IsAlgebraic (adjoin K (range Z)) (MvPolynomial (Fin h) K) := by
    rw [show range Z = range Y from e.symm.surjective.range_comp Y]
    infer_instance
  have hz : aeval Z (rename e F) = 0 := by
    rw [aeval_rename, show Z ∘ e = Y by funext j; simp [Z]]
    exact hF
  have h0 : eval 0 (rename e F) ≠ 0 := by simpa [eval_rename] using hc
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_separator_of_spanning Z (fun i => hY (e.symm i)) _ hz h0
  refine ⟨rename e.symm Q, (totalDegree_rename_le _ _).trans hQ, ?_, ?_⟩
  · rwa [aeval_rename]
  · simpa [eval_rename] using hQ0

/-- Any equation separating the origin from a finite polynomial image can be
replaced by one of degree at most `d ^ h`, independent of the output dimension. -/
private theorem exists_bounded_separator_at_zero {ι : Type*} [Finite ι] {h d : ℕ} (hd : 1 ≤ d)
    (Y : ι → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  obtain ⟨s, hs, hi, hspan⟩ := exists_independent_image_parameters Y
  have := ((finite_range (X : Fin h → MvPolynomial (Fin h) K)).subset hs).to_subtype
  let Z := Sum.elim ((↑) : s → MvPolynomial (Fin h) K) Y
  have hZ (i) : (Z i).totalDegree ≤ d := by
    cases i with
    | inl z =>
      obtain ⟨j, hj⟩ := hs z.property
      change z.val.totalDegree ≤ d
      rw [← hj, totalDegree_X]
      exact hd
    | inr j => exact hY j
  have hz : aeval Z (rename Sum.inr F) = 0 := by rwa [aeval_rename]
  have h0 : eval 0 (rename (Sum.inr (α := s)) F) ≠ 0 := by simpa [eval_rename] using hc
  obtain ⟨P, hP, hp, hp0⟩ := exists_separator_of_finite_spanning Z hZ _ hz h0
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_separator_of_independent_parameters Y _ hi 0 0 P hp
    (by simpa [show Sum.elim (fun _ : s => (0 : K)) (0 : ι → K) = 0 by
          funext i; cases i <;> rfl] using hp0)
  exact ⟨Q, hQ.trans hP, hr, hQ0⟩

private theorem exists_bounded_image_separator_infinite {σ ι : Type*} [Finite σ] [Finite ι]
    {d : ℕ} (hd : 1 ≤ d)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval c F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ Nat.card σ ∧ aeval Y Q = 0 ∧ eval c Q ≠ 0 := by
  let e := Finite.equivFin σ
  let Z (i : ι) := rename e (Y i) - C (c i)
  let L (i : ι) : MvPolynomial ι K := X i + C (c i)
  let M (i : ι) : MvPolynomial ι K := X i - C (c i)
  have hZ i : (Z i).totalDegree ≤ d :=
    (totalDegree_sub_C_le ..).trans ((totalDegree_rename_le _ _).trans (hY i))
  have hz : aeval Z (aeval L F) = 0 := by
    rw [comp_aeval_apply, show (fun i => aeval Z (L i)) = (fun i => rename e (Y i)) by
      funext i; simp [Z, L], ← rename_aeval, hF, map_zero]
  have h0 : eval 0 (aeval L F) ≠ 0 := by
    change aeval (0 : ι → K) (aeval L F) ≠ 0
    rw [comp_aeval_apply, show (fun i => aeval (0 : ι → K) (L i)) = c by funext i; simp [L]]
    exact hc
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_bounded_separator_at_zero hd Z hZ _ hz h0
  refine ⟨aeval M Q, (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i =>
    (totalDegree_sub_C_le ..).trans (by simp)) Q).trans hQ, ?_, ?_⟩
  · apply (rename_injective (R := K) e e.injective)
    rw [map_zero, rename_aeval, comp_aeval_apply,
      show (fun i => aeval (fun j => rename e (Y j)) (M i)) = Z by funext i; simp [M, Z]]
    exact hr
  · change aeval c (aeval M Q) ≠ 0
    rw [comp_aeval_apply, show (fun i => aeval c (M i)) = 0 by funext i; simp [M]]
    exact hQ0

end

/-- Descend a separating equation by applying a linear functional to each coefficient.
Choosing the functional to detect the value at the given point preserves separation. -/
private theorem descend_separator {L σ ι : Type*} [Field L] [Algebra K L]
    (Y : ι → MvPolynomial σ K) (c : ι → K) (Q : MvPolynomial ι L)
    (hr : aeval (fun i => map (algebraMap K L) (Y i)) Q = 0)
    (hc : eval (algebraMap K L ∘ c) Q ≠ 0) :
    ∃ P : MvPolynomial ι K, P.totalDegree ≤ Q.totalDegree ∧ aeval Y P = 0 ∧ eval c P ≠ 0 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hc
  have hmul (a : L) (b : K) : g (a * algebraMap K L b) = g a * b := by
    rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ m ∈ Q.support, monomial m (g (Q.coeff m)), ?_, ?_, ?_⟩
  · total_degree
  · ext m
    rw [Q.as_sum] at hr
    have h := congrArg (fun p : MvPolynomial σ L => g (p.coeff m)) hr
    simpa only [map_sum, coeff_sum, aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod,
      ← map_pow, ← map_prod, coeff_map, hmul,
      AddMonoidAlgebra.coeff_zero, zero_apply, map_zero] using h
  · rw [Q.as_sum] at hg
    simpa only [map_sum, eval_monomial, Function.comp_apply, Finsupp.prod,
      ← map_pow, ← map_prod, hmul] using hg

/-- Over any field, a formal polynomial relation separating a point from a parametric
image can be replaced by one of degree at most `d ^ (Nat.card σ)`. The output coordinates
may be indexed by any type. -/
theorem exists_bounded_image_separator {σ ι : Type*} [Finite σ] {d : ℕ} (hd : 1 ≤ d)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval c F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ Nat.card σ ∧ aeval Y Q = 0 ∧ eval c Q ≠ 0 := by
  obtain ⟨n, f, -, P, rfl⟩ := exists_fin_rename F
  rw [aeval_rename] at hF
  rw [eval_rename] at hc
  let L := FractionRing (Polynomial K)
  let φ := algebraMap K L
  have : Infinite L := Infinite.of_injective _ (IsFractionRing.injective (Polynomial K) L)
  have hr : aeval (fun i => map φ ((Y ∘ f) i)) (map φ P) = 0 := by
    rw [← map_aeval_eq_aeval_map_map φ (Y ∘ f), hF, map_zero]
  have hs : eval (φ ∘ (c ∘ f)) (map φ P) ≠ 0 := by
    rw [← map_eval]
    exact (map_ne_zero_iff φ φ.injective).mpr hc
  obtain ⟨Q, hQ, hrel, hsep⟩ := exists_bounded_image_separator_infinite hd _
    (fun i => (totalDegree_map_le φ _).trans (hY (f i))) _ _ hr hs
  obtain ⟨R, hR, hrR, hsR⟩ := descend_separator (Y ∘ f) (c ∘ f) Q hrel hsep
  exact ⟨rename f R, by total_degree, by rwa [aeval_rename],
    by rwa [eval_rename]⟩

/-- Membership in the affine closure of a polynomial image over an infinite field
is detected by its equations of degree at most `d ^ (Nat.card σ)`, even for an infinite
family of output coordinates. -/
theorem mem_imageClosure_iff_bounded_relations [Infinite K] {σ ι : Type*} [Finite σ] {d : ℕ}
    (hd : 1 ≤ d) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K) :
    c ∈ zeroLocus K (vanishingIdeal K (range fun x : σ → K => fun i => eval x (Y i))) ↔
      ∀ F : MvPolynomial ι K, F.totalDegree ≤ d ^ Nat.card σ →
        F ∈ vanishingIdeal K (range fun x : σ → K => fun i => eval x (Y i)) → eval c F = 0 := by
  rw [← ker_aeval_eq_vanishingIdeal_range]
  constructor
  · exact fun hc F _ hF => hc F hF
  · intro hb F hF
    by_contra hn
    obtain ⟨Q, hQ, hr, hc⟩ := exists_bounded_image_separator hd Y hY c F hF hn
    exact hc (hb Q hQ hr)

end Cslib.ForMathlib.MvPolynomial
