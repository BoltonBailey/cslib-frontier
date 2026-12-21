/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PrimeDescent
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Nullstellensatz
public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1

/-!
# Specialization of bounded polynomial relations

The characteristic descent in Section 17 of [OpenAI2026HamiltonianPermanent]
uses the integer coefficient matrix of finitely many substituted monomials.
Its kernel over a field consists of exactly the polynomial relations, including
relations with coefficients in extension fields.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset _root_.Matrix
open Cslib.ForMathlib.Matrix (mem_rowSpan_iff_annihilates_kernel exists_prime_preserving_rowSpan)

variable {ι σ : Type*} [Fintype ι]

private theorem coeffMatrix_mulVec_eq_zero_iff {K : Type*} [Field K]
    (P : ι → MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (hs : ∀ i, (P i).support ⊆ s)
    (v : ι → K) :
    (Matrix.of (fun (d : s) i => ((P i).coeff d : K))) *ᵥ v = 0 ↔
      ∑ i, C (v i) * map (Int.castRingHom K) (P i) = 0 := by
  classical
  constructor
  · intro h
    ext d
    simp only [coeff_sum, coeff_C_mul, coeff_map, Int.coe_castRingHom,
      AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hd : d ∈ s
    · simpa [mulVec, dotProduct, mul_comm] using congrFun h ⟨d, hd⟩
    · apply sum_eq_zero
      intro i _
      rw [notMem_support_iff.mp (fun hi => hd (hs i hi)), Int.cast_zero, mul_zero]
  · intro h
    funext d
    simpa [mulVec, dotProduct, coeff_sum, coeff_C_mul, coeff_map, mul_comm] using
      congrArg (fun f : MvPolynomial σ K => f.coeff d) h

/-- Rational vanishing of all linear relations among a finite list of integer
polynomials at the prescribed values survives in every extension of one small
prime field. The number of allowed output coefficients bounds the determinant size. -/
private theorem exists_prime_preserving_linear_relations (P : ι → MvPolynomial σ ℤ) (u : ι → ℤ)
    (s : Finset (σ →₀ ℕ)) (hs : ∀ i, (P i).support ⊆ s) (B b E : ℕ) (hB : 0 < B)
    (hcoeff : ∀ i d, |(P i).coeff d| ≤ B) (hE : 0 < E)
    (hb : E * (s.card.factorial * B ^ s.card) < 2 ^ b)
    (hQ : ∀ v : ι → ℚ, ∑ i, C (v i) * map (Int.castRingHom ℚ) (P i) = 0 →
      ∑ i, v i * (u i : ℚ) = 0) :
    ∃ p, p.Prime ∧ p ≤ (6 * (b + 1)) ^ 2 ∧ ¬p ∣ E ∧
      ∀ (K : Type*) [Field K] [CharP K p] (v : ι → K),
        ∑ i, C (v i) * map (Int.castRingHom K) (P i) = 0 → ∑ i, v i * (u i : K) = 0 := by
  classical
  let A : Matrix s ι ℤ := Matrix.of fun d i => (P i).coeff d
  have hr : (A.map (Int.castRingHom ℚ)).rank ≤ s.card := by
    simpa using (A.map (Int.castRingHom ℚ)).rank_le_card_height
  have hb' := lt_of_le_of_lt (Nat.mul_le_mul_left E (Nat.mul_le_mul (Nat.factorial_le hr)
    (Nat.pow_le_pow_right hB hr))) hb
  obtain ⟨p, hp, hpb, hpE, hrow⟩ := exists_prime_preserving_rowSpan A B b E
    (fun d i => hcoeff i d) hE hb'
  refine ⟨p, hp, hpb, hpE, ?_⟩
  have hu : (fun i => (u i : ℚ)) ∈ Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) :=
    (mem_rowSpan_iff_annihilates_kernel _ _).mpr fun v hv => by
      simpa [dotProduct, mul_comm] using hQ v ((coeffMatrix_mulVec_eq_zero_iff P s hs v).mp hv)
  intro K _ _ v hv
  have h := (mem_rowSpan_iff_annihilates_kernel _ _).mp (hrow K u hu) v
    ((coeffMatrix_mulVec_eq_zero_iff P s hs v).mpr hv)
  simpa [dotProduct, mul_comm] using h

private noncomputable def exponentsLE (σ : Type*) [Finite σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) d).toFinset

private theorem mem_exponentsLE [Finite σ] (d : ℕ) (m : σ →₀ ℕ) :
    m ∈ exponentsLE σ d ↔ m.degree ≤ d := Set.Finite.mem_toFinset _

private theorem card_exponentsLE_le [Fintype σ] (d : ℕ) :
    (exponentsLE σ d).card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : exponentsLE σ d) (i : σ) : Fin (d + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans ((mem_exponentsLE _ _).mp m.prop))⟩
  have hinj : Function.Injective f := by
    intro a b h
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem as_sum_of_support_subset {K : Type*} [CommSemiring K] (F : MvPolynomial σ K)
    (s : Finset (σ →₀ ℕ)) (hs : F.support ⊆ s) :
    F = ∑ d : s, monomial d.val (F.coeff d.val) := by
  classical
  rw [Finset.sum_coe_sort s (fun d => monomial d (F.coeff d))]
  exact F.as_sum.trans (sum_subset hs fun i _ hi => by simp [notMem_support_iff.mp hi])

private theorem cast_prod_monomial {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (v : σ → R) (d : σ →₀ ℕ) :
    φ (d.prod (fun i e => v i ^ e)) = d.prod (fun i e => φ (v i) ^ e) := by
  simp [Finsupp.prod, map_prod]

private theorem substitute_sum_monomial {τ K : Type*} [Field K] (Y : τ → MvPolynomial σ ℤ)
    (T : Finset (τ →₀ ℕ)) (v : T → K) :
    aeval (fun i => map (Int.castRingHom K) (Y i)) (∑ e : T, monomial e.val (v e)) =
      ∑ e, C (v e) * map (Int.castRingHom K) (e.val.prod (fun i k => Y i ^ k)) := by
  simp only [map_sum, aeval_monomial, algebraMap_eq, cast_prod_monomial]

private theorem eval_sum_monomial {τ K : Type*} [Field K] (c : τ → ℤ)
    (T : Finset (τ →₀ ℕ)) (v : T → K) :
    eval (fun i => (c i : K)) (∑ e : T, monomial e.val (v e)) =
      ∑ e, v e * ((e.val.prod (fun i k => c i ^ k) : ℤ) : K) := by
  simp [eval_monomial, Finsupp.prod]

private theorem lt_two_pow_minor_bits (E N H D : ℕ) :
    E * (N.factorial * ((2 ^ Nat.clog 2 H) ^ D) ^ N) <
      2 ^ (Nat.clog 2 E + N * N + Nat.clog 2 H * D * N + 1) := by
  have hfac := (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) N)
  have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) E)
    (Nat.mul_le_mul_right ((((2 : ℕ) ^ Nat.clog 2 H) ^ D) ^ N) hfac)
  simp only [← pow_mul, ← pow_add] at h ⊢
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem eval_eq_zero_of_image_closure {τ L : Type*} [Field L] [CharZero L]
    (Y : τ → MvPolynomial σ ℤ) (c : τ → ℤ)
    (h : (fun i => (c i : L)) ∈ zeroLocus L (vanishingIdeal L (Set.range
      (fun x : σ → L => fun i => eval₂Hom (Int.castRingHom L) x (Y i)))))
    (F : MvPolynomial τ ℚ) (hF : aeval (fun i => map (Int.castRingHom ℚ) (Y i)) F = 0) :
    eval (fun i => (c i : ℚ)) F = 0 := by
  let φ := algebraMap ℚ L
  have heval (z : τ → L) :
      aeval z (map φ F) = eval₂Hom φ z F := by
    simp [aeval_def, eval₂_map, φ]
  have hz := h (map φ F) (by
    rintro _ ⟨x, rfl⟩
    rw [heval]
    let ψ := eval₂Hom φ x
    have ht := map_aeval (fun i => map (Int.castRingHom ℚ) (Y i)) ψ F
    rw [hF, map_zero] at ht
    have hc : ψ.comp (algebraMap ℚ (MvPolynomial σ ℚ)) = φ := by ext q; simp [ψ, φ]
    rw [hc] at ht
    have hφ : φ.comp (Int.castRingHom ℚ) = Int.castRingHom L := Subsingleton.elim _ _
    simpa [ψ, coe_eval₂Hom, eval₂_map, hφ] using ht.symm)
  rw [heval] at hz
  apply φ.injective
  rw [eval₂_comp, map_zero]
  simpa only [Function.comp_def, map_intCast, coe_eval₂Hom] using hz

/-- Bounded-degree relations of an integral polynomial map specialize simultaneously.
The numerical prime bound uses the input dimension, the degrees, and the coefficient
norms of the map. The target dimension does not enter the determinant bound. -/
theorem exists_prime_preserving_bounded_relations {τ L : Type*} [Finite τ] [Fintype σ]
    [Field L] [CharZero L]
    (Y : τ → MvPolynomial σ ℤ) (c : τ → ℤ) (D d H E : ℕ)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hH : ∀ i, (Y i).coeffNorm1 ≤ H)
    (hE : 0 < E)
    (hc : (fun i => (c i : L)) ∈ zeroLocus L (vanishingIdeal L (Set.range
      (fun x : σ → L => fun i => eval₂Hom (Int.castRingHom L) x (Y i))))) :
    let N := (d * D + 1) ^ Fintype.card σ
    let b := Nat.clog 2 E + N * N + Nat.clog 2 H * D * N + 1
    ∃ p, p.Prime ∧ p ≤ (6 * (b + 1)) ^ 2 ∧ ¬p ∣ E ∧
      ∀ (K : Type*) [Field K] [CharP K p] [Infinite K] (F : MvPolynomial τ K), F.totalDegree ≤ D →
        F ∈ vanishingIdeal K (Set.range
          (fun x : σ → K => fun i => eval₂Hom (Int.castRingHom K) x (Y i))) →
        eval (fun i => (c i : K)) F = 0 := by
  classical
  let N := (d * D + 1) ^ Fintype.card σ
  let b := Nat.clog 2 E + N * N + Nat.clog 2 H * D * N + 1
  have hb : E * (N.factorial * ((2 ^ Nat.clog 2 H) ^ D) ^ N) < 2 ^ b := by
    exact lt_two_pow_minor_bits E N H D
  let T := exponentsLE τ D
  let s := exponentsLE σ (d * D)
  let P (v : T) := v.val.prod fun i e => Y i ^ e
  let u (v : T) := v.val.prod fun i e => c i ^ e
  have hdeg (v : T) : (P v).totalDegree ≤ d * D := calc
    _ ≤ ∑ i ∈ v.val.support, ((Y i) ^ v.val i).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ i ∈ v.val.support, v.val i * d := sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hd i))
    _ = v.val.degree * d := (sum_mul ..).symm
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ ((mem_exponentsLE _ _).mp v.prop)
  let B := 2 ^ Nat.clog 2 H
  have hpos : 0 < B := by unfold B; positivity
  have hcoeff (v : T) (e : σ →₀ ℕ) : |(P v).coeff e| ≤ (B ^ D : ℕ) := by
    have hmass : (P v).coeffNorm1 ≤ B ^ D := calc
      _ ≤ ∏ i ∈ v.val.support, ((Y i) ^ v.val i).coeffNorm1 := coeffNorm1_prod_le ..
      _ ≤ ∏ i ∈ v.val.support, B ^ v.val i := prod_le_prod fun i _ =>
        (coeffNorm1_pow_le ..).trans (Nat.pow_le_pow_left
          ((hH i).trans (Nat.le_pow_clog (by decide : 1 < 2) H)) _)
      _ = B ^ v.val.degree := by rw [Finsupp.degree_apply, prod_pow_eq_pow_sum]
      _ ≤ _ := Nat.pow_le_pow_right hpos ((mem_exponentsLE _ _).mp v.prop)
    rw [← Int.natCast_natAbs]
    exact_mod_cast ((P v).natAbs_coeff_le_coeffNorm1 e).trans hmass
  have hb' := lt_of_le_of_lt (Nat.mul_le_mul_left E (Nat.mul_le_mul
    (Nat.factorial_le (card_exponentsLE_le (σ := σ) (d * D)))
    (Nat.pow_le_pow_right (pow_pos hpos D) (card_exponentsLE_le (σ := σ) (d * D))))) hb
  have hcols (v : T) : (P v).support ⊆ s := fun e he =>
    (mem_exponentsLE _ _).mpr ((le_totalDegree he).trans (hdeg v))
  have hQ' (v : T → ℚ) (hv : ∑ i, C (v i) * map (Int.castRingHom ℚ) (P i) = 0) :
      ∑ i, v i * (u i : ℚ) = 0 := by
    rw [← eval_sum_monomial c T v]
    exact eval_eq_zero_of_image_closure Y c hc _ ((substitute_sum_monomial Y T v).trans hv)
  obtain ⟨p, hp, hpb, hpE, h⟩ := exists_prime_preserving_linear_relations P u s hcols _
    b E (pow_pos hpos D) hcoeff hE hb' hQ'
  refine ⟨p, hp, hpb, hpE, ?_⟩
  intro K _ _ _ F hF hvan
  have hY : aeval (fun i => map (Int.castRingHom K) (Y i)) F = 0 := by
    change F ∈ RingHom.ker (aeval _).toRingHom
    rw [ker_aeval_eq_vanishingIdeal_range]
    simpa only [eval_map, coe_eval₂Hom] using hvan
  let v (j : T) := F.coeff j.val
  have hsum := as_sum_of_support_subset F T (fun e he =>
    (mem_exponentsLE _ _).mpr ((le_totalDegree he).trans hF))
  rw [hsum, substitute_sum_monomial Y T v] at hY
  rw [hsum, eval_sum_monomial c T v]
  exact h K v hY

end Cslib.ForMathlib.MvPolynomial
