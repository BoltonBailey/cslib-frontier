/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, polynomial root selection)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.AlgebraicValueBounds
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.ThomSign
public import CslibFrontier.Foundations.Algebra.Polynomial.SignLabelPolynomialBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

/-!
# Short derivative fingerprints and integer root labels

A bounded prime and one field parameter determine weights that compress the positive-order
derivative signs of a real polynomial into an integer (`derivativeFingerprint`), distinguishing
all real roots (`exists_derivativeFingerprint_injOn_roots`).

The test at slot zero is the qualifying polynomial. The other slots are the positive
derivative orders of the source, weighted by the modular powers used in its derivative
fingerprint. At a real root the resulting integer polynomial has a uniform sign margin.
A bounded fingerprint selects any prescribed root at which the qualifying test is positive.

Adapted from `FiniteFeatureSeparator`, `FingerprintRootSelection`, and
`FingerprintIntegerRootLabels` in lean-canny at commit
`970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace Polynomial

open scoped BigOperators
open Cslib.ForMathlib.Polynomial (derivativeSign)

/-- Weight the signs of derivative orders one through `D` by the least residues of powers
of `t` modulo `p`. In particular, order one has weight `1 % p`. -/
@[expose] noncomputable def derivativeFingerprint (q : Polynomial ℝ) (D p t : ℕ) (x : ℝ) : ℤ :=
  ∑ i : Fin D, ((t ^ i.val % p : ℕ) : ℤ) * (derivativeSign q x (i.val + 1) : ℤ)

/-- At a positive modulus, the target magnitude is at most the degree bound times the modulus. -/
theorem natAbs_derivativeFingerprint_le (q : Polynomial ℝ) (D p t : ℕ) (x : ℝ)
    (hp : 0 < p) : (q.derivativeFingerprint D p t x).natAbs ≤ D * p := by
  refine (Int.natAbs_sum_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ p fun i _ => ?_).trans (by simp)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (Nat.mod_lt _ hp).le
    (by cases derivativeSign q x (i.val + 1) <;> decide)).trans_eq (Nat.mul_one _)

private theorem exists_injective_powerSum {K τ : Type*} [Field K] [Fintype K] [Fintype τ]
    {D : ℕ} (a : τ → Fin D → K) (ha : Function.Injective a)
    (hK : D * Fintype.card τ ^ 2 < Fintype.card K) :
    ∃ t : K, Function.Injective (fun x => ∑ i, a x i * t ^ i.val) := by
  classical
  have hQ : (∏ q ∈ (Finset.univ : Finset τ).offDiag, ofFn D (a q.1 - a q.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hq he => (Finset.mem_offDiag.mp hq).2.2 <|
      ha (sub_eq_zero.mp (injective_ofFn D (he.trans (ofFn D).map_zero.symm)))
  have hdeg : (∏ q ∈ (Finset.univ : Finset τ).offDiag, ofFn D (a q.1 - a q.2)).natDegree ≤
      D * Fintype.card τ ^ 2 :=
    (natDegree_prod_le _ _).trans <| (Finset.sum_le_card_nsmul _ _ D fun _ _ =>
      natDegree_le_iff_coeff_eq_zero.mpr fun _ hk => ofFn_coeff_eq_zero_of_ge _ hk.le).trans <|
      (Nat.mul_le_mul_right D (Finset.card_le_univ _)).trans_eq (by simp [pow_two, mul_comm])
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card _ hQ
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hdeg.trans_lt hK)
  rw [eval_prod] at ht
  exact ⟨t, fun x y he => by_contra fun hxy => Finset.prod_ne_zero_iff.mp ht (x, y)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy⟩) <| by
      simp [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, Finset.sum_sub_distrib, he]⟩

/-- A prime and a parameter with bit lengths logarithmic in `D + 2` distinguish all real
roots of a nonzero polynomial of degree at most `D`. Every prescribed real root has a
unique integer fingerprint for this choice of parameters. -/
theorem exists_derivativeFingerprint_injOn_roots (q : Polynomial ℝ) (hq : q ≠ 0) {D : ℕ}
    (hD : q.natDegree ≤ D) :
    ∃ p t : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 2 * (D ^ 3 + 2) ∧ t < p ∧
      Set.InjOn (q.derivativeFingerprint D p t) {x | q.IsRoot x} := by
  classical
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (D ^ 3 + 2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let S := q.roots.toFinset
  have hsign_inj {s u : SignType} (h : ((s : ℤ) : ZMod p) = ((u : ℤ) : ZMod p)) : s = u := by
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_eq_intCast_iff_dvd_sub (s : ℤ) (u : ℤ) p).mp h)
      (Int.natAbs_natCast p ▸
        (by cases s <;> cases u <;> decide : ((u : ℤ) - (s : ℤ)).natAbs ≤ 2).trans_lt (by omega))
    cases s <;> cases u <;> simp_all
  have hi : Function.Injective (fun (x : S) (i : Fin D) =>
      ((derivativeSign q x (i.val + 1) : ℤ) : ZMod p)) := fun x y he => by
    refine Subtype.ext <| q.injOn_derivativeSign_roots hq hD
      ((mem_roots hq).mp (Multiset.mem_toFinset.mp x.property))
      ((mem_roots hq).mp (Multiset.mem_toFinset.mp y.property)) ?_
    ext i
    exact hsign_inj (congrFun he i)
  have hK : D * Fintype.card S ^ 2 < Fintype.card (ZMod p) :=
    (Nat.mul_le_mul_left D (Nat.pow_le_pow_left
      ((Fintype.card_coe S ▸ q.roots.toFinset_card_le.trans (card_roots' q)).trans hD) 2)).trans_lt
      <| (show D * D ^ 2 = D ^ 3 by ring) ▸ (ZMod.card p).symm ▸ (by omega)
  obtain ⟨t, ht⟩ := exists_injective_powerSum _ hi hK
  have hf (x : ℝ) : (q.derivativeFingerprint D p t.val x : ZMod p) =
      ∑ i : Fin D, ((derivativeSign q x (i.val + 1) : ℤ) : ZMod p) * t ^ i.val := by
    simp only [derivativeFingerprint, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, mul_comm]
  exact ⟨p, t.val, hp, by omega, hu, ZMod.val_lt t, fun x hx y hy hxy => congrArg Subtype.val <|
    ht (a₁ := ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hx)⟩)
      (a₂ := ⟨y, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hy)⟩)
      ((hf x).symm.trans ((congrArg Int.cast hxy).trans (hf y)))⟩

/-- Slot zero qualifies a root. Slot `i.succ` tests derivative order `i.val + 1`. -/
@[expose] noncomputable def fingerprintRootLabelTests (p q : ℤ[X]) (D : ℕ) :
    Fin (D + 1) → ℤ[X] :=
  Fin.cases q (fun i => derivative^[i.val + 1] p)

/-- Clear the weighted derivative-sign label for a prescribed integer fingerprint.
`D` bounds the degrees, `b` bounds the base-two norm exponents, and the weights
are the least residues of powers of `t` modulo `μ`. -/
@[expose] noncomputable def fingerprintIntegerRootLabel (p q : ℤ[X]) (D b μ t : ℕ)
    (target : ℤ) : ℤ[X] :=
  fingerprintLabelPolynomial (derivativeRootLabelPrecision D b) (D * μ)
    (fingerprintRootLabelTests p q D)
    (fun i => t ^ i.val % μ) target

private theorem sum_fingerprint_weights_le (D μ t : ℕ) (hμ : 0 < μ) :
    ∑ i : Fin D, t ^ i.val % μ ≤ D * μ :=
  (Finset.sum_le_card_nsmul _ _ μ fun _ _ => (Nat.mod_lt _ hμ).le).trans (by simp)

private theorem fingerprintRootLabelTests_bounds {D b : ℕ} {p q : ℤ[X]}
    (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (hpb : p.coeffNorm1 ≤ 2 ^ b) (hqb : q.coeffNorm1 ≤ 2 ^ b) (i : Fin (D + 1)) :
    let g := fingerprintRootLabelTests p q D i
    g.natDegree ≤ D ∧ g.coeffNorm1 ≤ 2 ^ iterateDerivativeNormExponent D b :=
  Fin.cases ⟨hqD, hqb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))⟩
    (fun _ => ⟨(natDegree_iterate_derivative p _).trans ((Nat.sub_le _ _).trans hpD),
      coeffNorm1_iterate_derivative_le_two_pow p hpD hpb _⟩) i

/-- Degree and coefficient norm bounds for every label with a bounded target fingerprint. -/
theorem fingerprintIntegerRootLabel_bounds {D b μ : ℕ} {p q : ℤ[X]} (t : ℕ) {target : ℤ}
    (hμ : 0 < μ) (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (hpb : p.coeffNorm1 ≤ 2 ^ b) (hqb : q.coeffNorm1 ≤ 2 ^ b)
    (ht : target.natAbs ≤ D * μ) :
    let B := derivativeRootLabelPrecision D b
    let label := fingerprintIntegerRootLabel p q D b μ t target
    label.natDegree ≤ fingerprintLabelDegreeBound D B (D * μ) D ∧
      label.coeffNorm1 ≤
        2 ^ fingerprintLabelNormExponent D B (D * μ) (iterateDerivativeNormExponent D b) :=
  fingerprintLabelPolynomial_bounds _ _ _ _ _
    (fun i => (fingerprintRootLabelTests_bounds hpD hqD hpb hqb i).1)
    (fun i => (fingerprintRootLabelTests_bounds hpD hqD hpb hqb i).2)
    (sum_fingerprint_weights_le D μ t hμ) ht

/-- At a real root the label has magnitude at least one half. Its sign is positive exactly
when the qualifying polynomial is positive and the derivative fingerprint equals the target. -/
theorem eval₂_fingerprintIntegerRootLabel_margin {D b μ : ℕ} {p q : ℤ[X]}
    (hp : p ≠ 0) (t : ℕ) (target : ℤ) (hμ : 0 < μ)
    (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (hpb : p.coeffNorm1 ≤ 2 ^ b) (hqb : q.coeffNorm1 ≤ 2 ^ b)
    {x : ℝ} (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    let y := (fingerprintIntegerRootLabel p q D b μ t target).eval₂ (Int.castRingHom ℝ) x
    ((1 : ℝ) / 2 ≤ y ∨ y ≤ -(1 : ℝ) / 2) ∧
      (0 < y ↔ (p.map (Int.castRingHom ℝ)).derivativeFingerprint D μ t x = target ∧
        0 < q.eval₂ (Int.castRingHom ℝ) x) := by
  simpa only [fingerprintIntegerRootLabel, derivativeFingerprint, fingerprintRootLabelTests,
    Fin.cases_zero, Fin.cases_succ, derivativeSign, iterate_derivative_map, eval_map] using
    eval₂_fingerprintLabelPolynomial_margin (derivativeRootLabelPrecision D b) (D * μ)
      (fingerprintRootLabelTests p q D) (fun i => t ^ i.val % μ) target x
      (sum_fingerprint_weights_le D μ t hμ) fun i =>
        let hb := fingerprintRootLabelTests_bounds hpD hqD hpb hqb i
        eval₂_eq_zero_or_dyadic_bounds hp hpD hb.1 hpb hb.2 hx

/-- A bounded fingerprint and its integer label give a positive margin at any prescribed
qualifying root and a negative margin at every other real root of the source. -/
theorem exists_fingerprintIntegerRootLabel {D b : ℕ} {p q : ℤ[X]} (hp : p ≠ 0)
    (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (hpb : p.coeffNorm1 ≤ 2 ^ b) (hqb : q.coeffNorm1 ≤ 2 ^ b)
    {x : ℝ} (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) (hxq : 0 < q.eval₂ (Int.castRingHom ℝ) x) :
    ∃ μ t : ℕ, ∃ target : ℤ,
      μ.Prime ∧ 2 < μ ∧ μ ≤ 2 * (D ^ 3 + 2) ∧ t < μ ∧ target.natAbs ≤ D * μ ∧
      (1 : ℝ) / 2 ≤
        (fingerprintIntegerRootLabel p q D b μ t target).eval₂ (Int.castRingHom ℝ) x ∧
      ∀ y : ℝ, p.eval₂ (Int.castRingHom ℝ) y = 0 → y ≠ x →
        (fingerprintIntegerRootLabel p q D b μ t target).eval₂ (Int.castRingHom ℝ) y ≤
          -(1 : ℝ) / 2 := by
  let r := p.map (Int.castRingHom ℝ)
  obtain ⟨μ, t, hμ, hμ₂, hμD, ht, hsep⟩ := exists_derivativeFingerprint_injOn_roots r
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp) (natDegree_map_le.trans hpD)
  let target := r.derivativeFingerprint D μ t x
  have hm {y : ℝ} (hy : p.eval₂ (Int.castRingHom ℝ) y = 0) :=
    eval₂_fingerprintIntegerRootLabel_margin hp t target hμ.pos hpD hqD hpb hqb hy
  refine ⟨μ, t, target, hμ, hμ₂, hμD, ht, natAbs_derivativeFingerprint_le r D μ t x hμ.pos,
    (hm hx).1.resolve_right (by linarith [(hm hx).2.mpr ⟨rfl, hxq⟩]), fun y hy hne =>
      (hm hy).1.resolve_left fun h => hne <|
        hsep ((eval_map (Int.castRingHom ℝ) y).trans hy) ((eval_map (Int.castRingHom ℝ) x).trans hx)
          ((hm hy).2.mp (by linarith)).1⟩

end Polynomial
