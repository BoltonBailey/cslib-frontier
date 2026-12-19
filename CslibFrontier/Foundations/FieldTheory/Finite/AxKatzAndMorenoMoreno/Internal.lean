/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.Data.Nat.DigitSum
import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.KummerAndAnton
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.Ring

/-!
# Shared Teichmüller Lift, Counting, and Norm-Form Infrastructure

Internal support module imported privately by `AxKatzAndMorenoMoreno.Divisibility`,
`AxKatzAndMorenoMoreno.KatzExtremal`, and `AxKatzAndMorenoMoreno.MorenoMorenoExtremal` (not
re-exported by the top-level `AxKatzAndMorenoMoreno` barrel). Provides base-`p` digit-sum
block-splitting lemmas, the master Teichmüller-lift multinomial divisibility theorem, finite-set
equivalence counting lemmas, and homogeneous finite-field norm forms strictly without `Real` or
`p`-adic completions.

## Main definitions

* `Cslib.FieldTheory.Finite.finAddArrowEquiv`: equivalence splitting `Fin (a + b) → α` into
  `(Fin a → α) × (Fin b → α)`.
* `Cslib.FieldTheory.Finite.galoisFieldRingEquiv`: canonical ring equivalence
  `F ≃+* GaloisField p f` from `Fintype.card F = p ^ f`.

## Main results

* `Cslib.FieldTheory.Finite.sum_digits_add_mul_pow`,
  `Cslib.FieldTheory.Finite.sum_digits_pow_sub_one`,
  `Cslib.FieldTheory.Finite.sum_digits_pow_mul_pow_sub_one`: base-`p` digit-sum identities.
* `Cslib.FieldTheory.Finite.prod_sub_one_dvd`: `d ∣ a i - 1` for all `i ∈ s` implies
  `d ∣ (∏ i ∈ s, a i) - 1`.
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_common_zeros_of_multinomial_bound`: master
  Teichmüller-lift divisibility theorem.
* `Cslib.FieldTheory.Finite.ncard_setOf_eq_one`,
  `Cslib.FieldTheory.Finite.ncard_setOf_congr_equiv`,
  `Cslib.FieldTheory.Finite.common_zeros_congr_ringEquiv`,
  `Cslib.FieldTheory.Finite.ncard_common_zeros_castAdd`,
  `Cslib.FieldTheory.Finite.card_zero_add_card_sub_one_mul_eq_pow`: finite-set counting and
  ring-isomorphism invariance lemmas.
* `Cslib.FieldTheory.Finite.exists_normPoly_galoisField`: homogeneous degree-`s` finite-field norm
  form over `GaloisField p f` with unique zero `0` and uniform nonzero fibers.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

/-! ### Base-`p` digit-sum block identities and elementary divisibility helpers -/

/-- Base-`p` digit sum splits additively on `b + p ^ f * a` when `b < p ^ f`. -/
theorem sum_digits_add_mul_pow {p : ℕ} (hp : 2 ≤ p) (f a b : ℕ) (hb : b < p ^ f) :
    (Nat.digits p (b + p ^ f * a)).sum = (Nat.digits p b).sum + (Nat.digits p a).sum := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hlen : (Nat.digits p b).length ≤ f :=
      (Nat.digits_length_le_iff (by omega) b).mpr hb
    have hdig := Nat.digits_append_zeroes_append_digits (b := p)
      (k := f - (Nat.digits p b).length) (n := b) (by omega) (Nat.pos_of_ne_zero ha)
    rw [Nat.add_sub_of_le hlen] at hdig
    simpa using (congrArg List.sum hdig).symm

/-- The base-`p` digit sum of `p ^ f - 1` equals `f * (p - 1)`. -/
theorem sum_digits_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ f : ℕ, (Nat.digits p (p ^ f - 1)).sum = f * (p - 1)
  | 0 => by simp
  | f + 1 => by
    have hrew : p ^ (f + 1) - 1 = (p - 1) + p ^ 1 * (p ^ f - 1) := by
      rw [pow_succ', pow_one, Nat.mul_sub_left_distrib, mul_one]
      have : p ≤ p * p ^ f := Nat.le_mul_of_pos_right p (Nat.one_le_pow f p (by omega))
      omega
    rw [hrew, sum_digits_add_mul_pow hp 1 (p ^ f - 1) (p - 1) (by rw [pow_one]; omega),
      Nat.digits_of_lt p (p - 1) (by omega) (by omega), List.sum_singleton,
      sum_digits_pow_sub_one hp f]
    ring

/-- The base-`p` digit sum of `(p ^ f) ^ k * (p ^ f - 1)` equals `f * (p - 1)`. -/
theorem sum_digits_pow_mul_pow_sub_one {p f k : ℕ} (hp : 2 ≤ p) :
    (Nat.digits p ((p ^ f) ^ k * (p ^ f - 1))).sum = f * (p - 1) := by
  rw [← pow_mul, mul_comm (p ^ (f * k)), Nat.sum_digits_mul_pow (by omega),
    sum_digits_pow_sub_one hp f]

/-- If `d` divides `a i - 1` for every `i ∈ s`, then `d` divides `(∏ i ∈ s, a i) - 1`. -/
theorem prod_sub_one_dvd {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (d : R) (a : ι → R) (ha : ∀ i ∈ s, d ∣ a i - 1) :
    d ∣ (∏ i ∈ s, a i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,
      show a i * (∏ j ∈ s, a j) - 1 = (a i - 1) * (∏ j ∈ s, a j) + ((∏ j ∈ s, a j) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (ha i (mem_insert_self i s)) _)
      (ih fun j hj => ha j (mem_insert_of_mem hj))

/-! ### Unramified Teichmüller lift ring and multinomial divisibility -/

private theorem exists_unramified_lift_ring (K : Type u) [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∃ (R : Type) (_ : CommRing R) (π : R →+* K),
      Function.Surjective π ∧
      (∀ x : R, π x = 0 ↔ (p : R) ∣ x) ∧
      (∀ m k : ℕ, ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := (g : K)
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  set hbar := minpoly (ZMod p) α
  have hd_pos : 0 < hbar.natDegree := minpoly.natDegree_pos hα_int
  obtain ⟨h, hmap_hbar, hh_deg, hh_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Int.castRingHom (ZMod p))
      ZMod.intCast_surjective hbar)
    (minpoly.monic hα_int)
  have heval_zero : Polynomial.eval₂ (Int.castRingHom K) α h = 0 := by
    rw [show Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) by
      ext n; simp, ← Polynomial.eval₂_map, hmap_hbar]
    exact minpoly.aeval (ZMod p) α
  let R := AdjoinRoot h
  let π : R →+* K := AdjoinRoot.lift (Int.castRingHom K) α heval_zero
  have hπ_surj : Function.Surjective π := fun a => by
    by_cases ha0 : a = 0
    · exact ⟨0, ha0.symm ▸ map_zero π⟩
    · obtain ⟨j, hj⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr
        (hg (Units.mk0 a ha0))
      refine ⟨AdjoinRoot.root h ^ j, ?_⟩
      rw [map_pow, AdjoinRoot.lift_root]
      simpa only [α, Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hj
  let B : PowerBasis ℤ R := AdjoinRoot.powerBasis' hh_monic
  have hB_dim : B.dim = hbar.natDegree := (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg
  have hB_gen : B.gen = AdjoinRoot.root h := AdjoinRoot.powerBasis'_gen hh_monic
  have hker (x : R) : π x = 0 ↔ (p : R) ∣ x := by
    have hx_sum : x = ∑ i : Fin B.dim, (B.basis.repr x i : R) * B.gen ^ i.val :=
      (B.basis.sum_repr x).symm.trans <| Finset.sum_congr rfl fun i _ => by
        rw [PowerBasis.basis_eq_pow, zsmul_eq_mul]
    refine ⟨fun hπ0 => ?_, fun ⟨y, hy⟩ => by
      rw [hy, map_mul, map_natCast, CharP.cast_eq_zero K p, zero_mul]⟩
    rw [hx_sum, map_sum] at hπ0
    have hall0 : ∀ i : Fin B.dim, (B.basis.repr x i : ZMod p) = 0 :=
      Fintype.linearIndependent_iff.mp
        ((linearIndependent_pow (K := ZMod p) α).comp (finCongr hB_dim) (finCongr hB_dim).injective)
        (fun i => (B.basis.repr x i : ZMod p)) <|
        (Finset.sum_congr rfl fun i _ => by
          rw [Algebra.smul_def, map_mul, map_pow, hB_gen, AdjoinRoot.lift_root]
          simp).trans hπ0
    choose q_i hq_i using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hall0 i)
    refine ⟨∑ i : Fin B.dim, (q_i i : R) * B.gen ^ i.val, ?_⟩
    rw [hx_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hq_i i, Int.cast_mul, Int.cast_natCast, mul_assoc]
  have hreflect (m k : ℕ) : ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m := by
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨c, hc⟩ => ⟨(c : R), by rw [hc]; push_cast; rfl⟩⟩
    let i0 : Fin B.dim := ⟨0, hB_dim ▸ hd_pos⟩
    have hm_repr : B.basis.repr (m : R) i0 = (m : ℤ) := by
      rw [show (m : R) = (m : ℤ) • B.basis i0 by
        rw [PowerBasis.basis_eq_pow, pow_zero, zsmul_eq_mul, Int.cast_natCast, mul_one],
        map_smul, smul_apply, B.basis.repr_self, smul_eq_mul, Finsupp.single_eq_same, mul_one]
    have hrhs_repr : B.basis.repr ((p : R) ^ k * y) i0 = (p : ℤ) ^ k * B.basis.repr y i0 := by
      rw [show (p : R) ^ k * y = ((p : ℤ) ^ k) • y by
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast], map_smul, smul_apply, smul_eq_mul]
    rw [hy, hrhs_repr] at hm_repr
    exact Int.ofNat_dvd.mp ⟨B.basis.repr y i0, by push_cast; exact hm_repr.symm⟩
  exact ⟨R, inferInstance, π, hπ_surj, hker, hreflect⟩

private theorem pow_p_sub_dvd_of_sub_dvd {R : Type*} [CommRing R] {p t : ℕ}
    (hp : p.Prime) (ht : 1 ≤ t) {x y : R} (hdvd : (p : R) ^ t ∣ x - y) :
    (p : R) ^ (t + 1) ∣ x ^ p - y ^ p := by
  obtain ⟨z, hz⟩ := hdvd
  rw [eq_add_of_sub_eq hz, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj => ?_
  have hj_lt : j < p := mem_range.mp hj
  by_cases hj_last : j + 1 = p
  · rw [hj_last, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R)
      (Nat.succ_le_of_lt <| lt_of_lt_of_le (by omega : t < t * 2)
        (Nat.mul_le_mul_left t hp.two_le))) _
  · obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega)
    rw [hc, Nat.cast_mul, mul_pow, ← pow_mul]
    have hmul : t ≤ t * (j + 1) := Nat.le_mul_of_pos_right t (Nat.succ_pos j)
    exact (pow_dvd_pow (p : R) (by omega : t + 1 ≤ t * (j + 1) + 1)).trans
      ⟨z ^ (j + 1) * y ^ (p - (j + 1)) * (c : R), by rw [pow_succ]; ring⟩

private theorem pow_p_pow_sub_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} (hdvd : (p : R) ∣ x - y) :
    ∀ k : ℕ, (p : R) ^ (k + 1) ∣ x ^ (p ^ k) - y ^ (p ^ k)
  | 0 => by simpa using hdvd
  | k + 1 => by
    have hstep := pow_p_sub_dvd_of_sub_dvd hp (Nat.succ_pos k) (pow_p_pow_sub_dvd hp hdvd k)
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at hstep

private theorem eval_liftPoly_pow {K R : Type*} [CommSemiring K] [CommRing R] {n : ℕ}
    (τ : K → R) (P : MvPolynomial (Fin n) K) (a : Fin n → K) (N : ℕ) :
    eval (τ ∘ a) (∑ m ∈ P.support, C (τ (P.coeff m)) * monomial m 1) ^ N =
      ∑ km ∈ P.support.piAntidiag N, (Nat.multinomial P.support km : R) *
        (∏ m ∈ P.support, τ (P.coeff m) ^ km m) *
        ∏ v : Fin n, τ (a v) ^ ∑ m ∈ P.support, km m * m v := by
  classical
  rw [map_sum, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun km _ => ?_
  rw [mul_assoc]
  refine congrArg _ ?_
  simp_rw [eval_mul, eval_C, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Function.comp_apply,
    mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul, mul_comm (_ : ℕ) (km _)]
  refine congrArg _ ?_
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _

private theorem commonZeros_dvd_of_character_sums {K : Type*} [CommSemiring K] [Fintype K]
    {p f n r : ℕ} [Fact p.Prime] (P : Fin r → MvPolynomial (Fin n) K)
    {R : Type*} [CommRing R] (τ : K → R) {target s : ℕ}
    (hreflect : ∀ m : ℕ, (p : R) ^ target ∣ (m : R) → p ^ target ∣ m)
    (hcard_dvd : (p : R) ^ f ∣ (Fintype.card K : R)) :
    let q := p ^ f
    let Q (i : Fin r) : MvPolynomial (Fin n) R :=
      ∑ m ∈ (P i).support, C (τ ((P i).coeff m)) * monomial m 1
    let N := q ^ s * (q - 1)
    (∀ u : ℕ, ¬ (q - 1) ∣ u → (p : R) ^ target ∣ ∑ a : K, τ a ^ u) →
    (∀ (a : Fin n → K) (i : Fin r),
        (eval a (P i) = 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N) ∧
        (eval a (P i) ≠ 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - 1)) →
    (∀ (I : Finset (Fin r)) (k : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ)),
        (∀ i ∈ I, ∑ m ∈ (P i).support, k i m = N) →
        (∀ v : Fin n, (q - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) →
        ∀ V_mult : ℕ,
          (p - 1) * V_mult + I.card * (f * (p - 1)) =
            ∑ i ∈ I, ∑ m ∈ (P i).support, (Nat.digits p (k i m)).sum →
        target ≤ f * (univ.filter fun v : Fin n =>
          (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card + V_mult) →
    p ^ target ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  intro q Q N hchar_sum hind_pt hcomb
  have hp_prime : p.Prime := Fact.out
  set Zfin : Finset (Fin n → K) := univ.filter fun a => ∀ i : Fin r, eval a (P i) = 0
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  refine hreflect Zfin.card ?_
  have hsum_ie : (p : R) ^ target ∣
      (∑ a : Fin n → K, ∏ i : Fin r, (1 - eval (τ ∘ a) (Q i) ^ N)) - (Zfin.card : R) := by
    rw [show (Zfin.card : R) = ∑ a : Fin n → K, if a ∈ Zfin then 1 else 0 by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    by_cases haZ : a ∈ Zfin
    · rw [ite_eq_left haZ]
      exact prod_sub_one_dvd univ ((p : R) ^ target) _ fun i _ => by
        simpa only [sub_sub_cancel_left, dvd_neg] using
          (hind_pt a i).left ((mem_filter.mp haZ).right i)
    · rw [ite_eq_right haZ, sub_zero]
      have ⟨i₀, hi₀⟩ : ∃ i₀, eval a (P i₀) ≠ 0 := by
        simpa only [Zfin, mem_filter, mem_univ, true_and, not_forall] using haZ
      exact (neg_sub (eval (τ ∘ a) (Q i₀) ^ N) 1 ▸ dvd_neg.mpr ((hind_pt a i₀).right hi₀)).trans
        (Finset.dvd_prod_of_mem _ (mem_univ i₀))
  have hexpand_ie : (∑ a : Fin n → K, ∏ i : Fin r, (1 - eval (τ ∘ a) (Q i) ^ N)) =
      ∑ I ∈ (univ : Finset (Fin r)).powerset, (-1 : R) ^ I.card *
        ∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N := by
    simp_rw [sub_eq_neg_add, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.prod_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
  refine (dvd_sub_right ?_).mp (hexpand_ie ▸ hsum_ie)
  refine Finset.dvd_sum fun I _ => dvd_mul_of_dvd_right ?_ _
  dsimp only [Q]
  simp_rw [eval_liftPoly_pow τ, Finset.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun k hk => ?_
  rw [← Finset.mul_sum]
  let k_ext (i : Fin r) (m : Fin n →₀ ℕ) : ℕ := if hi : i ∈ I then k i hi m else 0
  let u_fn (v : Fin n) : ℕ := ∑ i ∈ I, ∑ m ∈ (P i).support, k_ext i m * m v
  have hsum_a : (∑ a : Fin n → K, ∏ x ∈ I.attach, ∏ v : Fin n,
      τ (a v) ^ ∑ m ∈ (P x.val).support, k x.val x.property m * m v) =
      ∏ v : Fin n, ∑ b : K, τ b ^ u_fn v := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun v _ => (Finset.prod_pow_eq_pow_sum _ _ _).trans ?_
    congr 1
    dsimp only [u_fn]
    rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun x _ => by simp only [k_ext, dite_eq_left x.property]
  rw [hsum_a]
  by_cases hall : ∀ v : Fin n, (q - 1) ∣ u_fn v
  · have hk_sum (i : Fin r) (hi : i ∈ I) : ∑ m ∈ (P i).support, k_ext i m = N := by
      simpa only [k_ext, dite_eq_left hi] using
        (Finset.mem_piAntidiag.mp (Finset.mem_pi.mp hk i hi)).left
    set V₀ := univ.filter fun v : Fin n => u_fn v = 0
    have hprod_char : (p : R) ^ (f * V₀.card) ∣ ∏ v : Fin n, ∑ b : K, τ b ^ u_fn v := by
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset V₀ univ _ (subset_univ _))
      rw [pow_mul, ← prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun v hv => by
        simpa only [(mem_filter.mp hv).right, pow_zero, sum_const, card_univ, nsmul_eq_mul,
          mul_one] using hcard_dvd
    let M_prod : ℕ := ∏ i ∈ I, Nat.multinomial (P i).support (k_ext i)
    let V_mult := M_prod.factorization p
    have hV_leg : (p - 1) * V_mult + I.card * (f * (p - 1)) =
        ∑ i ∈ I, ∑ m ∈ (P i).support, (Nat.digits p (k_ext i m)).sum := by
      rw [show V_mult = ∑ i ∈ I, (Nat.multinomial (P i).support (k_ext i)).factorization p by
          simp only [V_mult, M_prod,
            Nat.factorization_prod fun _ _ => (Nat.multinomial_pos _ _).ne', sum_apply],
        Finset.mul_sum, show I.card * (f * (p - 1)) = ∑ _i ∈ I, (f * (p - 1)) by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← sum_digits_pow_mul_pow_sub_one (k := s) hp_prime.two_le,
        ← show ∑ m ∈ (P i).support, k_ext i m = (p ^ f) ^ s * (p ^ f - 1) from hk_sum i hi,
        Nat.factorization_def _ hp_prime, ← Nat.padicValNat_def]
      exact Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_multinomial_padicVal hp_prime
        (P i).support (k_ext i)
    rw [show (∏ x ∈ I.attach, (Nat.multinomial (P x.val).support (k x.val x.property) : R)) =
          (M_prod : R) by simp [M_prod, k_ext, ← Finset.prod_attach I], mul_assoc]
    exact (pow_dvd_pow (p : R)
      (add_comm V_mult (f * V₀.card) ▸ hcomb I k_ext hk_sum hall V_mult hV_leg)).trans
      (pow_add (p : R) _ _ ▸ mul_dvd_mul
        ((Nat.cast_pow (α := R) p V_mult).symm ▸ Nat.cast_dvd_cast (Nat.ordProj_dvd M_prod p))
        (dvd_mul_of_dvd_right hprod_char _))
  · obtain ⟨v₀, hv₀_ndvd⟩ := not_forall.mp hall
    exact dvd_mul_of_dvd_right ((hchar_sum _ hv₀_ndvd).trans
      (Finset.dvd_prod_of_mem (fun v : Fin n => ∑ b : K, τ b ^ u_fn v) (mem_univ v₀))) _

private theorem teichmuller_powerSum_dvd {F : Type u} [Field F] [Fintype F]
    {R : Type*} [CommRing R] {p f target : ℕ} (hcard : Fintype.card F = p ^ f)
    (π : R →+* F) (hker : ∀ x : R, π x = 0 ↔ (p : R) ∣ x)
    (lift₀ : F → R) (hlift₀ : ∀ a, π (lift₀ a) = a)
    (τ : F → R) (hπ_τ : ∀ a, π (τ a) = a)
    (hτ_mul : ∀ a b, (p : R) ^ target ∣ τ (a * b) - τ a * τ b)
    {u : ℕ} (hu_ndvd : ¬ (p ^ f - 1) ∣ u) :
    (p : R) ^ target ∣ ∑ a : F, τ a ^ u := by
  classical
  obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard] at hg_ord
  have hαu_ne1 : (g : F) ^ u ≠ 1 := fun h1 =>
    hu_ndvd <| hg_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext <| by simpa using h1)
  set S_u : R := ∑ a : F, τ a ^ u
  have hdiff_dvd : (p : R) ^ target ∣ (τ (g : F) ^ u - 1) * S_u := by
    rw [sub_mul, one_mul, Finset.mul_sum,
      show S_u = ∑ a : F, τ ((g : F) * a) ^ u from
        (Equiv.sum_comp (Equiv.mulLeft₀ (g : F) (Units.ne_zero g)) (fun x => τ x ^ u)).symm,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    rw [← mul_pow]
    exact (neg_sub (τ ((g : F) * a)) (τ (g : F) * τ a) ▸
      dvd_neg.mpr (hτ_mul (g : F) a)).trans (sub_dvd_pow_sub_pow _ _ u)
  let inv₀ : R := lift₀ ((g : F) ^ u - 1)⁻¹
  obtain ⟨w, hw⟩ := (hker (1 - inv₀ * (τ (g : F) ^ u - 1))).mp <| by
    rw [map_sub, map_one, map_mul, hlift₀, map_sub, map_pow, hπ_τ, map_one,
      inv_mul_cancel₀ (sub_ne_zero.mpr hαu_ne1), sub_self]
  have hid : (∑ j ∈ range target, ((p : R) * w) ^ j) * inv₀ * (τ (g : F) ^ u - 1) =
      1 - (p : R) ^ target * w ^ target := by
    rw [mul_assoc, show inv₀ * (τ (g : F) ^ u - 1) = 1 - (p : R) * w by linear_combination -hw,
      geom_sum_mul_neg, mul_pow]
  rw [show S_u = (∑ j ∈ range target, ((p : R) * w) ^ j) * inv₀ * ((τ (g : F) ^ u - 1) * S_u) +
      (p : R) ^ target * (w ^ target * S_u) by linear_combination -S_u * hid]
  exact dvd_add (dvd_mul_of_dvd_right hdiff_dvd _) (dvd_mul_right _ _)

/-- Master Teichmüller-lift divisibility theorem: over any finite field `F` of cardinality `p ^ f`,
if every active multinomial exponent tuple satisfies the combinatorial valuation bound
`target ≤ f * #{v | u_v = 0} + V_mult`, then `p ^ target` divides the common zero count. -/
theorem prime_pow_dvd_ncard_common_zeros_of_multinomial_bound
    (F : Type u) [Field F] [Fintype F] {p f n r target : ℕ} [Fact p.Prime]
    (hcard : Fintype.card F = p ^ f) (P : Fin r → MvPolynomial (Fin n) F)
    (hcomb : ∀ (I : Finset (Fin r)) (k : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ)),
      (∀ i ∈ I, ∑ m ∈ (P i).support, k i m = (p ^ f) ^ target * (p ^ f - 1)) →
      (∀ v : Fin n, (p ^ f - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) →
      ∀ V_mult : ℕ,
        (p - 1) * V_mult + I.card * (f * (p - 1)) =
          ∑ i ∈ I, ∑ m ∈ (P i).support, (Nat.digits p (k i m)).sum →
        target ≤ f * (univ.filter fun v : Fin n =>
          (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card + V_mult) :
    p ^ target ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  have hf1 : 1 ≤ f := Nat.pos_of_ne_zero fun hf0 =>
    Fintype.one_lt_card.ne' (by simpa [hf0] using hcard)
  have : CharP F p := charP_of_card_eq_prime_pow hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
  obtain ⟨R, _, π, hπ_surj, hker, hreflect⟩ := exists_unramified_lift_ring F (p := p)
  choose lift₀ hlift₀ using hπ_surj
  let τ : F → R := fun a => (lift₀ a) ^ (q ^ target)
  have hπ_τ (a : F) : π (τ a) = a := by
    rw [map_pow, hlift₀ a]
    exact hcard ▸ FiniteField.pow_card_pow target a
  have hcong (x y : R) (hxy : π x = π y) :
      (p : R) ^ target ∣ x ^ (q ^ target) - y ^ (q ^ target) := by
    have hdvd_f := pow_p_pow_sub_dvd (Fact.out : p.Prime)
      ((hker (x - y)).mp (by rw [map_sub, hxy, sub_self])) (f * target)
    rw [show p ^ (f * target) = q ^ target from pow_mul p f target] at hdvd_f
    exact (pow_dvd_pow (p : R) (by have := Nat.le_mul_of_pos_left target hf1; omega)).trans hdvd_f
  have hτ_mul (a b : F) : (p : R) ^ target ∣ τ (a * b) - τ a * τ b :=
    mul_pow (lift₀ a) (lift₀ b) (q ^ target) ▸ hcong (lift₀ (a * b)) (lift₀ a * lift₀ b)
      (by rw [hlift₀, map_mul, hlift₀, hlift₀])
  let Q (i : Fin r) : MvPolynomial (Fin n) R :=
    ∑ m ∈ (P i).support, C (τ ((P i).coeff m)) * monomial m 1
  have hmap_Q (i : Fin r) : (Q i).map π = P i := (map_sum _ _ _).trans <|
    (Finset.sum_congr rfl fun m _ => by
      rw [map_mul, MvPolynomial.map_C, hπ_τ, MvPolynomial.map_monomial, map_one,
        C_mul_monomial, mul_one]).trans (P i).as_sum.symm
  set N := q ^ target * (q - 1)
  have htarget_le_N : target ≤ N := (Nat.lt_two_pow_self (n := target)).le.trans <| by
    simpa only [N, mul_one] using
      Nat.mul_le_mul (Nat.pow_le_pow_left hq2 target) (show 1 ≤ q - 1 by omega)
  have hind_pt (a : Fin n → F) (i : Fin r) :
      (eval a (P i) = 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N) ∧
      (eval a (P i) ≠ 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - 1) := by
    have hπ_ev : π (eval (τ ∘ a) (Q i)) = eval a (P i) := by
      simpa only [show ⇑π ∘ (τ ∘ a) = a from funext fun v => hπ_τ (a v), hmap_Q i] using
        MvPolynomial.map_eval π (τ ∘ a) (Q i)
    refine ⟨fun hz => (pow_dvd_pow (p : R) htarget_le_N).trans
      (pow_dvd_pow_of_dvd ((hker _).mp (hπ_ev.trans hz)) N), fun hnz => ?_⟩
    set b := eval a (P i)
    have h2 : (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - ((lift₀ b) ^ (q ^ target)) ^ (q - 1) :=
      (pow_mul (eval (τ ∘ a) (Q i)) (q ^ target) (q - 1)).symm ▸
        (hcong _ _ (hπ_ev.trans (hlift₀ b).symm)).trans (sub_dvd_pow_sub_pow _ _ (q - 1))
    have h3 : (p : R) ^ target ∣ ((lift₀ b) ^ (q ^ target)) ^ (q - 1) - 1 := by
      have h3' := hcong ((lift₀ b) ^ (q - 1)) 1 <| by
        rw [map_pow, hlift₀ b, map_one, ← hcard]
        exact FiniteField.pow_card_sub_one_eq_one b hnz
      rwa [one_pow, ← pow_mul, mul_comm (q - 1), pow_mul] at h3'
    simpa only [sub_add_sub_cancel] using dvd_add h2 h3
  exact commonZeros_dvd_of_character_sums P τ (fun m => (hreflect m target).mp)
    (by rw [hcard, Nat.cast_pow])
    (fun _ => teichmuller_powerSum_dvd hcard π hker lift₀ hlift₀ τ hπ_τ hτ_mul) hind_pt hcomb

/-! ### Shared finite-set counting, Galois-field equivalence, and norm forms -/

/-- A set whose unique element is `a` has cardinality `1`. -/
theorem ncard_setOf_eq_one {α : Type*} {P : α → Prop} {a : α} (h : ∀ x, P x ↔ x = a) :
    Set.ncard {x : α | P x} = 1 :=
  (Set.ext (a := {x : α | P x}) (b := {a}) h) ▸ Set.ncard_singleton a

/-- Equivalence-invariance of `Set.ncard`. -/
theorem ncard_setOf_congr_equiv {α β : Type*}
    {P : α → Prop} {Q : β → Prop} (e : α ≃ β) (h : ∀ x, P x ↔ Q (e x)) :
    Set.ncard {x : α | P x} = Set.ncard {y : β | Q y} :=
  Set.ncard_congr' (Equiv.subtypeEquiv e h)

/-- Splitting equivalence `(Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α)`. -/
@[expose] def finAddArrowEquiv (a b : ℕ) (α : Type*) :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun x := (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)
  invFun uv := Fin.addCases uv.fst uv.snd
  left_inv x := funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

/-- Canonical ring equivalence `F ≃+* GaloisField p f` for any finite field `F` of size `p ^ f`. -/
noncomputable def galoisFieldRingEquiv (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) : F ≃+* GaloisField p f :=
  let : CharP F p := charP_of_card_eq_prime_pow hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv

/-- Ring-isomorphism invariance of common-zero counts. -/
theorem common_zeros_congr_ringEquiv {F K : Type*} [CommSemiring F] [CommSemiring K]
    (e : F ≃+* K) {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) :
    Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} =
      Set.ncard {y : Fin n → K | ∀ i : Fin r, eval y ((P i).map e.toRingHom) = 0} := by
  refine ncard_setOf_congr_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e.toEquiv) fun x =>
    forall_congr' fun i => ?_
  have hev : eval (e ∘ x) ((P i).map e.toRingHom) = e (eval x (P i)) :=
    (MvPolynomial.map_eval e.toRingHom x (P i)).symm
  change eval x (P i) = 0 ↔ eval (e ∘ x) ((P i).map e.toRingHom) = 0
  rw [hev, map_eq_zero_iff e e.injective]

/-- Adjoining `k` dummy variables multiplies the common-zero count by `|K| ^ k`. -/
theorem ncard_common_zeros_castAdd {K : Type*} [CommSemiring K] [Fintype K]
    {r m k : ℕ} (P : Fin r → MvPolynomial (Fin m) K) :
    Set.ncard {z : Fin (m + k) → K |
        ∀ i : Fin r, eval z (MvPolynomial.rename (Fin.castAdd k) (P i)) = 0} =
      Fintype.card K ^ k * Set.ncard {y : Fin m → K | ∀ i : Fin r, eval y (P i) = 0} := by
  classical
  have h1 : Set.ncard {z : Fin (m + k) → K |
        ∀ i : Fin r, eval z (MvPolynomial.rename (Fin.castAdd k) (P i)) = 0} =
      Set.ncard {p : (Fin m → K) × (Fin k → K) | ∀ i : Fin r, eval p.fst (P i) = 0} :=
    ncard_setOf_congr_equiv (finAddArrowEquiv m k K) fun z =>
      forall_congr' fun i => by rw [MvPolynomial.eval_rename]; rfl
  rw [h1, ← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset,
    show (univ.filter fun p : (Fin m → K) × (Fin k → K) => ∀ i : Fin r, eval p.fst (P i) = 0) =
      (univ.filter fun y : Fin m → K => ∀ i : Fin r, eval y (P i) = 0) ×ˢ
        (univ : Finset (Fin k → K)) by ext ⟨y, a⟩; simp,
    card_product, card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm]

/-- If every nonzero fiber of `eval · G` over `K` has cardinality `u`, then
`#Z(G) + (|K| - 1) * u = |K| ^ s`. -/
theorem card_zero_add_card_sub_one_mul_eq_pow {K : Type*} [CommSemiring K] [Fintype K]
    {s u : ℕ} (G : MvPolynomial (Fin s) K)
    (hu : ∀ a : K, a ≠ 0 → Set.ncard {x : Fin s → K | eval x G = a} = u) :
    Set.ncard {x : Fin s → K | eval x G = 0} + (Fintype.card K - 1) * u =
      Fintype.card K ^ s := by
  classical
  have hnc (c : K) : Set.ncard {x : Fin s → K | eval x G = c} =
      (univ.filter fun x : Fin s → K => eval x G = c).card := by
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  have htotal : (∑ c : K, (univ.filter fun x : Fin s → K => eval x G = c).card) =
      Fintype.card K ^ s := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin s → K))) (t := (univ : Finset K))
      (f := fun x => eval x G) (fun _ _ => mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact h.symm
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : K)), ← hnc 0] at htotal
  have hrest : (∑ c ∈ (univ : Finset K).erase 0,
      (univ.filter fun x : Fin s → K => eval x G = c).card) = (Fintype.card K - 1) * u := by
    rw [Finset.sum_congr rfl fun c hc => (hnc c).symm.trans (hu c (Finset.ne_of_mem_erase hc)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  rwa [hrest] at htotal

/-- Homogeneous degree-`s` finite-field norm polynomial over `K = GaloisField p f` (`1 ≤ f, s`),
vanishing uniquely at `0` with uniform nonzero fibers of size `∑ m ∈ range s, (p ^ f) ^ m`. -/
theorem exists_normPoly_galoisField (p f s : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (hs : 1 ≤ s) :
    let K := GaloisField p f
    ∃ N_s : MvPolynomial (Fin s) K,
      N_s.totalDegree ≤ s ∧
      (∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0) ∧
      (∀ a : K, a ≠ 0 →
        Set.ncard {y : Fin s → K | eval y N_s = a} = ∑ m ∈ range s, (p ^ f) ^ m) := by
  classical
  intro K
  have hp : p.Prime := Fact.out
  let : Fintype K := Fintype.ofFinite K
  let L := GaloisField p (f * s)
  let : Fintype L := Fintype.ofFinite L
  have hf_ne : f ≠ 0 := by omega
  have hfs_ne : f * s ≠ 0 := Nat.mul_ne_zero hf_ne (by omega)
  have hcard_K : Fintype.card K = p ^ f :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p f hf_ne)
  have hdvd_fin : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) L := by
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne]
    exact dvd_mul_right f s
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  let : Algebra K L := φ.toRingHom.toAlgebra
  have hfin_KL : Module.finrank K L = s := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K L
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hmul
  let b : Module.Basis (Fin s) K L := (Module.finBasis K L).reindex (finCongr hfin_KL)
  let mat : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
    fun i j => ∑ k : Fin s, C (Algebra.leftMulMatrix b (b k) i j) * X k
  let N_s : MvPolynomial (Fin s) K := mat.det
  have hdeg : N_s.totalDegree ≤ s := by
    dsimp only [N_s]
    rw [Matrix.det_apply]
    total_degree
  have heval_norm (y : Fin s → K) : eval y N_s = Algebra.norm K (b.equivFun.symm y) := by
    dsimp only [N_s]
    rw [RingHom.map_det (eval y) mat, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    change eval y (mat i j) = Algebra.leftMulMatrix b (b.equivFun.symm y) i j
    simp only [mat, map_sum, map_mul, eval_C, eval_X, b.equivFun_symm_apply, map_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hzero_iff (y : Fin s → K) : eval y N_s = 0 ↔ y = 0 := by
    rw [heval_norm, Algebra.norm_eq_zero_iff, map_eq_zero_iff _ b.equivFun.symm.injective]
  have hfiber_eq (a₁ a₂ : K) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
      Set.ncard {y : Fin s → K | eval y N_s = a₁} =
        Set.ncard {y : Fin s → K | eval y N_s = a₂} := by
    obtain ⟨u₁, hu₁⟩ := FiniteField.unitsMap_norm_surjective K L (Units.mk0 a₁ ha₁)
    obtain ⟨u₂, hu₂⟩ := FiniteField.unitsMap_norm_surjective K L (Units.mk0 a₂ ha₂)
    set g : Lˣ := u₂ * u₁⁻¹
    have hg_norm : Algebra.norm K (g : L) * a₁ = a₂ := by
      have hval := congrArg Units.val (show Units.map (Algebra.norm K (S := L)) g =
          Units.mk0 a₂ ha₂ * (Units.mk0 a₁ ha₁)⁻¹ by rw [map_mul, map_inv, hu₂, hu₁])
      simp only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hval
      rw [hval, inv_mul_cancel_right₀ ha₁]
    refine ncard_setOf_congr_equiv
      (b.equivFun.symm.toEquiv.trans ((Equiv.mulLeft₀ (g : L) (Units.ne_zero g)).trans
        b.equivFun.toEquiv)) fun y => ?_
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.mulLeft₀_apply, heval_norm,
      LinearEquiv.symm_apply_apply, map_mul]
    exact ⟨fun h => h ▸ hg_norm, fun h =>
      mul_left_cancel₀ (by rw [Algebra.norm_eq_zero_iff.ne]; exact Units.ne_zero g)
        (h.trans hg_norm.symm)⟩
  refine ⟨N_s, hdeg, hzero_iff, fun a ha => ?_⟩
  have hpart := card_zero_add_card_sub_one_mul_eq_pow N_s (fun c hc => hfiber_eq c a hc ha)
  rw [ncard_setOf_eq_one hzero_iff, hcard_K] at hpart
  have hq2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow hf_ne p)
  have hgeom : (p ^ f - 1) * ∑ m ∈ range s, (p ^ f) ^ m = (p ^ f) ^ s - 1 :=
    (mul_comm _ _).trans (geom_sum_mul_of_one_le (by omega) s)
  have hqs_pos : 1 ≤ (p ^ f) ^ s := Nat.one_le_pow s (p ^ f) (by omega)
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ f - 1) (by rw [hgeom]; omega)

end Cslib.FieldTheory.Finite
