/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Norm Lower Bounds and Granularity for Discrete Fourier Analysis

This module develops algebraic-number-theoretic lower bounds for evaluations of univariate and
multivariate integer polynomials at complex primitive roots of unity, together with $\ell_1$-norm
bounds and bounded granularity over prime cyclotomic rings.

## Main definitions

- `Cslib.Fourier.omega`: the canonical primitive $n$-th root of unity
  $\omega_n = e^{2\pi i / n}$.
- `Cslib.Fourier.IsBoundedGranularZp`: bounded $k$-granularity over a prime cyclotomic ring,
  $v = g(\omega_p) / p^k$ with `g.coeffNorm1 ≤ p ^ k`.

## Main results

- `Cslib.Fourier.cyclotomic_roots_norm_ge_one`: if $f \in \mathbb{Z}[X]$ satisfies
  $f(\omega_n) \ne 0$, then
  $\left|\prod_{i \in (\mathbb{Z}/n\mathbb{Z})^\times} f(\omega_n^i)\right| \ge 1$.
- `Cslib.Fourier.aeval_omega_pow_ne_zero_iff`: for prime $p$ and $1 \le i \le p - 1$,
  $f(\omega_p^i) \ne 0 \iff f(\omega_p) \ne 0$.
- `Cslib.Fourier.multivariate_cyclotomic_roots_norm_ge_one`: for distinct primes
  $p_1, \dots, p_t$ and $g \in \mathbb{Z}[X_1, \dots, X_t]$ with
  $g(\omega_{p_1}, \dots, \omega_{p_t}) \ne 0$,
  $\left|\prod_{j} g(\omega_{p_1}^{j_1}, \dots, \omega_{p_t}^{j_t})\right| \ge 1$.
- `Cslib.Fourier.norm_ge_of_isBoundedGranularZp`: nonzero bounded $k$-granular numbers over
  $\mathbb{Z}_p$ have magnitude at least $1 / p^{k \lfloor p / 2 \rfloor}$
  (equivalently $1 / p^{k \lceil (p-1)/2 \rceil}$ for prime $p$).
-/

public section

namespace Cslib.Fourier

open scoped BigOperators Polynomial

/-! ### Primitive Roots of Unity and Cyclotomic Norm Lower Bounds -/

/-- The canonical primitive $n$-th root of unity $\omega_n = e^{2\pi i / n}$. -/
@[expose] noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- `omega n` is a primitive $n$-th root of unity for $n \ne 0$. -/
lemma isPrimitiveRoot_omega {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (omega n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- Norm of `omega n` is `1`. -/
lemma norm_omega (n : ℕ) : ‖omega n‖ = 1 := by
  unfold omega
  have h : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate of `omega n ^ k` is `omega n ^ (n - k)` for `k ≤ n` (`n ≠ 0`). -/
lemma star_omega_pow {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    star (omega n ^ k) = omega n ^ (n - k) := by
  have hpow : omega n ^ n = 1 := (isPrimitiveRoot_omega hn).pow_eq_one
  have hmul : omega n ^ k * omega n ^ (n - k) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hk, hpow]
  have hconj : omega n ^ k * star (omega n ^ k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_omega,
      one_pow, one_pow, Complex.ofReal_one]
  have hne : omega n ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hconj
    exact zero_ne_one hconj
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

/-- Galois norm lower bound for an integer polynomial evaluated at a primitive $n$-th root of
unity: if $f \in \mathbb{Z}[X]$ satisfies $f(\omega) \ne 0$, then
$\left|\prod_{i \in (\mathbb{Z}/n\mathbb{Z})^\times} f(\omega^i)\right| \ge 1$. -/
theorem cyclotomic_roots_norm_ge_one {n : ℕ} [NeZero n] {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (f : ℤ[X]) (hf : Polynomial.aeval ω f ≠ 0) :
    1 ≤ ‖∏ i : (ZMod n)ˣ, Polynomial.aeval (ω ^ (i : ZMod n).val) f‖ := by
  classical
  have hn : 0 < n := NeZero.pos n
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ω} : Set ℂ)
  let ζ : K := ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩
  have hζ : IsPrimitiveRoot ζ n :=
    IsPrimitiveRoot.of_map_of_injective (f := K.val) hω Subtype.val_injective
  have : IsCyclotomicExtension {n} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (n := n) (K := ℚ) (L := ℂ)
      (F := K) hω).mpr rfl
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have : Module.Finite ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hn
  let α : K := Polynomial.aeval ζ f
  have hα_coe : (α : ℂ) = Polynomial.aeval ω f := by
    change (K.val.restrictScalars ℤ) (Polynomial.aeval ζ f) = Polynomial.aeval ω f
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hf
    rw [← hα_coe, h0, ZeroMemClass.coe_zero]
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral hn
  have hα_int : IsIntegral ℤ α := by
    dsimp [α]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine IsIntegral.sum _ fun j _ => ?_
    exact (isIntegral_algebraMap (x := f.coeff j)).mul (hζ_int.pow j)
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ α) := Algebra.isIntegral_norm ℚ hα_int
  rcases IsIntegrallyClosed.isIntegral_iff.mp hnorm_int with ⟨k, hk⟩
  have hnorm_ne : Algebra.norm ℚ α ≠ 0 := by
    rw [ne_eq, Algebra.norm_eq_zero_iff]
    exact hα_ne
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hnorm_ne
    rw [← hk, hk0, map_zero]
  have hprod_gal := Algebra.norm_eq_prod_automorphisms (K := ℚ) α
  let e : (K ≃ₐ[ℚ] K) ≃* (ZMod n)ˣ := IsCyclotomicExtension.autEquivPow K hirr
  have hσ_zeta : ∀ σ : K ≃ₐ[ℚ] K, σ ζ = ζ ^ (e σ : ZMod n).val := fun σ =>
    IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K hirr σ hζ.pow_eq_one
  have hσ_α : ∀ σ : K ≃ₐ[ℚ] K, σ α = Polynomial.aeval (ζ ^ (e σ : ZMod n).val) f := by
    intro σ
    change (σ.toAlgHom.restrictScalars ℤ) (Polynomial.aeval ζ f) = _
    rw [← Polynomial.aeval_algHom_apply]
    exact congrArg (fun x => Polynomial.aeval x f) (hσ_zeta σ)
  have hprod_units : algebraMap ℚ K (Algebra.norm ℚ α) =
      ∏ i : (ZMod n)ˣ, Polynomial.aeval (ζ ^ (i : ZMod n).val) f := by
    rw [hprod_gal]
    simp_rw [hσ_α]
    exact Fintype.prod_equiv e.toEquiv _ _ fun _ => rfl
  have hcoe : (k : ℂ) = ∏ i : (ZMod n)ˣ, Polynomial.aeval (ω ^ (i : ZMod n).val) f := by
    have h1 := congrArg K.val hprod_units
    have hlhs : K.val (algebraMap ℚ K (Algebra.norm ℚ α)) = (k : ℂ) := by
      rw [← hk]
      simp
    rw [hlhs, map_prod] at h1
    refine h1.trans (Finset.prod_congr rfl fun i _ => ?_)
    change (K.val.restrictScalars ℤ) (Polynomial.aeval (ζ ^ (i : ZMod n).val) f) =
      Polynomial.aeval (ω ^ (i : ZMod n).val) f
    rw [← Polynomial.aeval_algHom_apply, map_pow]
    rfl
  rw [← hcoe, Complex.norm_intCast]
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
  exact_mod_cast h1

/-- For prime $p$ and $f \in \mathbb{Z}[X]$ with $f(\omega) \ne 0$ at a primitive $p$-th root of
unity $\omega$, we have $f(\omega^i) \ne 0$ for all $1 \le i \le p - 1$. -/
private theorem aeval_omega_pow_ne_zero {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (f : ℤ[X]) (hf : Polynomial.aeval ω f ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    Polynomial.aeval (ω ^ i) f ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime i p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime i hcop
  have hu_val : (u : ZMod p).val = i := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hbd := cyclotomic_roots_norm_ge_one hω f hf
  intro hzero
  have hprod0 : ∏ j : (ZMod p)ˣ, Polynomial.aeval (ω ^ (j : ZMod p).val) f = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (by rwa [hu_val])
  rw [hprod0, norm_zero] at hbd
  linarith

/-- Galois invariance of non-vanishing at primitive $p$-th roots of unity: for prime $p$ and
$1 \le i \le p - 1$, $f(\omega^i) \ne 0 \iff f(\omega) \ne 0$. -/
theorem aeval_omega_pow_ne_zero_iff {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (f : ℤ[X]) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    Polynomial.aeval (ω ^ i) f ≠ 0 ↔ Polynomial.aeval ω f ≠ 0 := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hfi
    have hcop : Nat.Coprime i p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hωi : IsPrimitiveRoot (ω ^ i) p := hω.pow_of_coprime i hcop
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime i hcop
    let j : ℕ := (u⁻¹ : (ZMod p)ˣ).val.val
    have hj_pos : 1 ≤ j := by
      have hne : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
      have hval_ne : ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val ≠ 0 := by
        intro h0
        apply hne
        exact (ZMod.val_eq_zero _).mp h0
      exact Nat.pos_of_ne_zero hval_ne
    have hj_le : j ≤ p - 1 := by
      have hlt : ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt _
      omega
    have hij : (ω ^ i) ^ j = ω := by
      rw [← pow_mul]
      have hmod : i * j ≡ 1 [MOD p] := by
        have hmul : ((i * j : ℕ) : ZMod p) = (1 : ZMod p) := by
          push_cast
          have h1 : (i : ZMod p) = (u : ZMod p) := (ZMod.coe_unitOfCoprime i hcop).symm
          have h2 : (j : ZMod p) = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
          rw [h1, h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hmul)
      rw [((hω.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq.trans
        (by rw [← hω.eq_orderOf])).mpr hmod, pow_one]
    rw [← hij]
    exact aeval_omega_pow_ne_zero hωi f hfi hj_pos hj_le
  · exact fun hf => aeval_omega_pow_ne_zero hω f hf hi1 hi2

/-- CRT multivariate cyclotomic norm lower bound: for distinct primes $p_1, \dots, p_t$ and
$g \in \mathbb{Z}[X_1, \dots, X_t]$ with $g(\omega_{p_1}, \dots, \omega_{p_t}) \ne 0$, the product
over all unit exponent tuples has complex norm at least $1$. -/
theorem multivariate_cyclotomic_roots_norm_ge_one {t : ℕ} {p : Fin t → ℕ} [∀ i, Fact (p i).Prime]
    (hdist : Function.Injective p) (g : MvPolynomial (Fin t) ℤ)
    (hg : MvPolynomial.aeval (fun i => omega (p i)) g ≠ 0) :
    1 ≤ ‖∏ j : (∀ i : Fin t, (ZMod (p i))ˣ),
      MvPolynomial.aeval (fun i => omega (p i) ^ (j i : ZMod (p i)).val) g‖ := by
  let m : ℕ := ∏ i : Fin t, p i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => (Fact.out : (p i).Prime).pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  let q : Fin t → ℕ := fun i => ∏ k ∈ Finset.univ.erase i, p k
  have hmq : ∀ i : Fin t, p i * q i = m := fun i =>
    Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)
  have homega_eq : ∀ i : Fin t, omega m ^ q i = omega (p i) := by
    intro i
    rw [omega, omega, ← Complex.exp_natCast_mul]
    congr 1
    have hpm : (p i : ℂ) * (q i : ℂ) = (m : ℂ) := by exact_mod_cast hmq i
    have hp_ne : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : (p i).Prime).ne_zero
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hp_ne, hm_ne]
    rw [← hpm]
    ring
  let f : ℤ[X] := MvPolynomial.aeval (fun i => Polynomial.X ^ q i) g
  have hf_eval : ∀ z : ℂ, Polynomial.aeval z f = MvPolynomial.aeval (fun i => z ^ q i) g := by
    intro z
    dsimp [f]
    rw [MvPolynomial.comp_aeval_apply]
    simp [map_pow]
  have hf_ne : Polynomial.aeval (omega m) f ≠ 0 := by
    rw [hf_eval]
    simpa [homega_eq] using hg
  have hbd := cyclotomic_roots_norm_ge_one (isPrimitiveRoot_omega hm_pos.ne') f hf_ne
  let crtHom : ZMod m →+* ∀ i : Fin t, ZMod (p i) :=
    RingHom.pi fun i => ZMod.castHom (dvd_of_mul_right_eq _ (hmq i)) (ZMod (p i))
  have hcrt_inj : Function.Injective crtHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdvd : ∀ i : Fin t, p i ∣ x.val := by
      intro i
      have hi : ZMod.castHom (dvd_of_mul_right_eq _ (hmq i)) (ZMod (p i)) x = 0 := congrFun hx i
      rw [← ZMod.natCast_zmod_val x, map_natCast] at hi
      exact (ZMod.natCast_eq_zero_iff x.val (p i)).mp hi
    have hm_dvd : m ∣ x.val := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
      refine Fintype.prod_dvd_of_coprime (fun i j hij => ?_) fun i => ?_
      · exact Nat.isCoprime_iff_coprime.mpr
          ((Nat.coprime_primes (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mpr
            (fun heq => hij (hdist heq)))
      · exact Int.natCast_dvd_natCast.mpr (hdvd i)
    have hlt : x.val < m := ZMod.val_lt x
    have hxval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd hlt
    exact (ZMod.val_eq_zero x).mp hxval
  have hcrt_card : Fintype.card (ZMod m) = Fintype.card (∀ i : Fin t, ZMod (p i)) := by
    rw [ZMod.card m, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => (ZMod.card (p i)).symm
  let crtRing : ZMod m ≃+* ∀ i : Fin t, ZMod (p i) :=
    RingEquiv.ofBijective crtHom ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hcrt_inj, hcrt_card⟩)
  let crtUnits : (ZMod m)ˣ ≃* ∀ i : Fin t, (ZMod (p i))ˣ :=
    (Units.mapEquiv crtRing.toMulEquiv).trans MulEquiv.piUnits
  have hpow_match : ∀ u : (ZMod m)ˣ, ∀ i : Fin t,
      (omega m ^ (u : ZMod m).val) ^ q i = omega (p i) ^ (crtUnits u i : ZMod (p i)).val := by
    intro u i
    rw [← pow_mul, mul_comm, pow_mul, homega_eq i]
    have hpi : (p i).Prime := Fact.out
    have hprim := isPrimitiveRoot_omega hpi.ne_zero
    rw [(hprim.isOfFinOrder hpi.ne_zero).pow_eq_pow_iff_modEq, ← hprim.eq_orderOf]
    have hcast : ((u : ZMod m).val : ZMod (p i)) =
        ((crtUnits u i : ZMod (p i)).val : ZMod (p i)) := by
      rw [ZMod.natCast_zmod_val]
      have h1 : (crtUnits u i : ZMod (p i)) =
          ZMod.castHom (dvd_of_mul_right_eq _ (hmq i)) (ZMod (p i)) (u : ZMod m) := rfl
      rw [h1]
      conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod m)]
      rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hprod_eq : ∏ u : (ZMod m)ˣ, Polynomial.aeval (omega m ^ (u : ZMod m).val) f =
      ∏ j : (∀ i : Fin t, (ZMod (p i))ˣ),
        MvPolynomial.aeval (fun i => omega (p i) ^ (j i : ZMod (p i)).val) g := by
    refine Fintype.prod_equiv crtUnits.toEquiv _ _ fun u => ?_
    rw [hf_eval]
    exact congrArg (fun φ => MvPolynomial.aeval φ g) (funext fun i => hpow_match u i)
  rwa [hprod_eq] at hbd

/-! ### Polynomial $\ell_1$-Norm and Cyclotomic Granularity -/

/-- Evaluation of $g \in \mathbb{Z}[X]$ on the unit circle is bounded by `g.coeffNorm1`. -/
lemma norm_aeval_le_coeffNorm1 (g : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Polynomial.aeval z g‖ ≤ (g.coeffNorm1 : ℝ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  calc ‖∑ i ∈ g.support, (g.coeff i : ℂ) * z ^ i‖
      ≤ ∑ i ∈ g.support, ‖(g.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_intCast,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    _ = (g.coeffNorm1 : ℝ) := by rw [Polynomial.coeffNorm1, Nat.cast_sum]

/-- A complex number $v$ is bounded $k$-granular over $\mathbb{Z}_p$ if
$v = g(\omega_p) / p^k$ for some $g \in \mathbb{Z}[X]$ with $\ell_1$-norm `g.coeffNorm1 ≤ p ^ k`. -/
@[expose] def IsBoundedGranularZp (p k : ℕ) (v : ℂ) : Prop :=
  ∃ g : ℤ[X], g.coeffNorm1 ≤ p ^ k ∧ v = Polynomial.aeval (omega p) g / ((p : ℂ) ^ k)

/-- Lower bound on a nonzero bounded $k$-granular number over $\mathbb{Z}_p$:
if $v = g(\omega_p) / p^k \ne 0$ with $|g|_1 \le p^k$, then
$|v| \ge 1 / p^{k \lfloor p / 2 \rfloor}$ (equivalently $1 / p^{k \lceil (p-1)/2 \rceil}$ for prime
$p$). -/
theorem norm_ge_of_isBoundedGranularZp {p k : ℕ} [Fact p.Prime] {v : ℂ}
    (hv : IsBoundedGranularZp p k v) (hne : v ≠ 0) :
    (1 : ℝ) / ((p : ℝ) ^ k) ^ (p / 2) ≤ ‖v‖ := by
  have hp : p.Prime := Fact.out
  rcases hv with ⟨g, hl1, rfl⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
  have hg_ne : Polynomial.aeval (omega p) g ≠ 0 := by
    intro h0
    apply hne
    simp [h0]
  have hbd := cyclotomic_roots_norm_ge_one (isPrimitiveRoot_omega hp.ne_zero) g hg_ne
  rw [norm_div, norm_pow, Complex.norm_natCast]
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : Fintype.card (ZMod 2)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_two]
    have hsub : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim u 1
    have hprod : ∏ i : (ZMod 2)ˣ, Polynomial.aeval (omega 2 ^ (i : ZMod 2).val) g =
        Polynomial.aeval (omega 2) g := by
      have h1val : (1 : ZMod 2).val = 1 := rfl
      rw [huniv, Finset.prod_singleton, Units.val_one, h1val, pow_one]
    rw [hprod] at hbd
    have hexp : 2 / 2 = 1 := rfl
    rw [hexp, pow_one]
    exact div_le_div_of_nonneg_right hbd hp_pos.le
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp3 : 3 ≤ p := by
      rcases hp_odd with ⟨m, rfl⟩
      have := hp.two_le
      omega
    have hprod_norm :
        1 ≤ ∏ i : (ZMod p)ˣ, ‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ := by
      rwa [← norm_prod]
    have hle1 : ∀ i : (ZMod p)ˣ,
        ‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k ≤ 1 := by
      intro i
      rw [div_le_one hp_pos]
      have hnorm : ‖omega p ^ (i : ZMod p).val‖ = 1 := by rw [norm_pow, norm_omega, one_pow]
      calc ‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖
          ≤ (g.coeffNorm1 : ℝ) := norm_aeval_le_coeffNorm1 g hnorm
        _ ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hl1
        _ = (p : ℝ) ^ k := by push_cast; rfl
    have h1ne : (1 : (ZMod p)ˣ) ≠ (-1 : (ZMod p)ˣ) := by
      intro heq
      have hval : (1 : ZMod p) = -1 := congrArg Units.val heq
      have h2 : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by ring
          _ = 1 + (-1) := by rw [← hval]
          _ = 0 := add_neg_cancel 1
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hneg1_val : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
      rw [Units.val_neg, Units.val_one]
      rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨q, hq⟩
      subst hq
      exact ZMod.val_neg_one q
    have h1_val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [Units.val_one]
      exact ZMod.val_one p
    have hconj : ‖Polynomial.aeval (omega p ^ (p - 1)) g‖ = ‖Polynomial.aeval (omega p) g‖ := by
      have hstar : Polynomial.aeval (omega p ^ (p - 1)) g =
          star (Polynomial.aeval (omega p) g) := by
        have h1 : omega p ^ (p - 1) = star (omega p) := by
          simpa using (star_omega_pow hp.ne_zero (by omega : 1 ≤ p)).symm
        rw [h1]
        simpa [Complex.star_def] using
          Polynomial.aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom (omega p) g
      rw [hstar, norm_star]
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hprod_div : (1 : ℝ) / ((p : ℝ) ^ k) ^ (p - 1) ≤
        ∏ i : (ZMod p)ˣ, (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
      exact div_le_div_of_nonneg_right hprod_norm (by positivity)
    have hdrop :
        ∏ i : (ZMod p)ˣ, (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k) ≤
          (‖Polynomial.aeval (omega p) g‖ / (p : ℝ) ^ k) ^ 2 := by
      let S : Finset (ZMod p)ˣ := {1, -1}
      calc ∏ i : (ZMod p)ˣ, (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k)
          = (∏ i ∈ S, (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k)) *
              (∏ i ∈ Finset.univ \ S,
                (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k)) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
              (Finset.subset_univ S)]
        _ ≤ (∏ i ∈ S, (‖Polynomial.aeval (omega p ^ (i : ZMod p).val) g‖ / (p : ℝ) ^ k)) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity)
            exact Finset.prod_le_one₀ (fun _ _ => by positivity) (fun i _ => hle1 i)
        _ = (‖Polynomial.aeval (omega p) g‖ / (p : ℝ) ^ k) ^ 2 := by
            rw [mul_one, Finset.prod_pair h1ne, h1_val, pow_one, hneg1_val, hconj, sq]
    have hsq : ((1 : ℝ) / ((p : ℝ) ^ k) ^ (p / 2)) ^ 2 ≤
        (‖Polynomial.aeval (omega p) g‖ / (p : ℝ) ^ k) ^ 2 := by
      have heven : 2 * (p / 2) = p - 1 := by
        rcases hp_odd with ⟨m, rfl⟩
        omega
      calc ((1 : ℝ) / ((p : ℝ) ^ k) ^ (p / 2)) ^ 2
          = (1 : ℝ) / ((p : ℝ) ^ k) ^ (2 * (p / 2)) := by
            rw [div_pow, one_pow, ← pow_mul, mul_comm]
        _ = (1 : ℝ) / ((p : ℝ) ^ k) ^ (p - 1) := by rw [heven]
        _ ≤ (‖Polynomial.aeval (omega p) g‖ / (p : ℝ) ^ k) ^ 2 := hprod_div.trans hdrop
    exact le_of_sq_le_sq hsq (by positivity)

end Cslib.Fourier
