/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LaurentSeries
import CslibFrontier.Foundations.RingTheory.LaurentSeries

/-!
# Cartier on differentials in one local coordinate

A Laurent series `η` represents the differential `η ds`. Its residue is the coefficient at
`-1`. For `q = p ^ u`, the Cartier operator extracts the coefficients at `q * (i + 1) - 1`
and applies inverse Frobenius.

The trace of the residue to the prime field is an `𝔽_p`-linear functional, the traced residue,
and it is invariant under Cartier. Consequently, if each row of a matrix over `𝔽_p` writes `D`
times the Cartier transform of a test differential as a combination of the tests, and `D` has
value `z ∈ 𝔽_p` at the place, then the matrix acts on the vector of traced residues of the tests
by `z`. The tests may be linearly dependent.

## Main definitions

* `Cslib.ForMathlib.LaurentSeries.cartier`: the iterated Cartier operator on a local differential.
* `Cslib.ForMathlib.LaurentSeries.tracedResidue`: `η ↦ Tr_{k/𝔽_p} (Res η)`, as an `𝔽_p`-linear map.

## Main results

* `Cslib.ForMathlib.LaurentSeries.tracedResidue_eq_of_orderTop_sub_nonneg`: the traced residue
  depends only on the principal part.
* `Cslib.ForMathlib.LaurentSeries.tracedResidue_cartier`: the traced residue is invariant under
  Cartier.
* `Cslib.ForMathlib.LaurentSeries.mulVec_tracedResidue`: a matrix whose rows express `D` times the
  Cartier transforms of the tests acts on their traced residues by the boundary value of `D`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18][OpenAI2026HamiltonianPermanent]. Section 18.2 (p. 73) defines
  `ℓ(η) = Tr_{κ/𝔽_p}(Res η)` for the finite residue field `κ` and notes `ℓ(C_q η) = ℓ(η)`.
  The proof of Lemma 18.1 in Section 18.3 (p. 74) computes the action of the matrices on the
  vector `Ω` of traced residues of the tests `b f η₀`. Here the tests are arbitrary and the
  rows are a hypothesis.
-/

public section

open HahnSeries _root_.LaurentSeries
open scoped LaurentSeries LaurentPolynomial

namespace Cslib.ForMathlib.LaurentSeries

variable {k : Type*} [Field k] (p u : ℕ) [ExpChar k p] [PerfectRing k p]

/-- The iterated Cartier operator on the coefficient of a local differential. -/
noncomputable def cartier : k⸨X⸩ →+ k⸨X⸩ where
  toFun η := ofSuppBddBelow
    (fun i : ℤ => (iterateFrobeniusEquiv k p u).symm (η.coeff ((p ^ u : ℕ) * (i + 1) - 1)))
    (by
      refine ⟨min η.order (-1), fun i hi => ?_⟩
      contrapose! hi
      have h₁ : i < η.order := hi.trans_le (min_le_left ..)
      have h₂ : i < -1 := hi.trans_le (min_le_right ..)
      have hq : 0 < (p ^ u : ℕ) := pow_pos (expChar_pos k p) _
      have hq' : 0 ≤ ((p ^ u : ℕ) : ℤ) - 1 := by omega
      rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hq' (show i + 1 ≤ 0 by omega)])
  map_zero' := by ext; simp
  map_add' η ξ := by ext; simp

/-- Cartier extracts the indicated coefficient and takes its unique `p ^ u`-th root. -/
@[simp] theorem coeff_cartier (η : k⸨X⸩) (i : ℤ) :
    (cartier p u η).coeff i =
      (iterateFrobeniusEquiv k p u).symm (η.coeff ((p ^ u : ℕ) * (i + 1) - 1)) := by rfl

@[simp] theorem cartier_zero_apply (f : k⸨X⸩) : cartier p 0 f = f := by
  ext i
  simp

/-- The local coefficient rule for an iterated Cartier transform is the composition of its steps. -/
theorem cartier_succ (f : k⸨X⸩) :
    cartier p (u + 1) f = cartier p u (cartier p 1 f) := by
  ext i
  simp only [coeff_cartier, iterateFrobeniusEquiv_symm_add_apply, sub_add_cancel,
    pow_succ, pow_zero, Nat.cast_mul, Nat.cast_one]
  congr 4
  ring

/-- In positive characteristic Cartier annihilates exact differentials. -/
theorem cartier_derivative [CharP k p] (hu : 0 < u) (f : k⸨X⸩) :
    cartier p u (derivative k f) = 0 := by
  ext i
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp [derivative_apply, hasseDeriv_coeff, sub_add_cancel, zsmul_eq_mul, pow_succ]

/-- For a Laurent differential over a perfect field of characteristic `p`, the one-step
Cartier operator vanishes exactly when the differential has a Laurent antiderivative. -/
theorem cartier_one_eq_zero_iff [CharP k p] (η : k⸨X⸩) :
    cartier p 1 η = 0 ↔ ∃ f : k⸨X⸩, derivative k f = η := by
  refine ⟨fun hη => ?_, ?_⟩
  · let f : k⸨X⸩ := ofSuppBddBelow (fun j : ℤ => (j : k)⁻¹ * η.coeff (j - 1)) (by
      refine ⟨η.order + 1, fun j hj => ?_⟩
      contrapose! hj
      rw [Function.notMem_support, coeff_eq_zero_of_lt_order (by omega), mul_zero])
    have hf (j : ℤ) : f.coeff j = (j : k)⁻¹ * η.coeff (j - 1) := rfl
    refine ⟨f, ?_⟩
    ext i
    simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
      zsmul_eq_mul, hf, add_sub_cancel_right]
    by_cases hi : ((i + 1 : ℤ) : k) = 0
    · obtain ⟨j, hj⟩ := (CharP.intCast_eq_zero_iff k p _).mp hi
      have h := congrArg (fun ξ : k⸨X⸩ => ξ.coeff (j - 1)) hη
      simp only [coeff_cartier, pow_one, sub_add_cancel, coeff_zero, map_eq_zero] at h
      rw [show (p : ℤ) * j - 1 = i by omega] at h
      simp [h]
    · rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  · rintro ⟨f, rfl⟩
    exact cartier_derivative p 1 Nat.zero_lt_one f

/-- The residue of the Cartier transform is the inverse Frobenius of the residue. -/
theorem residue_cartier (η : k⸨X⸩) :
    (cartier p u η).coeff (-1) = (iterateFrobeniusEquiv k p u).symm (η.coeff (-1)) := by
  simp

/-- Multiplication by a Frobenius power of a Laurent monomial before Cartier amounts
to multiplying by that monomial after Cartier. -/
private theorem cartier_single_pow_mul (b : ℤ) (c : k) (η : k⸨X⸩) :
    cartier p u (single b c ^ p ^ u * η) = single b c * cartier p u η := by
  ext i
  rw [coeff_cartier, single_pow, coeff_single_mul, coeff_single_mul, coeff_cartier, map_mul,
    ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply, nsmul_eq_mul]
  congr 3
  ring

private theorem coeff_pow_mul_eq_zero (δ η : k⸨X⸩) {m i : ℤ} {n : ℕ}
    (hn : 0 < n) (hδ : (m : WithTop ℤ) ≤ δ.orderTop) (hi : i < n * m + η.order) :
    (δ ^ n * η).coeff i = 0 := by
  obtain rfl | h₁ := eq_or_ne δ 0
  · simp [zero_pow hn.ne']
  obtain rfl | h₂ := eq_or_ne η 0
  · simp
  have hm : m ≤ δ.order := by
    rwa [← order_eq_orderTop_of_ne_zero h₁, WithTop.coe_le_coe] at hδ
  apply coeff_eq_zero_of_lt_order
  rw [order_mul (pow_ne_zero _ h₁) h₂, order_pow, nsmul_eq_mul]
  exact hi.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hm (by positivity)) _)

/-- Applying Cartier after multiplication by a Frobenius power of a Laurent polynomial. -/
private theorem cartier_laurentPolynomial_pow_mul (D : k[T;T⁻¹]) (η : k⸨X⸩) :
    cartier p u (Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial D ^ p ^ u * η) =
      Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial D * cartier p u η := by
  have : ExpChar k⸨X⸩ p := expChar_of_injective_ringHom (C : k →+* k⸨X⸩).injective p
  induction D using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, add_pow_expChar_pow, add_mul, map_add, hx, hy, add_mul]
  | C_mul_T i c =>
    have hsingle :
        Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial (LaurentPolynomial.C c * .T i) =
          single i c := by
      ext j
      classical
      rw [Cslib.RingTheory.LaurentSeries.coeff_ofLaurentPolynomial,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, coeff_single]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hsingle, cartier_single_pow_mul]

/-- Cartier moves an arbitrary local function outside at the cost of a Frobenius power. -/
theorem cartier_pow_mul (D η : k⸨X⸩) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  have : ExpChar k⸨X⸩ p := expChar_of_injective_ringHom (C : k →+* k⸨X⸩).injective p
  ext i
  let q := p ^ u
  let j : ℤ := q * (i + 1) - 1
  let N := max 0 (max (j - η.order + 1) (i - (cartier p u η).order + 1))
  obtain ⟨P, hP⟩ := Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt D N
  let D' := Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial P
  have hdiff : (N : WithTop ℤ) ≤ (D - D').orderTop := by
    apply le_orderTop_iff_forall.mpr
    intro a ha
    rw [coeff_sub, ← hP a (WithTop.coe_lt_coe.mp ha), sub_self]
  have hq : 0 < q := pow_pos (expChar_pos k p) _
  have hN : 0 ≤ N := le_max_left ..
  have hN₁ : j - η.order + 1 ≤ N := (le_max_left ..).trans (le_max_right ..)
  have hN₂ : i - (cartier p u η).order + 1 ≤ N := (le_max_right ..).trans (le_max_right ..)
  have hleft := coeff_pow_mul_eq_zero (D - D') η hq hdiff (i := j) (by
    have : (1 : ℤ) ≤ q := by omega
    nlinarith [mul_le_mul_of_nonneg_right this hN])
  have hright := coeff_pow_mul_eq_zero (D - D') (cartier p u η) Nat.one_pos hdiff
    (i := i) (by simp; omega)
  rw [pow_one, sub_mul, coeff_sub, sub_eq_zero] at hright
  change ((D - D') ^ p ^ u * η).coeff j = 0 at hleft
  rw [sub_pow_expChar_pow, sub_mul, coeff_sub, sub_eq_zero] at hleft
  calc
    _ = (cartier p u (D' ^ p ^ u * η)).coeff i :=
      congrArg (iterateFrobeniusEquiv k p u).symm hleft
    _ = (D' * cartier p u η).coeff i :=
      congrArg (fun f : k⸨X⸩ => f.coeff i) (cartier_laurentPolynomial_pow_mul p u P η)
    _ = _ := hright.symm

/-- In one local coordinate, the inverse Cartier representative of `D ds` is
`D ^ p * s ^ (p - 1) ds` modulo exact differentials. -/
theorem cartier_one_eq_iff_exact [CharP k p] (η D : k⸨X⸩) :
    cartier p 1 η = D ↔
      ∃ f : k⸨X⸩, derivative k f = η - D ^ p * single ((p : ℤ) - 1) 1 := by
  have hsingle : cartier p 1 (single ((p : ℤ) - 1) (1 : k)) = 1 := by
    ext i
    have hp : 0 < (p : ℤ) := by exact_mod_cast expChar_pos k p
    by_cases h : i = 0
    · subst i
      simp
    · have hi : (p : ℤ) * (i + 1) - 1 ≠ p - 1 := by
        intro he
        apply h
        exact (mul_eq_zero.mp (show (p : ℤ) * i = 0 by linarith only [he])).resolve_left hp.ne'
      simp [coeff_single_of_ne hi, h]
  rw [← cartier_one_eq_zero_iff, map_sub, sub_eq_zero]
  have h := cartier_pow_mul p 1 D (single ((p : ℤ) - 1) 1)
  rw [pow_one, hsingle, mul_one] at h
  rw [h]

omit [PerfectRing k p] in
/-- A function with boundary value `z` acts on residues by `z ^ (p ^ u)` after Frobenius,
provided the differential has pole order at most `p ^ u`. -/
theorem residue_pow_mul_of_boundary (D η : k⸨X⸩) (z : k)
    (hD : (1 : WithTop ℤ) ≤ (D - C z).orderTop) (hη : -(p ^ u : ℕ) ≤ η.order) :
    (D ^ p ^ u * η).coeff (-1) = z ^ p ^ u * η.coeff (-1) := by
  have : ExpChar k⸨X⸩ p := expChar_of_injective_ringHom (C : k →+* k⸨X⸩).injective p
  have h := coeff_pow_mul_eq_zero (D - C z) η (pow_pos (expChar_pos k p) u) hD
    (i := -1) (by rw [mul_one]; omega)
  rw [sub_pow_expChar_pow, sub_mul, coeff_sub, sub_eq_zero, ← map_pow, C_apply,
    coeff_single_zero_mul] at h
  exact h

/-- A local function regular at the chosen place multiplies the residue of a Cartier
transform by its boundary value, including when cancellation occurs among its monomials. -/
theorem residue_mul_cartier_of_boundary (D η : k⸨X⸩) (z : k)
    (hD : (1 : WithTop ℤ) ≤ (D - C z).orderTop) (hη : -(p ^ u : ℕ) ≤ η.order) :
    (D * cartier p u η).coeff (-1) = z * (cartier p u η).coeff (-1) := by
  rw [← cartier_pow_mul, residue_cartier, residue_pow_mul_of_boundary p u D η z hD hη, map_mul,
    ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply, residue_cartier]

end Cslib.ForMathlib.LaurentSeries

open Matrix

namespace Cslib.ForMathlib.LaurentSeries

section CommRing

variable {k : Type*} [CommRing k] (p : ℕ) [Algebra (ZMod p) k]

/-- The trace to the prime field of the residue of a local differential. If `k` is not a
finite free `ZMod p`-module, `Algebra.trace` and hence this map are zero. -/
noncomputable def tracedResidue : k⸨X⸩ →ₗ[ZMod p] ZMod p :=
  Algebra.trace (ZMod p) k ∘ₗ coeff.linearMap (-1)

/-- The traced residue is the trace of the coefficient at `-1`. -/
@[simp] theorem tracedResidue_apply (η : k⸨X⸩) :
    tracedResidue p η = Algebra.trace (ZMod p) k (η.coeff (-1)) := by rfl

/-- Traced residues agree when the difference is regular at the place. -/
theorem tracedResidue_eq_of_orderTop_sub_nonneg {ξ η : k⸨X⸩}
    (h : 0 ≤ (ξ - η).orderTop) : tracedResidue p ξ = tracedResidue p η := by
  rw [← sub_eq_zero, ← map_sub, tracedResidue_apply,
    coeff_eq_zero_of_lt_orderTop (h.trans_lt' (by norm_cast)), map_zero]

end CommRing

variable {k : Type*} [Field k] (p u : ℕ) [Algebra (ZMod p) k] [ExpChar k p] [PerfectRing k p]

/-- The traced residue is invariant under Cartier, since the trace to the prime field is
invariant under inverse Frobenius. -/
theorem tracedResidue_cartier (η : k⸨X⸩) :
    tracedResidue p (cartier p u η) = tracedResidue p η := by
  rw [tracedResidue_apply, tracedResidue_apply, residue_cartier]
  let e := (iterateFrobeniusEquiv k p u).symm
  exact Algebra.trace_eq_of_algEquiv (.ofCommutes e fun r =>
    RingHom.congr_fun (RingHom.ext_zmod ((e : k →+* k).comp (algebraMap _ _)) (algebraMap _ _)) r) _

/-- Suppose each row of `W` writes `D` times the Cartier transform of the test `η i` as a
prime-field combination of the tests, `D - z` vanishes at the place, and every test has pole
order at most `p ^ u`. Then `W` acts on the traced residues of the tests by `z`. -/
theorem mulVec_tracedResidue {ι : Type*} [Fintype ι] (W : Matrix ι ι (ZMod p)) (D : k⸨X⸩)
    (η : ι → k⸨X⸩) (z : ZMod p) (hrow : ∀ i, ∑ j, W i j • η j = D * cartier p u (η i))
    (hD : 1 ≤ (D - C (algebraMap (ZMod p) k z)).orderTop)
    (hη : ∀ i, -(p ^ u : ℕ) ≤ (η i).order) :
    W *ᵥ (fun j => tracedResidue p (η j)) = z • fun j => tracedResidue p (η j) := by
  ext i
  simp_rw [mulVec_apply_eq_sum, Pi.smul_apply, ← smul_eq_mul (W i _), ← map_smul, ← map_sum, hrow]
  rw [map_smul, ← tracedResidue_cartier p u (η i), tracedResidue_apply, tracedResidue_apply,
    residue_mul_cartier_of_boundary p u D (η i) _ hD (hη i), ← Algebra.smul_def, map_smul]

end Cslib.ForMathlib.LaurentSeries
