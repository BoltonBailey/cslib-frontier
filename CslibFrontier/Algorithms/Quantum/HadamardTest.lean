/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Fourier
import CslibFrontier.Foundations.Quantum.Qubits

/-!
# Hadamard tests on the orbit of a permutation

Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5;
[Nielsen, Chuang][NielsenChuang2010], §5.2) runs `t` Hadamard tests against a single work
register. Test `j` prepares a control qubit in `(|0⟩ + |1⟩)/√2`, applies `U^{eⱼ}` to the work
register when the control is set, multiplies the `|1⟩` branch by a phase (`1` for a cosine test,
`i` for a sine test) and applies a Hadamard gate before the control is measured. When `U` permutes
the computational basis and the work register starts at a basis state `g 0` whose orbit
`g k = U^k (g 0)` has period `r`, the amplitude of control outcome `c` and work state `x` is
`2⁻ᵗ ∑_b (∏_{j : b j} zⱼ) [g(∑_{j : b j} eⱼ) = x]`, where `zⱼ` is the phase of test `j` times the
sign `(-1)^{cⱼ}`.

The work state `g 0` is the uniform superposition of the eigenvectors of `U` on the orbit, with
eigenvalues `ω^s = e^{2πis/r}`. So the probability of `c`, the sum over `x` of the squared
amplitudes, is the uniform mixture over `s : ZMod r` of the probabilities of independent tests,
test `j` giving outcome `cⱼ` with probability `(1 + Re (zⱼ ω^{s eⱼ}))/2`
(`Cslib.Quantum.sum_norm_sq_hadamardTest`). Here this is proved by the Parseval identity of the
Fourier transform over `ZMod r`, restricted to the orbit. For order finding, `g k = x^k`
(`Cslib.Quantum.sum_norm_sq_hadamardTest_pow`).

**Scope.** The statement is about amplitudes. The circuits that produce them, and the classical
reconstruction of `s / r` from the outcomes, are separate steps.

## Main results

* `Cslib.Quantum.sum_norm_sq_hadamardTest`: the outcome law of `t` Hadamard tests.
* `Cslib.Quantum.sum_norm_sq_hadamardTest_pow`: the same for the powers of an element.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum

open Finset ZMod Matrix

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

/-- **Parseval over an orbit.** If `g k = g k'` exactly when `k ≡ k' [MOD r]`, the squared norm of
`∑ᵢ wᵢ |g(kᵢ)⟩` is the mean over `s : ZMod r` of `‖∑ᵢ wᵢ ω^{s kᵢ}‖²`. -/
private theorem sum_norm_sq_sum_ite_orbit {r : ℕ} [NeZero r] {g : ℕ → X}
    (hg : ∀ k k', g k = g k' ↔ k ≡ k' [MOD r]) (k : ι → ℕ) (w : ι → ℂ) :
    ∑ x, ‖∑ i, if g (k i) = x then w i else 0‖ ^ 2 =
      (r : ℝ)⁻¹ * ∑ s : ZMod r, ‖∑ i, w i * stdAddChar (s * (k i : ZMod r))‖ ^ 2 := by
  set v : ZMod r → ℂ := fun l => ∑ i, if (k i : ZMod r) = l then w i else 0 with hv
  have hgl : ∀ (n : ℕ) (l : ZMod r), g n = g l.val ↔ (n : ZMod r) = l := by
    intro n l
    rw [hg, ← ZMod.natCast_eq_natCast_iff, natCast_zmod_val]
  have hinj : Function.Injective fun l : ZMod r => g l.val := fun l l' h =>
    (hgl l.val l').mp h ▸ (natCast_zmod_val l).symm
  have hA : ∑ x, ‖∑ i, if g (k i) = x then w i else 0‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := by
    rw [← sum_subset (subset_univ (univ.image fun l : ZMod r => g l.val)), sum_image
      fun l _ l' _ h => hinj h]
    · refine sum_congr rfl fun l _ => ?_
      simp only [hv, hgl]
    · intro x _ hx
      have : ∀ i, g (k i) ≠ x := fun i h => hx (mem_image.mpr
        ⟨(k i : ZMod r), mem_univ _, h ▸ ((hgl _ _).mpr rfl).symm⟩)
      simp [this]
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hsq : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.mpr hr
  have hB : ∀ s : ZMod r, ∑ i, w i * stdAddChar (s * (k i : ZMod r)) =
      (Real.sqrt r : ℂ) * ((qft r : Matrix (ZMod r) (ZMod r) ℂ) *ᵥ v) s := by
    intro s
    simp only [mulVec, dotProduct, qft_apply, hv, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _), mul_comm (w i), ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_mul]
  have hC : ∑ s : ZMod r, ‖((qft r : Matrix (ZMod r) (ZMod r) ℂ) *ᵥ v) s‖ ^ 2 =
      ∑ l, ‖v l‖ ^ 2 := by
    have := congrArg (· ^ 2) ((unitaryEquiv (qft r)).norm_map (WithLp.toLp 2 v))
    simpa only [EuclideanSpace.norm_sq_eq, unitaryEquiv_apply] using this
  simp only [hB, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hr.le, ← mul_sum, hC, hA, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Expanding the product `∏ⱼ (1 + zⱼ ω^{s eⱼ})` over the subsets `b` of the tests. -/
private theorem sum_prod_ite_mul_stdAddChar {r t : ℕ} [NeZero r] (z : Fin t → ℂ) (e : Fin t → ℕ)
    (s : ZMod r) :
    ∑ b : Fin t → Bool, (∏ j, if b j then z j else 1) *
        stdAddChar (s * ((∑ j, if b j then e j else 0 : ℕ) : ZMod r)) =
      ∏ j, (1 + z j * stdAddChar (s * (e j : ZMod r))) := by
  have hpt : ∀ j, (1 + z j * stdAddChar (s * (e j : ZMod r))) =
      ∑ β : Bool, if β then z j * stdAddChar (s * (e j : ZMod r)) else 1 := fun j => by
    simp [add_comm]
  simp only [hpt, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun b _ => ?_
  have hmap : ∀ (S : Finset (Fin t)) (f : Fin t → ZMod r),
      stdAddChar (∑ j ∈ S, f j) = ∏ j ∈ S, stdAddChar (f j) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
  rw [Nat.cast_sum, mul_sum, hmap, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  cases b j <;> simp

/-- For a unit complex number `u`, `‖1 + u‖² / 4 = (1 + Re u) / 2`. -/
private theorem norm_one_add_sq_div_four {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 + u‖ ^ 2 / 4 = (1 + u.re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, ← Complex.sq_norm u, hu]
  simp
  ring

/-- **Statistics of `t` Hadamard tests on one orbit.** Let `g : ℕ → X` enumerate an orbit of
period `r`, so `g k = g k'` exactly when `k ≡ k' [MOD r]`. For the state
`2⁻ᵗ ∑_b (∏_{j : b j} zⱼ) |g(∑_{j : b j} eⱼ)⟩`, whose register is measured, the squared norm is
the mixture over `s : ZMod r` of the products `∏ⱼ (1 + Re (zⱼ ω^{s eⱼ})) / 2`. -/
theorem sum_norm_sq_hadamardTest {r t : ℕ} [NeZero r] {g : ℕ → X}
    (hg : ∀ k k', g k = g k' ↔ k ≡ k' [MOD r]) (e : Fin t → ℕ) {z : Fin t → ℂ}
    (hz : ∀ j, ‖z j‖ = 1) :
    ∑ x, ‖(2 ^ t : ℂ)⁻¹ * ∑ b : Fin t → Bool,
        if g (∑ j, if b j then e j else 0) = x then ∏ j, (if b j then z j else 1) else 0‖ ^ 2 =
      (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ j, (1 + (z j * stdAddChar (s * (e j : ZMod r))).re) / 2 := by
  conv_lhs => simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_norm_sq_sum_ite_orbit hg (fun b : Fin t → Bool => ∑ j, if b j then e j else 0)
    (fun b => (2 ^ t : ℂ)⁻¹ * ∏ j, if b j then z j else 1)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_assoc, ← mul_sum, sum_prod_ite_mul_stdAddChar, norm_mul, norm_prod, mul_pow,
    ← prod_pow, norm_inv, norm_pow, Complex.norm_ofNat, inv_pow, ← pow_mul]
  rw [mul_comm t, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, ← inv_pow,
    show ((4 : ℝ)⁻¹) ^ t = ∏ _j : Fin t, (4 : ℝ)⁻¹ by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_comm, ← div_eq_mul_inv, norm_one_add_sq_div_four]
  rw [norm_mul, hz, one_mul, AddChar.norm_apply]

/-- **Hadamard tests for order finding**: the orbit of the powers `x ^ k` of an element of
order `r` in a finite monoid. -/
theorem sum_norm_sq_hadamardTest_pow {G : Type*} [Monoid G] [Fintype G] [DecidableEq G] {x : G}
    [NeZero (orderOf x)] {t : ℕ} (e : Fin t → ℕ) {z : Fin t → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ∑ y, ‖(2 ^ t : ℂ)⁻¹ * ∑ b : Fin t → Bool,
        if x ^ (∑ j, if b j then e j else 0) = y then ∏ j, (if b j then z j else 1) else 0‖ ^ 2 =
      (orderOf x : ℝ)⁻¹ * ∑ s : ZMod (orderOf x),
        ∏ j, (1 + (z j * stdAddChar (s * (e j : ZMod (orderOf x)))).re) / 2 :=
  sum_norm_sq_hadamardTest (g := (x ^ ·))
    (fun _ _ => (orderOf_pos_iff.mp (NeZero.pos _)).pow_eq_pow_iff_modEq) e hz

end Cslib.Quantum
