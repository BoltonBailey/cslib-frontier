/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.KummerExtension
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange

/-!
# Multiplicative-Subgroup Lagrange Domain and Grand-Product Conservation

Shared algebraic building blocks for multiplicative-subgroup Polynomial IOPs (such as PLONK and
Plookup):

1. **Unconditional grand-product conservation (`prod_eq_of_grandProd_step`,
   `prod_eq_of_cyclicGrandProd_step`)**: over any commutative monoid `M`, both linear (`Fin (n + 1)`
   with `z 0 = z (Fin.last n) = 1`) and cyclic (`Fin n` with `[NeZero n]`, `z 0 = 1`, and wrap
   `i + 1`) step recurrences force `∏ num = ∏ den` with no cancellation or nonzero-denominator
   hypothesis.
2. **Multiplicative-subgroup vanishing and Lagrange interpolation (`subgroupNodes`,
   `subgroupNodes_injective`, `subgroupNodes_mul_ω`, `nodal_subgroupNodes`,
   `X_pow_sub_one_dvd_iff`, `subgroupInterp`, `eval_subgroupInterp`, `natDegree_subgroupInterp_le`,
   `natDegree_subgroupBasis_le`)**: nodes `i ↦ ω ^ i.val` on `Fin n`, the vanishing polynomial
   identity `Lagrange.nodal Finset.univ (subgroupNodes n ω) = X ^ n - 1` for a primitive `n`-th
   root of unity `ω`, divisibility by `X ^ n - 1`, and unconditional degree bounds `≤ n - 1` for
   `subgroupInterp` and `Lagrange.basis` without any `IsPrimitiveRoot` hypothesis.
3. **Verifier challenge record (`GrandProdChallenges`, `GrandProdChallenges.equivProd`)**: the
   challenges `(β, γ, α, ζ)` of a grand-product subgroup Polynomial IOP, with `Fintype` and
   `Nonempty` instances and the splitting into the rounds `(β, γ)` and `(α, ζ)`.

## Main definitions

* `Cslib.Crypto.Protocols.PolynomialIOP.subgroupNodes`: subgroup nodes `i ↦ ω ^ i.val` on `Fin n`.
* `Cslib.Crypto.Protocols.PolynomialIOP.subgroupInterp`: Lagrange interpolant of `f : Fin n → F`
  on `subgroupNodes n ω`.
* `Cslib.Crypto.Protocols.PolynomialIOP.GrandProdChallenges`,
  `Cslib.Crypto.Protocols.PolynomialIOP.GrandProdChallenges.equivProd`: verifier challenge record
  `(β, γ, α, ζ)` and its splitting into the rounds `(β, γ)` and `(α, ζ)`.

## Main results

* `Cslib.Crypto.Protocols.PolynomialIOP.prod_eq_of_grandProd_step`,
  `Cslib.Crypto.Protocols.PolynomialIOP.prod_eq_of_cyclicGrandProd_step`: linear and cyclic
  unconditional commutative-monoid grand-product conservation.
* `Cslib.Crypto.Protocols.PolynomialIOP.nodal_subgroupNodes`,
  `Cslib.Crypto.Protocols.PolynomialIOP.X_pow_sub_one_dvd_iff`: subgroup vanishing polynomial
  identity and divisibility characterization.
* `Cslib.Crypto.Protocols.PolynomialIOP.eval_subgroupInterp`,
  `Cslib.Crypto.Protocols.PolynomialIOP.natDegree_subgroupInterp_le`,
  `Cslib.Crypto.Protocols.PolynomialIOP.natDegree_subgroupBasis_le`: subgroup interpolation
  evaluation and unconditional degree bounds.
-/

public section

namespace Cslib.Crypto.Protocols.PolynomialIOP

open Polynomial Finset
open scoped BigOperators

section GrandProduct

private theorem mul_prod_num_eq_mul_prod_den {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} {z : Fin (n + 1) → M} {num den : Fin n → M},
      (∀ k : Fin n, z k.castSucc * num k = z k.succ * den k) →
      z 0 * ∏ k : Fin n, num k = z (Fin.last n) * ∏ k : Fin n, den k
  | 0, _, _, _, _ => by simp
  | n + 1, z, num, den, hstep => by
    have ih := mul_prod_num_eq_mul_prod_den
      (z := fun i : Fin (n + 1) => z i.castSucc)
      (num := fun k : Fin n => num k.castSucc)
      (den := fun k : Fin n => den k.castSucc)
      (fun k => hstep k.castSucc)
    rw [Fin.castSucc_zero] at ih
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ← mul_assoc, ih]
    have hlast : z (Fin.last n).castSucc * num (Fin.last n) =
        z (Fin.last (n + 1)) * den (Fin.last n) := hstep (Fin.last n)
    calc z (Fin.last n).castSucc * (∏ k : Fin n, den k.castSucc) * num (Fin.last n)
        = (z (Fin.last n).castSucc * num (Fin.last n)) * ∏ k : Fin n, den k.castSucc := by
          rw [mul_right_comm]
      _ = (z (Fin.last (n + 1)) * den (Fin.last n)) * ∏ k : Fin n, den k.castSucc := by
          rw [hlast]
      _ = z (Fin.last (n + 1)) * ((∏ k : Fin n, den k.castSucc) * den (Fin.last n)) := by
          rw [mul_assoc, mul_comm (den (Fin.last n))]

/-- **Unconditional linear grand-product conservation**: over any commutative monoid `M`, any
vector `z : Fin (n + 1) → M` with `z 0 = 1`, `z (Fin.last n) = 1`, and
`z k.castSucc * num k = z k.succ * den k` forces `∏ num = ∏ den` with no cancellation or
nonzero-denominator hypothesis. -/
theorem prod_eq_of_grandProd_step {M : Type*} [CommMonoid M] {n : ℕ}
    {z : Fin (n + 1) → M} {num den : Fin n → M}
    (hz0 : z 0 = 1) (hzL : z (Fin.last n) = 1)
    (hstep : ∀ k : Fin n, z k.castSucc * num k = z k.succ * den k) :
    ∏ k : Fin n, num k = ∏ k : Fin n, den k := by
  have h := mul_prod_num_eq_mul_prod_den hstep
  simpa only [hz0, hzL, one_mul] using h

/-- **Unconditional cyclic grand-product conservation**: over any commutative monoid `M` and
`n > 0`, any vector `z : Fin n → M` with `z 0 = 1` and `z (i + 1) * den i = z i * num i` for all
`i : Fin n` forces `∏ i, num i = ∏ i, den i`, with no cancellation or nonzero-denominator
hypothesis. -/
theorem prod_eq_of_cyclicGrandProd_step {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n]
    (z num den : Fin n → M) (hz0 : z 0 = 1)
    (hstep : ∀ i : Fin n, z (i + 1) * den i = z i * num i) :
    (∏ i : Fin n, num i) = ∏ i : Fin n, den i := by
  let z' : Fin (n + 1) → M := fun k => if h : k.val < n then z ⟨k.val, h⟩ else 1
  refine prod_eq_of_grandProd_step (z := z') ?_ ?_ ?_
  · simp [z', NeZero.pos n, hz0]
  · simp [z']
  · intro i
    have hcast : z' i.castSucc = z i := by simp [z', i.isLt]
    have hsucc : z' i.succ = z (i + 1) := by
      have hn : 0 < n := NeZero.pos n
      by_cases hlt : i.val + 1 < n
      · have hi : i + 1 = ⟨i.val + 1, hlt⟩ := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
        simp [z', hlt, hi]
      · have hi : i + 1 = 0 := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, show i.val + 1 = n by omega,
            Nat.mod_self, Fin.val_zero]
        simp [z', hlt, hi, hz0]
    rw [hcast, hsucc, (hstep i).symm]

end GrandProduct

section SubgroupDomain

/-- The `n` multiplicative-subgroup evaluation nodes `i ↦ ω ^ i.val` on `Fin n`. -/
@[expose] def subgroupNodes {F : Type*} [CommRing F] (n : ℕ) (ω : F) : Fin n → F :=
  fun i => ω ^ i.val

/-- If `ω` is a primitive `n`-th root of unity, then `subgroupNodes n ω : Fin n → F` is
injective. -/
theorem subgroupNodes_injective {F : Type*} [CommRing F] {n : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω n) : Function.Injective (subgroupNodes n ω) :=
  fun i j hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- Multiplying `subgroupNodes n ω i` by `ω` advances the index cyclically to `i + 1`. -/
theorem subgroupNodes_mul_ω {F : Type*} [CommRing F] {n : ℕ} [NeZero n] {ω : F}
    (hω : IsPrimitiveRoot ω n) (i : Fin n) :
    ω * subgroupNodes n ω i = subgroupNodes n ω (i + 1) := by
  have hn : 0 < n := NeZero.pos n
  simp only [subgroupNodes, ← pow_succ']
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self, pow_zero, hω.pow_eq_one]

private theorem nodal_subgroupNodes_sub_isUnit {F : Type*} [Field F] {n : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω n) :
    Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      fun i j => IsUnit (subgroupNodes n ω i - subgroupNodes n ω j) :=
  fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h =>
    hij (subgroupNodes_injective hω h))

/-- The vanishing polynomial `Lagrange.nodal Finset.univ (subgroupNodes n ω)` of the subgroup
`{ω ^ i | i : Fin n}` equals `X ^ n - 1`. -/
theorem nodal_subgroupNodes {F : Type*} [Field F] {n : ℕ} [NeZero n] {ω : F}
    (hω : IsPrimitiveRoot ω n) :
    Lagrange.nodal Finset.univ (subgroupNodes n ω) = X ^ n - 1 := by
  rw [Lagrange.nodal_eq, ← C_1, X_pow_sub_C_eq_prod hω (NeZero.pos n) (one_pow n),
    ← Fin.prod_univ_eq_prod_range]
  simp [subgroupNodes]

/-- A polynomial over `F` is divisible by `X ^ n - 1` iff it vanishes at every
`subgroupNodes n ω i`. -/
theorem X_pow_sub_one_dvd_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {ω : F} (hω : IsPrimitiveRoot ω n) (p : F[X]) :
    (X ^ n - 1) ∣ p ↔ ∀ i : Fin n, p.eval (subgroupNodes n ω i) = 0 := by
  rw [← nodal_subgroupNodes hω,
    Lagrange.nodal_dvd_iff_eval_eq_zero (nodal_subgroupNodes_sub_isUnit hω)]
  simp

/-- Lagrange interpolation of `f : Fin n → F` on `subgroupNodes n ω`. -/
noncomputable def subgroupInterp {F : Type*} [Field F] (n : ℕ) (ω : F) (f : Fin n → F) : F[X] :=
  Lagrange.interpolate Finset.univ (subgroupNodes n ω) f

/-- `subgroupInterp n ω f` agrees with `f` at every subgroup point `subgroupNodes n ω i`. -/
theorem eval_subgroupInterp {F : Type*} [Field F] {n : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω n) (f : Fin n → F) (i : Fin n) :
    (subgroupInterp n ω f).eval (subgroupNodes n ω i) = f i :=
  Lagrange.eval_interpolate_at_node f
    (subgroupNodes_injective hω).injOn (Finset.mem_univ i)

/-- Unconditional degree bound `(subgroupInterp n ω f).natDegree ≤ n - 1` (requiring no
`IsPrimitiveRoot` hypothesis). -/
theorem natDegree_subgroupInterp_le {F : Type*} [Field F] {n : ℕ} (ω : F) (f : Fin n → F) :
    (subgroupInterp n ω f).natDegree ≤ n - 1 := by
  rw [subgroupInterp, ← Lagrange.ringInterpolate_eq_interpolate]
  have h := Lagrange.degree_ringInterpolate_lt (s := Finset.univ) (v := subgroupNodes n ω) f
  have hcard : #(Finset.univ : Finset (Fin n)) = n := by simp
  rw [hcard] at h
  by_cases hp : Lagrange.ringInterpolate Finset.univ (subgroupNodes n ω) f = 0
  · simp [hp]
  · rw [degree_eq_natDegree hp] at h
    have hlt : (Lagrange.ringInterpolate Finset.univ (subgroupNodes n ω) f).natDegree < n :=
      WithBot.coe_lt_coe.mp h
    omega

/-- Unconditional degree bound `(Lagrange.basis Finset.univ (subgroupNodes n ω) j).natDegree ≤
n - 1` (requiring no `IsPrimitiveRoot` hypothesis). -/
theorem natDegree_subgroupBasis_le {F : Type*} [Field F] {n : ℕ} (ω : F) (j : Fin n) :
    (Lagrange.basis Finset.univ (subgroupNodes n ω) j).natDegree ≤ n - 1 := by
  rw [← Lagrange.ringBasis_eq_basis]
  have h := Lagrange.natDegree_ringBasis_le Finset.univ (subgroupNodes n ω) j
  simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using h

end SubgroupDomain

section Challenges

/-- Verifier challenges of a grand-product subgroup Polynomial IOP (such as PLONK and Plookup), in
the order they are sent: the grand-product challenges `(β, γ)`, the constraint-aggregation
challenge `α` and the evaluation point `ζ`. -/
structure GrandProdChallenges (F : Type*) where
  /-- First grand-product challenge `β`. -/
  β : F
  /-- Second grand-product challenge `γ`. -/
  γ : F
  /-- Constraint-aggregation challenge `α`. -/
  α : F
  /-- Evaluation point challenge `ζ`. -/
  ζ : F

/-- `GrandProdChallenges F` as the product of the grand-product round `(β, γ)` and the later
rounds `(α, ζ)`, for conditioning a uniform challenge on its first round. -/
@[expose] def GrandProdChallenges.equivProd (F : Type*) :
    GrandProdChallenges F ≃ (F × F) × (F × F) where
  toFun ch := ((ch.β, ch.γ), (ch.α, ch.ζ))
  invFun
    | ((β, γ), (α, ζ)) => ⟨β, γ, α, ζ⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

instance {F : Type*} [Nonempty F] : Nonempty (GrandProdChallenges F) :=
  (GrandProdChallenges.equivProd F).nonempty

instance {F : Type*} [Fintype F] : Fintype (GrandProdChallenges F) :=
  Fintype.ofEquiv _ (GrandProdChallenges.equivProd F).symm

end Challenges

end Cslib.Crypto.Protocols.PolynomialIOP
