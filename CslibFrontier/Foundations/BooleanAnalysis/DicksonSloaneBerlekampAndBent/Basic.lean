/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, ANF Möbius Inversion, Walsh Transform, and Polar Form

This module establishes the shared zero-`Real` algebraic foundations for quadratic Boolean functions
(`RM(2, n)`), bent functions, and first-order Reed–Muller covering radii:

* Boolean Möbius (algebraic normal form, ANF) coefficients `boolAnfCoeff` and exact algebraic
  degree `boolAlgDeg`;
* Hamming weight `boolHammingWeight` and unnormalized integer Walsh–Hadamard transform
  `boolWalshSum`;
* affine equivalence `IsAffineEquiv`, bentness `IsBent` (with computable `Decidable` instance),
  the quadratic polar form `quadPolarForm`, alternating symmetric `𝔽₂`-bilinear forms
  `IsAltSymBilin`, and the symplectic radical `polarRadical`;
* admissible Dickson triples `ValidDicksonTriple`, canonical normal forms `dicksonNormalForm`, and
  shared `𝔽₂` coordinate-, direct-sum-, and hyperbolic-pair splitting linear equivalences
  (`finSplitLinearEquiv`, `directSumSplitEquiv`, `kerSplitEquiv`, `sympSplitEquiv`).

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.boolAnfCoeff`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg`
* `Cslib.BooleanAnalysis.DicksonBent.boolHammingWeight`
* `Cslib.BooleanAnalysis.DicksonBent.boolWalshSum`
* `Cslib.BooleanAnalysis.DicksonBent.IsAffineEquiv`
* `Cslib.BooleanAnalysis.DicksonBent.IsBent`
* `Cslib.BooleanAnalysis.DicksonBent.quadPolarForm`
* `Cslib.BooleanAnalysis.DicksonBent.polarRadical`
* `Cslib.BooleanAnalysis.DicksonBent.ValidDicksonTriple`
* `Cslib.BooleanAnalysis.DicksonBent.dicksonNormalForm`

## Implementation notes

* All Walsh–Hadamard quantities are kept in `ℤ` (via the signed indicator `zmod2Sign`) rather than
  `ℝ`, preserving `assert_not_exists Real` and computable decidability of `IsBent`.
* `ValidDicksonTriple` is modeled as a `Prop`-valued `structure` with named fields `rank_le` and
  `const_zero_of_linear`, avoiding positional projection chains in downstream proofs.
* Shared `ZMod 2`, Walsh, ANF, and polar-form lemmas used across sibling modules in
  `DicksonSloaneBerlekampAndBent/` are public, while single-file helpers stay `private`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Algebraic normal form degree, Hamming weight, Walsh transform, and affine equivalence -/

/-- Boolean Möbius (ANF) coefficient `∑_{x ⊆ S} f(x) ∈ ZMod 2` of `f` at monomial `S`. -/
@[expose] def boolAnfCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x : Fin n → ZMod 2 => ∀ i : Fin n, x i ≠ 0 → i ∈ S), f x

/-- Exact algebraic (multilinear `𝔽₂`) degree `max {#S | boolAnfCoeff f S ≠ 0}` (`0` for
constants). -/
@[expose] def boolAlgDeg {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (univ.filter fun S : Finset (Fin n) => boolAnfCoeff f S ≠ 0).sup Finset.card

/-- Hamming weight `#{x : Fin n → ZMod 2 | f x ≠ 0}` of a Boolean function `f`. -/
@[expose] def boolHammingWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (univ.filter fun x : Fin n → ZMod 2 => f x ≠ 0).card

/-- Unnormalized integer Walsh–Hadamard sum `∑ x, (-1) ^ (f x + x ⬝ᵥ α)`. -/
@[expose] def boolWalshSum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, if f x + dotProduct x α = 0 then (1 : ℤ) else -1

/-- Affine equivalence of Boolean functions under `GL_n(𝔽₂) ⋉ 𝔽₂ⁿ`. -/
@[expose] def IsAffineEquiv {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
    ∀ x : Fin n → ZMod 2, f x = g (L x + b)

/-- A Boolean function on `n` bits is bent if `(boolWalshSum f α) ^ 2 = 2 ^ n` for every `α`. -/
@[expose] def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 = (2 : ℤ) ^ n

instance instDecidableIsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Decidable (IsBent f) :=
  inferInstanceAs (Decidable (∀ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 = (2 : ℤ) ^ n))

/-- Polar symmetric difference `f(u + v) + f(u) + f(v) + f(0)`; alternating `𝔽₂`-bilinear when
`boolAlgDeg f ≤ 2`. -/
@[expose] def quadPolarForm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) : ZMod 2 :=
  f (u + v) + f u + f v + f 0

/-! ### `ZMod 2` sign algebra and Walsh–Hadamard identities -/

/-- Signed integer indicator `(-1) ^ a` (`1` for `0`, `-1` for `1`) of `a : ZMod 2`. -/
@[expose] def zmod2Sign (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

theorem zmod2Sign_one : zmod2Sign 1 = -1 := rfl

theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  fin_cases a <;> rfl

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, g i) = ∏ i ∈ s, zmod2Sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

theorem even_of_sq_eq_two_pow {m n : ℕ} (h : m ^ 2 = 2 ^ n) : Even n := by
  have hf := congrArg (fun k : ℕ => k.factorization 2) h
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one] at hf
  exact ⟨m.factorization 2, by omega⟩

theorem boolWalshSum_eq_sum_sign {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) :
    boolWalshSum f α = ∑ x : Fin n → ZMod 2, zmod2Sign (f x + dotProduct x α) := rfl

theorem boolWalshSum_zero_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolWalshSum f 0 = (2 : ℤ) ^ n - 2 * (boolHammingWeight f : ℤ) := by
  have hsum : boolWalshSum f 0 =
      ∑ x : Fin n → ZMod 2, ((1 : ℤ) - 2 * if f x ≠ 0 then 1 else 0) :=
    sum_congr rfl fun x _ => by by_cases hx : f x = 0 <;> simp [hx]
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [boolHammingWeight]

theorem boolWalshSum_add_affine_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) (c : ZMod 2) :
    boolWalshSum (fun x => f x + dotProduct x α + c) 0 = zmod2Sign c * boolWalshSum f α := by
  rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by
    simp only [dotProduct_zero, add_zero, ← zmod2Sign_add, add_comm c]

theorem boolHammingWeight_eq_sub_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (f : (Fin n → ZMod 2) → ZMod 2) :
    boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (d - 1) ↔
      boolWalshSum f 0 = (2 : ℤ) ^ d := by
  have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
  have h2d : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := (mul_pow_sub_one (by omega) 2).symm
  have hle : 2 ^ (d - 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [boolWalshSum_zero_eq, ← Int.ofNat_inj]
  push_cast [hle]
  constructor <;> intro h <;> linarith

theorem boolHammingWeight_eq_add_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (d - 1) ↔
      boolWalshSum f 0 = -((2 : ℤ) ^ d) := by
  have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
  have h2d : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := (mul_pow_sub_one (by omega) 2).symm
  rw [boolWalshSum_zero_eq, ← Int.ofNat_inj]
  push_cast
  constructor <;> intro h <;> linarith

theorem fin_sum_split {n : ℕ} {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : m ≤ n)
    (g : Fin n → α) :
    (∑ j : Fin n, g j) =
      (∑ j : Fin m, g ⟨j.val, by omega⟩) +
      (∑ k : Fin (n - m), g ⟨m + k.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hm)), Fin.sum_univ_add]
  rfl

theorem fin_sum_two_mul {α : Type*} [AddCommMonoid α] (h : ℕ)
    (g : Fin (2 * h) → α) :
    (∑ j : Fin (2 * h), g j) =
      ∑ i : Fin h, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Equiv.sum_comp (finCongr (Nat.mul_succ 2 h).symm),
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_castSucc]
    exact congrArg (· + _) (ih fun j => g ⟨j.val, by omega⟩)

theorem fin_fun_ext_shift {n : ℕ} {α : Type*} {k : ℕ} (hk : k ≤ n) {f g : Fin n → α}
    (hhead : ∀ i : Fin n, i.val < k → f i = g i)
    (htail : (fun j : Fin (n - k) => f ⟨j.val + k, by omega⟩) =
      (fun j : Fin (n - k) => g ⟨j.val + k, by omega⟩)) : f = g := by
  ext i
  by_cases hi : i.val < k
  · exact hhead i hi
  · have hidx : (⟨i.val - k + k, by omega⟩ : Fin n) = i :=
      Fin.ext (show i.val - k + k = i.val by omega)
    simpa [hidx] using congrFun htail ⟨i.val - k, by omega⟩

/-- Support `{i | x i ≠ 0}` of a binary vector `x : Fin n → ZMod 2`. -/
@[expose] def vecSupp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

/-- Indicator vector in `Fin n → ZMod 2` of a coordinate subset `S : Finset (Fin n)`. -/
@[expose] def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

theorem vecSupp_indVec {n : ℕ} (S : Finset (Fin n)) :
    vecSupp (indVec S) = S := by
  ext i
  simp [vecSupp, indVec]

private theorem indVec_vecSupp {n : ℕ} (x : Fin n → ZMod 2) :
    indVec (vecSupp x) = x := by
  ext i
  simp only [indVec, vecSupp, mem_filter, mem_univ, true_and]
  rcases ZMod.eq_zero_or_one (x i) with h | h <;> simp [h]

theorem vecSupp_injective {n : ℕ} : Function.Injective (@vecSupp n) :=
  Function.LeftInverse.injective indVec_vecSupp

private theorem card_filter_subset_between {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card = 2 ^ (B \ A).card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (· \ A) (A ∪ ·)
    (fun S hS => mem_powerset.2 (sdiff_subset_sdiff (mem_filter.1 hS).2.2 Subset.rfl))
    (fun T hT => mem_filter.2 ⟨mem_univ _, subset_union_left,
      union_subset hAB ((mem_powerset.1 hT).trans sdiff_subset)⟩)
    (fun S hS => union_sdiff_of_subset (mem_filter.1 hS).2.1)
    (fun T hT => union_sdiff_cancel_left
      (disjoint_of_subset_right (mem_powerset.1 hT) disjoint_sdiff))

theorem card_filter_vecSupp_between {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (univ.filter fun x : Fin n → ZMod 2 => A ⊆ vecSupp x ∧ vecSupp x ⊆ B).card =
      2 ^ (B \ A).card := by
  rw [← card_filter_subset_between hAB]
  exact Finset.card_nbij' vecSupp indVec
    (fun _ hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
    (fun _ hS => mem_filter.2 ⟨mem_univ _, by simpa [vecSupp_indVec] using (mem_filter.1 hS).2⟩)
    (fun _ _ => indVec_vecSupp _) (fun _ _ => vecSupp_indVec _)

theorem sum_zmod2Sign_dotProduct_on_sub {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    (∑ α ∈ univ.filter (fun α : Fin n → ZMod 2 => vecSupp α ⊆ S), zmod2Sign (dotProduct x α)) =
      if ∀ i ∈ S, x i = 0 then (2 : ℤ) ^ S.card else 0 := by
  set subS := univ.filter fun α : Fin n → ZMod 2 => vecSupp α ⊆ S
  by_cases hx0 : ∀ i ∈ S, x i = 0
  · rw [ite_eq_left hx0, Finset.sum_congr rfl fun α hα => by
      have hd0 : dotProduct x α = 0 := Finset.sum_eq_zero fun i _ =>
        if hiS : i ∈ S then by rw [hx0 i hiS, zero_mul]
        else by rw [of_not_not fun hne =>
          hiS ((mem_filter.1 hα).2 (mem_filter.2 ⟨mem_univ _, hne⟩)), mul_zero]
      rw [hd0, zmod2Sign_zero]]
    simpa [subS] using congrArg (fun k : ℕ => (k : ℤ))
      (card_filter_vecSupp_between (Finset.empty_subset S))
  · rw [ite_eq_right hx0]
    push Not at hx0
    obtain ⟨i, hiS, hxi⟩ := hx0
    let e : Fin n → ZMod 2 := Pi.single i 1
    have he_sub : ∀ α ∈ subS, α + e ∈ subS := fun α hα => mem_filter.2 ⟨mem_univ _, fun j hj =>
      if hji : j = i then hji ▸ hiS
      else (mem_filter.1 hα).2 (mem_filter.2 ⟨mem_univ _,
        by simpa [e, Pi.single_apply, hji] using (mem_filter.1 hj).2⟩)⟩
    have hshift : (∑ α ∈ subS, zmod2Sign (dotProduct x (α + e))) =
        ∑ α ∈ subS, zmod2Sign (dotProduct x α) :=
      Finset.sum_nbij' (· + e) (· + e) he_sub he_sub
        (fun α _ => funext fun j => CharTwo.add_cancel_right (α j) (e j))
        (fun α _ => funext fun j => CharTwo.add_cancel_right (α j) (e j)) (fun _ _ => rfl)
    have hxe : dotProduct x e = 1 := by
      simp [e, dotProduct, Pi.single_apply, ZMod.eq_one_of_ne_zero hxi]
    rw [Finset.sum_congr rfl fun α _ => by
        rw [dotProduct_add, hxe, zmod2Sign_add, zmod2Sign_one, mul_neg_one],
      Finset.sum_neg_distrib] at hshift
    linarith only [hshift]

theorem sum_zmod2Sign_dotProduct {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct x v)) = if v = 0 then (2 : ℤ) ^ n else 0 := by
  have h := sum_zmod2Sign_dotProduct_on_sub (univ : Finset (Fin n)) v
  simp_rw [dotProduct_comm v] at h
  simpa [funext_iff] using h

theorem sum_boolWalshSum_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2) = (2 : ℤ) ^ (2 * n) := by
  have h1 : ∀ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 = ∑ x, ∑ y,
      zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y)) := fun α => by
    sum_ring [boolWalshSum_eq_sum_sign, dotProduct_comm α, add_dotProduct, zmod2Sign_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 (x : Fin n → ZMod 2) :
      (∑ α, ∑ y, zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y))) = (2 : ℤ) ^ n := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_zmod2Sign_dotProduct,
      show ∀ y : Fin n → ZMod 2, x + y = 0 ↔ x = y from
        fun _ => by simp [funext_iff, CharTwo.add_eq_zero],
      mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte, CharTwo.add_self_eq_zero,
      zmod2Sign_zero, one_mul]
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  simp [← pow_add, two_mul]

theorem walsh_inversion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α * zmod2Sign (dotProduct x α)) =
      (2 : ℤ) ^ n * zmod2Sign (f x) := by
  have h1 : ∀ α : Fin n → ZMod 2, boolWalshSum f α * zmod2Sign (dotProduct x α) =
      ∑ y, zmod2Sign (dotProduct α (y + x)) * zmod2Sign (f y) := fun α => by
    sum_ring [boolWalshSum_eq_sum_sign, dotProduct_comm α, add_dotProduct, zmod2Sign_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_zmod2Sign_dotProduct,
    show ∀ y : Fin n → ZMod 2, y + x = 0 ↔ y = x from
      fun _ => by simp [funext_iff, CharTwo.add_eq_zero],
    ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-! ### ANF Möbius inversion and algebraic degree bounds -/

theorem prod_eq_ite_subset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    (∏ i ∈ S, x i) = if S ⊆ vecSupp x then (1 : ZMod 2) else 0 := by
  by_cases hS : S ⊆ vecSupp x
  · rw [ite_eq_left hS]
    exact Finset.prod_eq_one fun i hi => ZMod.eq_one_of_ne_zero (mem_filter.1 (hS hi)).2
  · rw [ite_eq_right hS]
    obtain ⟨i, hiS, hni⟩ := Finset.not_subset.1 hS
    exact Finset.prod_eq_zero hiS (by simpa [vecSupp] using hni)

private theorem boolAnfCoeff_eq_sum_powerset {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    boolAnfCoeff f S = ∑ T ∈ S.powerset, f (indVec T) :=
  Finset.sum_nbij' vecSupp indVec
    (fun _ hx => mem_powerset.2 fun i hi => (mem_filter.1 hx).2 i (mem_filter.1 hi).2)
    (fun T hT => mem_filter.2 ⟨mem_univ _, fun i hi =>
      mem_powerset.1 hT (by_contra fun h => hi (by simp [indVec, h]))⟩)
    (fun _ _ => indVec_vecSupp _) (fun _ _ => vecSupp_indVec _) (fun x _ => by rw [indVec_vecSupp])

private theorem sum_const_between_zmod2 {n : ℕ} (A B : Finset (Fin n)) (c : ZMod 2) :
    (∑ _S ∈ univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B), c) =
      if A = B then c else 0 := by
  by_cases hsub : A ⊆ B
  · rw [Finset.sum_const, nsmul_eq_mul, card_filter_subset_between hsub,
      Nat.cast_pow, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_pow_eq, ite_mul,
      one_mul, zero_mul]
    exact if_congr ⟨fun h => hsub.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h)),
      fun h => by simp [h]⟩ rfl rfl
  · rw [ite_eq_right fun h => hsub h.subset,
      filter_false_of_mem fun _ _ h => hsub (h.1.trans h.2), sum_empty]

theorem anf_expansion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i := by
  have h1 : (∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i) =
      ∑ S ∈ (vecSupp x).powerset, ∑ T ∈ S.powerset, f (indVec T) := by
    simp_rw [prod_eq_ite_subset, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      boolAnfCoeff_eq_sum_powerset]
    exact sum_congr (ext fun S => by simp [mem_powerset]) fun _ _ => rfl
  rw [h1, Finset.sum_comm' (t' := (vecSupp x).powerset)
      (s' := fun T => univ.filter fun S : Finset (Fin n) => T ⊆ S ∧ S ⊆ vecSupp x) fun S T => by
    simp only [mem_powerset, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩]
  simp_rw [sum_const_between_zmod2]
  simp [indVec_vecSupp]

theorem boolAnfCoeff_unique {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i)
    (S : Finset (Fin n)) :
    boolAnfCoeff f S = c S := by
  rw [boolAnfCoeff_eq_sum_powerset]
  simp_rw [hf, prod_eq_ite_subset, vecSupp_indVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have hterm (U : Finset (Fin n)) :
      (∑ T ∈ S.powerset, if U ⊆ T then c U else 0) = if U = S then c U else 0 := by
    rw [← Finset.sum_filter, show S.powerset.filter (U ⊆ ·) =
        univ.filter fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S from
      ext fun T => by simp [mem_powerset, and_comm], sum_const_between_zmod2]
  simp [hterm]

private theorem boolAnfCoeff_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    boolAnfCoeff (f + g) S = boolAnfCoeff f S + boolAnfCoeff g S := by
  simp [boolAnfCoeff, Finset.sum_add_distrib]

theorem boolAlgDeg_le_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) :
    boolAlgDeg f ≤ d ↔ ∀ S : Finset (Fin n), d < S.card → boolAnfCoeff f S = 0 := by
  simp only [boolAlgDeg, Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h S hS => by_contra fun hne => (h S hne).not_gt hS,
    fun h S hne => le_of_not_gt fun hgt => hne (h S hgt)⟩

theorem boolAlgDeg_le_of_sum_monomials {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i) :
    boolAlgDeg f ≤ d :=
  (boolAlgDeg_le_iff f d).2 fun S hS => (boolAnfCoeff_unique f c hf S).trans (hc S hS)

theorem boolAlgDeg_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (f + g) ≤ max (boolAlgDeg f) (boolAlgDeg g) :=
  (boolAlgDeg_le_iff _ _).2 fun S hS => by
    rw [boolAnfCoeff_add, (boolAlgDeg_le_iff f _).1 (le_max_left _ _) S hS,
      (boolAlgDeg_le_iff g _).1 (le_max_right _ _) S hS, add_zero]

private theorem boolAnfCoeff_monomial {n : ℕ} (T S : Finset (Fin n)) :
    boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S = if S = T then 1 else 0 :=
  boolAnfCoeff_unique (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i)
    (fun U => if U = T then 1 else 0) (fun x => by simp) S

private theorem boolAlgDeg_monomial {n : ℕ} (T : Finset (Fin n)) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) = T.card := by
  rw [boolAlgDeg, show (univ.filter fun S : Finset (Fin n) =>
      boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S ≠ 0) = {T} from
    ext fun S => by simp [boolAnfCoeff_monomial], Finset.sup_singleton]

theorem boolAlgDeg_coord_le_one {n : ℕ} (i : Fin n) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => x i) ≤ 1 := by
  simpa [Finset.prod_singleton] using (boolAlgDeg_monomial ({i} : Finset (Fin n))).le

theorem boolAlgDeg_const {n : ℕ} (c : ZMod 2) :
    boolAlgDeg (fun _ : Fin n → ZMod 2 => c) = 0 :=
  Nat.eq_zero_of_le_zero <| boolAlgDeg_le_of_sum_monomials _ (fun S => if S = ∅ then c else 0)
    (fun S hS => ite_eq_right fun h => by simp [h] at hS) (fun _ => by simp)

theorem boolAlgDeg_mul_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (fun x => f x * g x) ≤ boolAlgDeg f + boolAlgDeg g := by
  have hprod (S T : Finset (Fin n)) (x : Fin n → ZMod 2) :
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i := by
    simp only [prod_eq_ite_subset, union_subset_iff]
    split_ifs <;> simp_all
  let c : Finset (Fin n) → ZMod 2 := fun U =>
    ∑ p ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter (fun p => p.1 ∪ p.2 = U),
      boolAnfCoeff f p.1 * boolAnfCoeff g p.2
  refine boolAlgDeg_le_of_sum_monomials _ c (fun U hU => Finset.sum_eq_zero fun p hp => ?_)
    fun x => ?_
  · have hcard : U.card ≤ p.1.card + p.2.card := (mem_filter.1 hp).2 ▸ Finset.card_union_le p.1 p.2
    by_cases h1 : boolAlgDeg f < p.1.card
    · rw [(boolAlgDeg_le_iff f _).1 le_rfl p.1 h1, zero_mul]
    · rw [(boolAlgDeg_le_iff g _).1 le_rfl p.2 (by omega), mul_zero]
  · rw [anf_expansion f x, anf_expansion g x, Finset.sum_mul_sum, ← Finset.sum_product',
      univ_product_univ,
      ← Finset.sum_fiberwise (univ : Finset (Finset (Fin n) × Finset (Fin n))) (fun p => p.1 ∪ p.2)]
    refine sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun p hp => by rw [mul_mul_mul_comm, hprod, (mem_filter.1 hp).2]

theorem boolAlgDeg_sum_le {n d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin n → ZMod 2) → ZMod 2) (hg : ∀ i ∈ s, boolAlgDeg (g i) ≤ d) :
    boolAlgDeg (fun x => ∑ i ∈ s, g i x) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boolAlgDeg_const]
  | @insert a s ha ih =>
    have heq : (fun x : Fin n → ZMod 2 => ∑ i ∈ insert a s, g i x) =
        g a + fun x => ∑ i ∈ s, g i x := funext fun _ => Finset.sum_insert ha
    exact heq ▸ (boolAlgDeg_add_le _ _).trans
      (max_le (hg a (mem_insert_self a s)) (ih fun i hi => hg i (mem_insert_of_mem hi)))

theorem boolAlgDeg_const_mul_le {n : ℕ} (c : ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (fun x => c * f x) ≤ boolAlgDeg f := by
  simpa [boolAlgDeg_const] using boolAlgDeg_mul_le (fun _ => c) f

theorem boolAlgDeg_dotProduct_le_one {n : ℕ} (α : Fin n → ZMod 2) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct x α) ≤ 1 :=
  boolAlgDeg_sum_le univ (fun i x => x i * α i) fun i _ => by
    simpa [mul_comm] using (boolAlgDeg_const_mul_le (α i) (fun x => x i)).trans
      (boolAlgDeg_coord_le_one i)

theorem boolAlgDeg_affine_le {n m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    boolAlgDeg (fun x => f (L x + b)) ≤ boolAlgDeg f := by
  have hcoord (j : Fin m) : boolAlgDeg (fun x : Fin n → ZMod 2 => L x j + b j) ≤ 1 := by
    let a : Fin n → ZMod 2 := fun i => L (Pi.single i 1) j
    have hlin : (fun x : Fin n → ZMod 2 => L x j + b j) =
        (fun x => dotProduct x a) + (fun _ => b j) := funext fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, dotProduct, a]
    simpa [hlin, boolAlgDeg_const] using
      (boolAlgDeg_add_le (fun x => dotProduct x a) (fun _ => b j)).trans
        (max_le (boolAlgDeg_dotProduct_le_one a) (by simp [boolAlgDeg_const]))
  have hprod (S : Finset (Fin m)) :
      boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ j ∈ S, (L x + b) j) ≤ S.card := by
    induction S using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert j S hj ih =>
      simp_rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm S.card 1]
      exact (boolAlgDeg_mul_le _ _).trans (Nat.add_le_add (hcoord j) ih)
  have hf_eq : (fun x : Fin n → ZMod 2 => f (L x + b)) =
      fun x => ∑ S ∈ univ.filter (fun S : Finset (Fin m) => S.card ≤ boolAlgDeg f),
        boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j := funext fun x =>
    (anf_expansion f (L x + b)).trans (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => by
      rw [(boolAlgDeg_le_iff f _).1 le_rfl S (by simpa using hS), zero_mul]).symm
  rw [hf_eq]
  exact boolAlgDeg_sum_le _ _ fun S hS =>
    (boolAlgDeg_const_mul_le _ _).trans ((hprod S).trans (mem_filter.1 hS).2)

theorem boolAlgDeg_eq_of_isAffineEquiv {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineEquiv f g) : boolAlgDeg f = boolAlgDeg g := by
  obtain ⟨L, b, hfg⟩ := h
  refine le_antisymm (funext hfg ▸ boolAlgDeg_affine_le g L.toLinearMap b) ?_
  have hg : g = fun y => f (L.symm y + L.symm b) := funext fun y => by
    rw [hfg, map_add, L.apply_symm_apply, L.apply_symm_apply, add_assoc,
      show b + b = 0 from funext fun _ => CharTwo.add_self_eq_zero _, add_zero]
  exact hg ▸ boolAlgDeg_affine_le f L.symm.toLinearMap (L.symm b)

/-! ### Polar form bilinearity, radical submodule, and Dickson normal form -/

private theorem quadPolarForm_monomial_card_le_two {n : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ 2) :
    (∀ u v₁ v₂ : Fin n → ZMod 2,
      quadPolarForm (fun x => ∏ i ∈ S, x i) u (v₁ + v₂) =
        quadPolarForm (fun x => ∏ i ∈ S, x i) u v₁ +
        quadPolarForm (fun x => ∏ i ∈ S, x i) u v₂) ∧
    (∀ u : Fin n → ZMod 2, quadPolarForm (fun x => ∏ i ∈ S, x i) u u = 0) := by
  have hle : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hle with h0 | h1 | h2
  · rw [Finset.card_eq_zero.1 h0]
    constructor <;> intros <;> simp [quadPolarForm, CharTwo.add_self_eq_zero]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have h0 (x y : ZMod 2) : x + y + x + y = 0 := by fin_cases x <;> fin_cases y <;> rfl
    exact ⟨fun u v₁ v₂ => by simp [quadPolarForm, h0], fun u => by simp [quadPolarForm, h0]⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    have hform (u v : Fin n → ZMod 2) :
        quadPolarForm (fun x => ∏ i ∈ ({a, b} : Finset (Fin n)), x i) u v =
          u a * v b + u b * v a := by
      simp only [quadPolarForm, Finset.prod_pair hab, Pi.add_apply, Pi.zero_apply, mul_zero,
        add_zero]
      have h (x₁ x₂ y₁ y₂ : ZMod 2) :
          (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + x₂ * y₁ := by
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
      exact h (u a) (u b) (v a) (v b)
    exact ⟨fun u v₁ v₂ => by
        simp only [hform, Pi.add_apply]
        ring,
      fun u => by rw [hform, mul_comm (u b) (u a), CharTwo.add_self_eq_zero]⟩

theorem quadPolarForm_add_right {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u v₁ v₂ : Fin n → ZMod 2) :
    quadPolarForm f u (v₁ + v₂) = quadPolarForm f u v₁ + quadPolarForm f u v₂ := by
  have hexp (x : Fin n → ZMod 2) : f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
      boolAnfCoeff f S * ∏ i ∈ S, x i :=
    (anf_expansion f x).trans (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => by
      rw [(boolAlgDeg_le_iff f 2).1 hf S (by simpa using hS), zero_mul]).symm
  have hpol (x y : Fin n → ZMod 2) : quadPolarForm f x y =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
        boolAnfCoeff f S * quadPolarForm (fun z => ∏ i ∈ S, z i) x y := by
    sum_ring [quadPolarForm, hexp]
  rw [hpol u (v₁ + v₂), hpol u v₁, hpol u v₂, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun S hS => by
    rw [(quadPolarForm_monomial_card_le_two (mem_filter.1 hS).2).1 u v₁ v₂, mul_add]

theorem quadPolarForm_symm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    quadPolarForm f u v = quadPolarForm f v u := by
  unfold quadPolarForm
  rw [add_comm u v]
  ring

theorem quadPolarForm_add_left {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u₁ u₂ v : Fin n → ZMod 2) :
    quadPolarForm f (u₁ + u₂) v = quadPolarForm f u₁ v + quadPolarForm f u₂ v := by
  rw [quadPolarForm_symm, quadPolarForm_add_right hf v u₁ u₂,
    quadPolarForm_symm f v u₁, quadPolarForm_symm f v u₂]

theorem quadPolarForm_self {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u : Fin n → ZMod 2) :
    quadPolarForm f u u = 0 := by
  rw [quadPolarForm, show u + u = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
    show f 0 + f u + f u + f 0 = (f 0 + f 0) + (f u + f u) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

private theorem quadPolarForm_zero_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (v : Fin n → ZMod 2) :
    quadPolarForm f 0 v = 0 := by
  rw [quadPolarForm, zero_add,
    show f v + f 0 + f v + f 0 = (f v + f v) + (f 0 + f 0) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

theorem quadPolarForm_smul_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : ZMod 2) (u v : Fin n → ZMod 2) :
    quadPolarForm f (c • u) v = c * quadPolarForm f u v := by
  rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp [quadPolarForm_zero_left]

theorem quadPolarForm_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    quadPolarForm (fun x => f x + g x) u v = quadPolarForm f u v + quadPolarForm g u v := by
  unfold quadPolarForm
  ring

theorem quadPolarForm_const {n : ℕ} (c : ZMod 2) (u v : Fin n → ZMod 2) :
    quadPolarForm (fun _ => c) u v = 0 := by
  rw [quadPolarForm, show c + c + c + c = (c + c) + (c + c) by ring, CharTwo.add_self_eq_zero]

theorem quadPolarForm_dotProduct {n : ℕ} (α : Fin n → ZMod 2)
    (u v : Fin n → ZMod 2) :
    quadPolarForm (fun x => dotProduct x α) u v = 0 := by
  simp only [quadPolarForm, add_dotProduct, zero_dotProduct, add_zero]
  rw [show u ⬝ᵥ α + v ⬝ᵥ α + u ⬝ᵥ α + v ⬝ᵥ α = (u ⬝ᵥ α + u ⬝ᵥ α) + (v ⬝ᵥ α + v ⬝ᵥ α) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- Predicate characterizing an alternating symmetric `𝔽₂`-bilinear form on `𝔽₂ⁿ`. -/
structure IsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Prop where
  /-- Additivity in the second argument. -/
  add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂
  /-- Symmetry. -/
  symm : ∀ u v, B u v = B v u
  /-- Vanishing on the diagonal. -/
  self_zero : ∀ u, B u u = 0

instance instDecidableIsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Decidable (IsAltSymBilin B) :=
  decidable_of_iff
    ((∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂) ∧
     (∀ u v, B u v = B v u) ∧
     (∀ u, B u u = 0))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem quadPolarForm_isAltSymBilin {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) : IsAltSymBilin (quadPolarForm f) :=
  ⟨quadPolarForm_add_right hf, quadPolarForm_symm f, quadPolarForm_self f⟩

theorem isAltSymBilin_add_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u₁ u₂ v : Fin n → ZMod 2) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [hB.symm, hB.add_right, hB.symm v u₁, hB.symm v u₂]

private theorem isAltSymBilin_zero_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) : B u 0 = 0 := by
  simpa [CharTwo.add_self_eq_zero] using hB.add_right u 0 0

theorem isAltSymBilin_zero_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (v : Fin n → ZMod 2) : B 0 v = 0 :=
  (hB.symm 0 v).trans (isAltSymBilin_zero_right hB v)

theorem isAltSymBilin_smul_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B (c • u) v = c * B u v := by
  rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp [isAltSymBilin_zero_left hB]

theorem isAltSymBilin_smul_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B u (c • v) = c * B u v := by
  rw [hB.symm, isAltSymBilin_smul_left hB, hB.symm]

theorem isAltSymBilin_sum_left {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (s : Finset ι) (g : ι → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    B (∑ i ∈ s, g i) v = ∑ i ∈ s, B (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAltSymBilin_zero_left hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, isAltSymBilin_add_left hB, ih]

theorem isAltSymBilin_sum_right {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) (s : Finset ι) (g : ι → Fin n → ZMod 2) :
    B u (∑ i ∈ s, g i) = ∑ i ∈ s, B u (g i) := by
  rw [hB.symm, isAltSymBilin_sum_left hB]
  exact sum_congr rfl fun i _ => hB.symm _ _

/-- The symplectic radical `{u | ∀ v, quadPolarForm f u v = 0}` of a quadratic Boolean function
`f`. -/
@[expose] def polarRadical {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (hf : boolAlgDeg f ≤ 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | ∀ v : Fin n → ZMod 2, quadPolarForm f u v = 0}
  zero_mem' v := by exact quadPolarForm_zero_left f v
  add_mem' {u₁ u₂} hu₁ hu₂ v := by
    rw [quadPolarForm_add_left hf u₁ u₂ v, hu₁ v, hu₂ v, add_zero]
  smul_mem' c {u} hu v := by
    rw [quadPolarForm_smul_left f c u v, hu v, mul_zero]

/-- Admissible Dickson invariant triples `(h, ε, c)`: `2 * h + ε.toNat ≤ n` and
`ε = true → c = 0`. -/
structure ValidDicksonTriple (n h : ℕ) (ε : Bool) (c : ZMod 2) : Prop where
  /-- The symplectic pairs and optional trailing linear coordinate fit inside `n` bits. -/
  rank_le : 2 * h + (if ε then 1 else 0) ≤ n
  /-- When the trailing linear term is present (`ε = true`), the constant term is normalized to
  `0`. -/
  const_zero_of_linear : ε = true → c = 0

theorem ValidDicksonTriple.two_mul_le {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) : 2 * h ≤ n := by
  have := hv.rank_le
  cases ε <;> simp at this <;> omega

theorem ValidDicksonTriple.two_mul_lt {n h : ℕ} {c : ZMod 2}
    (hv : ValidDicksonTriple n h true c) : 2 * h < n := by
  have := hv.rank_le
  simp at this
  omega

/-- Canonical Dickson normal form `∑_{i < h} x_{2i} x_{2i+1} + ε · x_{2h} + c` on `𝔽₂ⁿ`. -/
@[expose] def dicksonNormalForm (n h : ℕ) (ε : Bool) (c : ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  (∑ i ∈ range h,
    if hi : 2 * i + 1 < n then
      x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
    else 0) +
    (if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) + c

/-! ### Shared `𝔽₂` linear-splitting, coordinate-splitting, and subspace-counting helpers -/

theorem eq_dotProduct_add_of_quadPolarForm_eq_zero {n : ℕ}
    {g : (Fin n → ZMod 2) → ZMod 2} (hg : ∀ u v, quadPolarForm g u v = 0) :
    ∃ α : Fin n → ZMod 2, ∀ x, g x = dotProduct x α + g 0 := by
  let α : Fin n → ZMod 2 := fun i => g (Pi.single i 1) + g 0
  have hlin (u v : Fin n → ZMod 2) : g (u + v) + g 0 = (g u + g 0) + (g v + g 0) :=
    CharTwo.add_eq_zero.1 <| by
      rw [show g (u + v) + g 0 + (g u + g 0 + (g v + g 0)) = quadPolarForm g u v + (g 0 + g 0) by
          rw [quadPolarForm]
          ring,
        hg u v, CharTwo.add_self_eq_zero, add_zero]
  have hsum (x : Fin n → ZMod 2) (s : Finset (Fin n)) :
      g (∑ i ∈ s, x i • Pi.single i (1 : ZMod 2)) + g 0 = ∑ i ∈ s, x i * α i := by
    induction s using Finset.induction_on with
    | empty => simp [CharTwo.add_self_eq_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin, ih]
      rcases ZMod.eq_zero_or_one (x i) with h | h <;> simp [h, α, CharTwo.add_self_eq_zero]
  refine ⟨α, fun x => CharTwo.add_eq_zero.1 ?_⟩
  have hgx : g x + g 0 = dotProduct x α := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    exact hsum x univ
  rw [show g x + (dotProduct x α + g 0) = (g x + g 0) + dotProduct x α by ring, hgx,
    CharTwo.add_self_eq_zero]

theorem card_submodule_eq_pow_finrank {n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ S)] :
    (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card =
      2 ^ Module.finrank (ZMod 2) S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := S), ZMod.card]

theorem finrank_eq_of_card_submodule {n d : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ S)]
    (hcard : (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card = 2 ^ d) :
    Module.finrank (ZMod 2) S = d := by
  have h := card_submodule_eq_pow_finrank S
  rw [hcard] at h
  exact Nat.pow_right_injective (by omega : 1 < 2) h.symm

private theorem finrank_ker_of_surjective {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W]
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] W) (hsurj : Function.Surjective f) :
    Module.finrank (ZMod 2) (LinearMap.ker f) + Module.finrank (ZMod 2) W = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

private noncomputable def kerEquivOfSurj {n d : ℕ} {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W]
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] W) (hsurj : Function.Surjective f)
    (hd : Module.finrank (ZMod 2) W = d) :
    (Fin (n - d) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker f :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  LinearEquiv.ofFinrankEq _ _ (by
    have hker := finrank_ker_of_surjective f hsurj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega)

/-- Coordinate splitting `𝔽₂ⁿ ≃ₗ 𝔽₂ᵏ × 𝔽₂^(n - k)` separating the first `k` coordinates from the
remaining `n - k` coordinates. -/
@[expose] def finSplitLinearEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2) where
  toFun y := (fun i => y ⟨i.val, by omega⟩, fun j => y ⟨k + j.val, by omega⟩)
  invFun p i := if hi : i.val < k then p.fst ⟨i.val, hi⟩ else p.snd ⟨i.val - k, by omega⟩
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  left_inv y := by
    ext i
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact congrArg y (Fin.ext (show k + (i.val - k) = i.val by omega))
  right_inv p := by
    rcases p with ⟨a, r⟩
    refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun j => ?_)
    have hnot : ¬ (k + j.val < k) := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg r (Fin.ext (show k + j.val - k = j.val by omega))

theorem finSplitLinearEquiv_symm_fst {n k : ℕ} (hk : k ≤ n)
    (a : Fin k → ZMod 2) (r : Fin (n - k) → ZMod 2) (i : Fin k) :
    (finSplitLinearEquiv hk).symm (a, r) ⟨i.val, by omega⟩ = a i :=
  congrFun (congrArg Prod.fst ((finSplitLinearEquiv hk).apply_symm_apply (a, r))) i

theorem finSplitLinearEquiv_symm_snd {n k : ℕ} (hk : k ≤ n)
    (a : Fin k → ZMod 2) (r : Fin (n - k) → ZMod 2) (j : Fin (n - k)) :
    (finSplitLinearEquiv hk).symm (a, r) ⟨k + j.val, by omega⟩ = r j :=
  congrFun (congrArg Prod.snd ((finSplitLinearEquiv hk).apply_symm_apply (a, r))) j

/-- Direct-sum linear equivalence `𝔽₂ᵏ × 𝔽₂^(n - k) ≃ₗ 𝔽₂ⁿ` induced by a linearly independent
`k`-tuple `v` and a disjoint complementary subspace `W ≃ₗ 𝔽₂^(n - k)`. -/
noncomputable def directSumSplitEquiv {n k : ℕ}
    (v : Fin k → Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (eW : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] W)
    (hli : LinearIndependent (ZMod 2) v)
    (hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range v)) W) :
    ((Fin k → ZMod 2) × (Fin (n - k) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  let M : ((Fin k → ZMod 2) × (Fin (n - k) → ZMod 2)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p => (∑ i : Fin k, p.fst i • v i) + (eW p.snd).val
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by simp [smul_add, Finset.smul_sum, smul_smul] }
  have hMinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, r⟩ h0
    have hsumU : (∑ i : Fin k, a i • v i) ∈ Submodule.span (ZMod 2) (Set.range v) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hEq : (∑ i : Fin k, a i • v i) = (eW r).val :=
      funext fun j => CharTwo.add_eq_zero.mp (congrFun h0 j)
    have hmem : (eW r).val ∈ Submodule.span (ZMod 2) (Set.range v) ⊓ W :=
      ⟨hEq ▸ hsumU, (eW r).property⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    have hr : r = 0 := eW.injective ((Subtype.ext hmem).trans (map_zero eW).symm)
    rw [hmem] at hEq
    exact Prod.ext (funext ((Fintype.linearIndependent_iff.mp hli) a hEq)) hr
  LinearEquiv.ofBijective M <| (Fintype.bijective_iff_injective_and_card M).mpr ⟨hMinj, by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hk : k ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        hli.fintype_card_le_finrank
    simp [Fintype.card_prod, Fintype.card_pi, ← pow_add, Nat.add_sub_of_le hk]⟩

theorem directSumSplitEquiv_apply {n k : ℕ}
    (v : Fin k → Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (eW : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] W)
    (hli : LinearIndependent (ZMod 2) v)
    (hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range v)) W)
    (p : (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2)) :
    directSumSplitEquiv v W eW hli hdisj p = (∑ i : Fin k, p.fst i • v i) + (eW p.snd).val := by
  rfl

theorem directSumSplitEquiv_single_zero {n k : ℕ}
    (v : Fin k → Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (eW : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] W)
    (hli : LinearIndependent (ZMod 2) v)
    (hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range v)) W) (i : Fin k) :
    directSumSplitEquiv v W eW hli hdisj (Pi.single i 1, 0) = v i := by
  simp [directSumSplitEquiv_apply, Pi.single_apply]

theorem directSumSplitEquiv_zero_snd {n k : ℕ}
    (v : Fin k → Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (eW : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] W)
    (hli : LinearIndependent (ZMod 2) v)
    (hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range v)) W) (r : Fin (n - k) → ZMod 2) :
    directSumSplitEquiv v W eW hli hdisj (0, r) = (eW r).val := by
  simp [directSumSplitEquiv_apply]

private theorem surjective_of_section {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    Function.Surjective φ := fun y =>
  ⟨∑ i : Fin k, y i • v i, by
    rw [map_sum]
    ext j
    simp [hφv, Pi.single_apply]⟩

theorem le_of_section {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    k ≤ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker := finrank_ker_of_surjective φ (surjective_of_section φ v hφv)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  omega

private theorem linearIndependent_of_section {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : φ (∑ j : Fin k, c j • v j) i = 0 := by rw [hc, map_zero, Pi.zero_apply]
  simpa [map_sum, hφv, Pi.single_apply] using h0

private theorem disjoint_span_ker_of_section {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    Disjoint (Submodule.span (ZMod 2) (Set.range v)) (LinearMap.ker φ) := by
  rw [Submodule.disjoint_def]
  intro x hxU hxK
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hxU
  have hc0 (i : Fin k) : c i = 0 := by
    simpa [map_sum, hφv, Pi.single_apply] using congrFun (LinearMap.mem_ker.1 hxK) i
  simp [hc0]

private noncomputable def kerEquivOfSection {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker φ :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  kerEquivOfSurj φ (surjective_of_section φ v hφv)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

/-- Direct-sum splitting `𝔽₂ᵏ × 𝔽₂^(n - k) ≃ₗ 𝔽₂ⁿ` separating the section `v` from `ker φ`. -/
noncomputable def kerSplitEquiv {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1) :
    ((Fin k → ZMod 2) × (Fin (n - k) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  directSumSplitEquiv v (LinearMap.ker φ)
    (kerEquivOfSection φ v hφv) (linearIndependent_of_section φ v hφv)
    (disjoint_span_ker_of_section φ v hφv)

private theorem map_kerSplitEquiv {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1)
    (p : (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2)) :
    φ (kerSplitEquiv φ v hφv p) = p.fst := by
  ext j
  simp [kerSplitEquiv, directSumSplitEquiv_apply, map_sum, hφv,
    LinearMap.mem_ker.mp (kerEquivOfSection φ v hφv p.snd).property, Pi.single_apply]

theorem kerSplitEquiv_symm_fst {n k : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin k → Fin n → ZMod 2) (hφv : ∀ i : Fin k, φ (v i) = Pi.single i 1)
    (x : Fin n → ZMod 2) :
    ((kerSplitEquiv φ v hφv).symm x).fst = φ x := by
  rw [← map_kerSplitEquiv φ v hφv ((kerSplitEquiv φ v hφv).symm x),
    (kerSplitEquiv φ v hφv).apply_symm_apply]

/-- Linear map `w ↦ (B w v, B w u)` extracting the symplectic coordinates of `w` relative to a
hyperbolic pair `(u, v)`. -/
def sympPairMap {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u v : Fin n → ZMod 2) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun w i := if i = 0 then B w v else B w u
  map_add' _ _ := funext fun i => by
    simp only [Pi.add_apply]
    split_ifs <;> exact isAltSymBilin_add_left hB ..
  map_smul' _ _ := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> exact isAltSymBilin_smul_left hB ..

private def sympPairVec {n : ℕ} (u v : Fin n → ZMod 2) : Fin 2 → Fin n → ZMod 2 :=
  fun i => if i = 0 then u else v

private theorem sympPairMap_section {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) (i : Fin 2) :
    sympPairMap hB u v (sympPairVec u v i) = Pi.single i 1 := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [sympPairMap, sympPairVec, huv, hB.self_zero, hB.symm v u]

theorem two_le_of_sympPair {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) : 2 ≤ n :=
  le_of_section (sympPairMap hB u v) (sympPairVec u v) (sympPairMap_section hB huv)

/-- Coordinate equivalence `(Fin (n - 2) → ZMod 2) ≃ₗ ker (sympPairMap hB u v)` onto the
symplectic orthogonal complement of a hyperbolic pair `(u, v)`. -/
noncomputable def sympOrthoEquiv {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) :
    (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (sympPairMap hB u v) :=
  kerEquivOfSection (sympPairMap hB u v) (sympPairVec u v) (sympPairMap_section hB huv)

/-- Direct-sum splitting `𝔽₂² × 𝔽₂^(n - 2) ≃ₗ 𝔽₂ⁿ` separating the hyperbolic plane `⟨u, v⟩` from
its symplectic orthogonal complement. -/
noncomputable def sympSplitEquiv {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) :
    ((Fin 2 → ZMod 2) × (Fin (n - 2) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  kerSplitEquiv (sympPairMap hB u v) (sympPairVec u v) (sympPairMap_section hB huv)

theorem sympSplitEquiv_decomp {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) (x : Fin n → ZMod 2) :
    ((sympSplitEquiv hB huv).symm x).fst 0 • u + ((sympSplitEquiv hB huv).symm x).fst 1 • v +
      (sympOrthoEquiv hB huv ((sympSplitEquiv hB huv).symm x).snd).val = x := by
  have hK := (sympSplitEquiv hB huv).apply_symm_apply x
  change (∑ i : Fin 2, ((sympSplitEquiv hB huv).symm x).fst i • sympPairVec u v i) +
    (sympOrthoEquiv hB huv ((sympSplitEquiv hB huv).symm x).snd).val = x at hK
  rwa [Fin.sum_univ_two] at hK

theorem sympOrthoEquiv_orth {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v : Fin n → ZMod 2} (huv : B u v = 1) (z : Fin (n - 2) → ZMod 2) :
    B (sympOrthoEquiv hB huv z).val u = 0 ∧ B (sympOrthoEquiv hB huv z).val v = 0 := by
  have hker : sympPairMap hB u v (sympOrthoEquiv hB huv z).val = 0 :=
    LinearMap.mem_ker.mp (sympOrthoEquiv hB huv z).property
  exact ⟨congrFun hker 1, congrFun hker 0⟩

theorem mem_ker_sympPairMap_iff {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {u v w : Fin n → ZMod 2} :
    w ∈ LinearMap.ker (sympPairMap hB u v) ↔ B w u = 0 ∧ B w v = 0 :=
  ⟨fun h => ⟨congrFun h 1, congrFun h 0⟩,
    fun ⟨hu, hv⟩ => funext fun i => by fin_cases i <;> assumption⟩

end

end Cslib.BooleanAnalysis.DicksonBent
