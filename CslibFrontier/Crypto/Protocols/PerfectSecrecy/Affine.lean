/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Pure
public import Mathlib.Data.Nat.Totient
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
import CslibFrontier.Probability.Uniform

/-!
# The affine cipher

The affine substitution `x ↦ a x + b` on a ring, with `a` a unit ([StinsonPaterson2019],
Cryptosystem 2.3, p. 25, over `ℤ₂₆`). Deciphering is `y ↦ a⁻¹ (y − b)`.

## Main definitions

* `affine`: the affine substitution by the key `(a, b)`.
* `affineScheme`: the affine cipher on one letter with a uniformly random key.

## Main results

* `bijective_mul_left_iff_coprime`: on `ZMod n`, `x ↦ a x` is a bijection exactly when `a` is
  prime to `n` ([StinsonPaterson2019], Theorem 2.1, p. 23).
* `card_affineKeys`: over `ZMod n` there are `n φ(n)` keys ([StinsonPaterson2019], p. 23).
* `affine_involutive_iff`, `card_involutive_affine_fifteen`: the keys whose substitution is its own
  inverse, and their number `24` over `ℤ₁₅` ([StinsonPaterson2019], Exercise 2.11(a)–(b), p. 52).
* `affineSolve_eq`, `affine_key_eq_of_two`: two plaintext letters whose difference is a unit, with
  their cipher letters, give the key. This is the solving step of the frequency attack of
  [StinsonPaterson2019], §2.2.1, Example 2.10, pp. 41–42, which guesses the two pairs from letter
  frequencies. `affine_not_determined`: without the unit condition they need not.
* `isPure_affine`, `card_messageGroup_affine`: the affine substitutions are a pure cipher in the
  sense of [Shannon1949Secrecy], §7, whose group over `ZMod n` has `n φ(n)` elements.
* `affineScheme_ciphertextIndist`, `affineScheme_perfectlySecret`: on one letter of a finite ring,
  the affine cipher with a uniform key is perfectly secret ([StinsonPaterson2019], Exercise 3.5(a),
  p. 80, over `ℤ₂₆`).
* `affineScheme_marginalCiphertextDist`: whatever the prior, the ciphertext is uniform.
* `affineScheme_keyEquivocation`, `affineScheme_residualKeyEquivocation`: for every prior,
  `H(K | C) = log₂ |Rˣ| + H(M)` and `H(K | M, C) = log₂ |Rˣ|`. Over `ZMod n` with uniform
  messages these are `log₂ (n φ(n))` and `log₂ φ(n)`
  (`affineScheme_keyEquivocation_zmod_uniform`, `affineScheme_residualKeyEquivocation_zmod`),
  [StinsonPaterson2019], Exercise 3.16, p. 82: `log₂ 312` and `log₂ 12` over `ℤ₂₆`.

## References

* [D. R. Stinson, M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  §2.1.3, §2.2.1 and Exercises 2.11, 3.5 and 3.16.
* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §7.
* [A. Sinkov, *Elementary Cryptanalysis*][Sinkov1966], pp. 23–25 and 37.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

universe u

section Ring

variable {R : Type*} [Ring R]

/-- The affine substitution `x ↦ a x + b`. -/
@[expose] def affine (a : Rˣ) (b : R) : Equiv.Perm R where
  toFun x := a * x + b
  invFun y := ↑a⁻¹ * (y - b)
  left_inv x := by simp
  right_inv y := by simp

@[simp] theorem affine_apply (a : Rˣ) (b x : R) : affine a b x = a * x + b := rfl

@[simp] theorem affine_symm_apply (a : Rˣ) (b y : R) : (affine a b).symm y = ↑a⁻¹ * (y - b) :=
  rfl

/-- The affine substitution by `(a, b)` and then by `(a', b')` is the one by
`(a' a, a' b + b')`. -/
theorem affine_trans (a a' : Rˣ) (b b' : R) :
    (affine a b).trans (affine a' b') = affine (a' * a) (a' * b + b') := by
  ext x; simp [mul_add, mul_assoc, add_assoc]

/-- Different keys give different affine substitutions. -/
theorem affine_injective : Function.Injective fun k : Rˣ × R => affine k.1 k.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h0 := congrArg (fun e : Equiv.Perm R => e 0) h
  have h1 := congrArg (fun e : Equiv.Perm R => e 1) h
  simp only [affine_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  simp only [add_left_inj, Units.val_inj] at h1
  rw [h1]

/-- **Involutory keys** ([StinsonPaterson2019], Exercise 2.11(a), p. 52): the affine substitution
by `(a, b)` is its own inverse exactly when `a a = 1` and `a b + b = 0`. -/
theorem affine_involutive_iff (a : Rˣ) (b : R) :
    Function.Involutive (affine a b) ↔ a * a = 1 ∧ (a : R) * b + b = 0 := by
  have key : Function.Involutive (affine a b) ↔ affine (a * a) (a * b + b) = affine 1 0 := by
    rw [← affine_trans]
    constructor
    · intro h; ext x; simp only [Equiv.trans_apply, h x]; simp
    · intro h x
      have := congrArg (fun e : Equiv.Perm R => e x) h
      simpa using this
  rw [key]
  exact ⟨fun h => Prod.ext_iff.1 (affine_injective (a₁ := (_, _)) (a₂ := (1, 0)) h),
    fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

/-- **The affine substitutions are a pure cipher** in the sense of [Shannon1949Secrecy], §7: they
form a group. -/
theorem isPure_affine : IsPure fun k : Rˣ × R => affine k.1 k.2 :=
  isPure_of_closed (fun i j => ⟨(i.1 * j.1, i.1 * j.2 + i.2), by
      rw [Equiv.Perm.mul_def, affine_trans]⟩)
    fun i => ⟨(i.1⁻¹, -(↑i.1⁻¹ * i.2)), by
      ext x; simp [Equiv.Perm.inv_def, sub_eq_add_neg, mul_add]⟩

/-! ### The known-plaintext attack -/

/-- The key computed from two known pairs `(x₁, y₁)` and `(x₂, y₂)`, given the difference
`d = x₁ − x₂` as a unit: `a = (y₁ − y₂) d⁻¹` and `b = y₁ − a x₁`. -/
@[expose] def affineSolve (x₁ y₁ y₂ : R) (d : Rˣ) : R × R :=
  ((y₁ - y₂) * ↑d⁻¹, y₁ - (y₁ - y₂) * ↑d⁻¹ * x₁)

/-- **Solving for the key from two pairs**, the step of the frequency attack of
[StinsonPaterson2019], §2.2.1, Example 2.10, pp. 41–42: if the affine substitution by `(a, b)` takes
`x₁` to `y₁` and `x₂` to `y₂`, and `d = x₁ − x₂` is a unit, then `affineSolve` gives `(a, b)`. -/
theorem affineSolve_eq {a : Rˣ} {b x₁ x₂ y₁ y₂ : R} {d : Rˣ} (hd : (d : R) = x₁ - x₂)
    (h₁ : affine a b x₁ = y₁) (h₂ : affine a b x₂ = y₂) :
    affineSolve x₁ y₁ y₂ d = ((a : R), b) := by
  subst h₁ h₂
  have ha : (affine a b x₁ - affine a b x₂) * ↑d⁻¹ = a := by
    rw [affine_apply, affine_apply, add_sub_add_right_eq_sub, ← mul_sub, ← hd,
      Units.mul_inv_cancel_right]
  rw [affineSolve, ha, affine_apply, add_sub_cancel_left]

/-- Two affine keys that agree on two letters whose difference is a unit are equal. Sinkov
[Sinkov, p. 37][Sinkov1966] notes that two correct plain-cipher equivalents usually suffice. -/
theorem affine_key_eq_of_two {a a' : Rˣ} {b b' x₁ x₂ : R} (hd : IsUnit (x₁ - x₂))
    (h₁ : affine a b x₁ = affine a' b' x₁) (h₂ : affine a b x₂ = affine a' b' x₂) :
    a = a' ∧ b = b' := by
  have e := (affineSolve_eq hd.unit_spec h₁ h₂).symm.trans (affineSolve_eq hd.unit_spec rfl rfl)
  exact ⟨Units.val_inj.1 (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩

end Ring

/-- The unit condition is needed: on `ZMod 26`, the keys `(1, 0)` and `(3, 0)` agree on `0` and
`13`, whose difference `13` is not a unit. -/
theorem affine_not_determined :
    ∃ a a' : (ZMod 26)ˣ, a ≠ a' ∧ affine a 0 0 = affine a' 0 0 ∧ affine a 0 13 = affine a' 0 13 :=
  ⟨1, ⟨3, 9, by decide, by decide⟩, by decide, by decide, by decide⟩

/-! ### Over `ZMod n` -/

/-- **[StinsonPaterson2019], Theorem 2.1**: on `ZMod n`, the congruence `a x = y` has a unique
solution for every `y` exactly when `a` is prime to `n`. Sinkov [Sinkov, pp. 23–25][Sinkov1966]
proves that the residues of `a, 2a, …, na` are distinct when `a` is prime to `n`, and argues the
converse for `n = 26`. -/
theorem bijective_mul_left_iff_coprime {n : ℕ} [NeZero n] (a : ZMod n) :
    Function.Bijective (a * ·) ↔ a.val.Coprime n := by
  rw [← IsUnit.isUnit_iff_mulLeft_bijective, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- The affine cipher over `ZMod n` has `n φ(n)` keys ([StinsonPaterson2019], p. 23). -/
theorem card_affineKeys (n : ℕ) [NeZero n] :
    Fintype.card ((ZMod n)ˣ × ZMod n) = n * n.totient := by
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card, mul_comm]

/-- **The affine cipher's message group**, the group of [Shannon1949Secrecy], Theorem 1, p. 674,
formed by enciphering with one key and deciphering with another: over `ZMod n` it has `n φ(n)`
elements. -/
theorem card_messageGroup_affine (n : ℕ) [NeZero n] :
    Nat.card (messageGroup (isPure_affine (R := ZMod n))) = n * n.totient := by
  rw [card_messageGroup, Nat.card_range_of_injective affine_injective, Nat.card_eq_fintype_card,
    card_affineKeys]

/-- **The involutory keys over `ℤ₁₅`** ([StinsonPaterson2019], Exercise 2.11(b), p. 52): there are
`24` of them, agreeing with the count `n + p + q + 1` of part (c) at `n = 15`. -/
theorem card_involutive_affine_fifteen :
    Nat.card {k : (ZMod 15)ˣ × ZMod 15 // Function.Involutive (affine k.1 k.2)} = 24 := by
  have e : {k : (ZMod 15)ˣ × ZMod 15 // Function.Involutive (affine k.1 k.2)} ≃
      {k : (ZMod 15)ˣ × ZMod 15 // k.1 * k.1 = 1 ∧ (k.1 : ZMod 15) * k.2 + k.2 = 0} :=
    Equiv.subtypeEquivRight fun k => affine_involutive_iff k.1 k.2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-! ### The affine cipher as an encryption scheme -/

section Scheme

variable (R : Type u) [Ring R] [Fintype R] [DecidableEq R]

/-- The affine cipher on one letter of a finite ring, with a uniformly random key `(a, b)`. -/
@[expose] noncomputable def affineScheme : EncScheme R (Rˣ × R) R :=
  .ofEquiv (uniformOfFintype _) fun k => affine k.1 k.2

/-- **On one letter the affine cipher is perfectly secret**: every letter is the image of every
other under a shift, which is in the cipher's message group, so all letters have the same
ciphertext law (`EncScheme.ciphertextDist_ofEquiv_eq_of_mem_orbit`). -/
theorem affineScheme_ciphertextIndist : (affineScheme R).CiphertextIndist := fun m m' => by
  refine EncScheme.ciphertextDist_ofEquiv_eq_of_mem_orbit isPure_affine affine_injective
    ⟨⟨encDec (fun k : Rˣ × R => affine k.1 k.2) (1, m - m') (1, 0),
      encDec_mem_messageGroup _ _ _⟩, ?_⟩
  change encDec (fun k : Rˣ × R => affine k.1 k.2) (1, m - m') (1, 0) m' = m
  simp [encDec_apply]

/-- **The affine cipher on one letter is perfectly secret** with a uniformly random key
([StinsonPaterson2019], Exercise 3.5(a), p. 80, over `ℤ₂₆`, with each of the 312 keys equally
likely). -/
theorem affineScheme_perfectlySecret : (affineScheme R).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).2 (affineScheme_ciphertextIndist R)

end Scheme

/-! ### The affine cipher's equivocations -/

section Equivocation

variable (R : Type u) [Ring R] [Fintype R] [DecidableEq R]

/-- **The affine cipher's ciphertext is uniform** for every prior: the cryptogram of `0` is the
key's second half, and every message has the same cryptogram law
(`affineScheme_ciphertextIndist`). -/
theorem affineScheme_marginalCiphertextDist (msgDist : PMF R) :
    (affineScheme R).marginalCiphertextDist msgDist = uniformOfFintype R := by
  have h0 : (affineScheme R).ciphertextDist 0 = uniformOfFintype R := by
    rw [affineScheme, EncScheme.ciphertextDist_ofEquiv]
    simp only [affine_apply, mul_zero, zero_add]
    exact uniformOfFintype_map_of_shift (f := fun k : Rˣ × R => k.2) fun c =>
      ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.addRight c), fun _ => rfl⟩
  rw [← h0]
  change msgDist.bind (affineScheme R).ciphertextDist = _
  rw [show (affineScheme R).ciphertextDist = fun _ => (affineScheme R).ciphertextDist 0 from
    funext fun m => affineScheme_ciphertextIndist R m 0, PMF.bind_const]

/-- **The affine cipher's key equivocation**: `H(K | C) = log₂ |Rˣ| + H(M)` for every prior. -/
theorem affineScheme_keyEquivocation (msgDist : PMF R) :
    conditionalEntropy ((affineScheme R).jointKeyCiphertextDist msgDist) =
      Real.logb 2 (Fintype.card Rˣ) + entropy msgDist := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hU : (0 : ℝ) < Fintype.card Rˣ := by exact_mod_cast Fintype.card_pos
  rw [affineScheme, EncScheme.ofEquiv, EncScheme.keyEquivocation_ofPure, ← EncScheme.ofEquiv,
    ← affineScheme, affineScheme_marginalCiphertextDist, entropy_uniform, entropy_uniform,
    Fintype.card_prod, Nat.cast_mul, Real.logb_mul hU.ne' hR.ne']
  ring

/-- **What a known plaintext leaves of the affine key**: `H(K | M, C) = log₂ |Rˣ|` for every
prior, the multiplier being free once `b = y - a x` is fixed. -/
theorem affineScheme_residualKeyEquivocation (msgDist : PMF R) :
    conditionalEntropy (((affineScheme R).jointKeyCiphertextDist msgDist).map
      fun z => (((affineScheme R).dec z.2 z.1, z.1), z.2)) = Real.logb 2 (Fintype.card Rˣ) := by
  have h := (affineScheme R).keyEquivocation_eq_add msgDist
  rw [affineScheme_keyEquivocation, EncScheme.msgEquivocation_of_perfectlySecret _ _
    (affineScheme_perfectlySecret R)] at h
  linarith

/-- **The affine cipher over `ℤₙ` with uniform messages**: `H(K | C) = log₂ (n φ(n))`
([StinsonPaterson2019], Exercise 3.16, p. 82; `log₂ 312` over `ℤ₂₆`). -/
theorem affineScheme_keyEquivocation_zmod_uniform (n : ℕ) [NeZero n] :
    conditionalEntropy ((affineScheme (ZMod n)).jointKeyCiphertextDist
      (uniformOfFintype (ZMod n))) = Real.logb 2 (n * n.totient) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.2 hn
  rw [affineScheme_keyEquivocation, entropy_uniform, ZMod.card_units_eq_totient, ZMod.card,
    Real.logb_mul hn'.ne' ht.ne']
  ring

/-- **The affine cipher over `ℤₙ`**: `H(K | M, C) = log₂ φ(n)` for every prior
([StinsonPaterson2019], Exercise 3.16, p. 82, with uniform messages; `log₂ 12` over `ℤ₂₆`). -/
theorem affineScheme_residualKeyEquivocation_zmod (n : ℕ) [NeZero n] (msgDist : PMF (ZMod n)) :
    conditionalEntropy (((affineScheme (ZMod n)).jointKeyCiphertextDist msgDist).map
      fun z => (((affineScheme (ZMod n)).dec z.2 z.1, z.1), z.2)) =
        Real.logb 2 n.totient := by
  rw [affineScheme_residualKeyEquivocation, ZMod.card_units_eq_totient]

end Equivocation

end Cslib.Crypto.Protocols.PerfectSecrecy
