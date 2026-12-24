/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Pure
public import Mathlib.LinearAlgebra.Matrix.Permutation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The Hill cipher

A block of `m` letters of a commutative ring `R` is a row vector `x : Fin m → R`, and the key is an
invertible `m × m` matrix `K`: the block `x` is enciphered as `x K` and deciphered as `y K⁻¹`
([StinsonPaterson2019], Cryptosystem 2.5, p. 32, over `ℤ₂₆` with `m ≥ 2`). Here `m` is any size;
with `m = 1` it multiplies each letter by a unit.

## Main definitions

* `hillPerm`: the map of blocks `x ↦ x K`.
* `affineHillPerm`: the Affine-Hill map `x ↦ x L + b` ([StinsonPaterson2019], Exercise 2.24,
  p. 55).
* `permKey`: the permutation matrix of `π` as a key.
* `hillKey`, `affineHillKey`: the keys the known-plaintext attacks compute.
* `hillScheme`: the Hill cipher on one block with a uniformly random key.

## Main results

* `isUnit_iff_coprime_det`: over `ZMod n`, a matrix is invertible exactly when its determinant is
  prime to `n` ([StinsonPaterson2019], p. 30).
* `card_hillKeys_lt`: over a finite ring with more than one element there are fewer than
  `(|R|^m)^m` keys, the count behind [StinsonPaterson2019], Exercise 3.19, p. 82.
* `hillPerm_permKey_apply`: the Permutation Cipher `x ↦ x ∘ π` is the Hill cipher with a
  permutation matrix ([StinsonPaterson2019], §2.1.6, pp. 33–34).
* `hillKey_eq`, `key_eq_of_vecMul`: the known-plaintext attack, `K = X⁻¹ Y` from `m` blocks whose
  matrix `X` is invertible ([StinsonPaterson2019], §2.2.4, pp. 48–49); `affineHillKey_eq`: the
  same for the Affine-Hill cipher from `m + 1` blocks ([StinsonPaterson2019], Exercise 2.24,
  pp. 55–56).
* `card_GL_two_zmod_twentySix`: there are `157248` keys of size 2 on 26 letters
  ([StinsonPaterson2019], Exercise 2.13, p. 53).
* `det_eq_one_or_neg_one_of_mul_self`, `card_involutory_GL_two_zmod_twentySix`: an involutory key
  on 26 letters has determinant `±1`, and there are `736` of size 2 ([StinsonPaterson2019],
  Exercise 2.14, p. 53).
* `isPure_hillPerm`: the Hill cipher is pure in the sense of [Shannon1949Secrecy], §7.
* `hillScheme_not_perfectlySecret`: on one block the Hill cipher is not perfectly secret, since
  the zero block is always enciphered as itself.

## References

* [D. R. Stinson, M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019],
  §2.1.5, §2.1.6, §2.2.4 and Exercises 2.13, 2.14, 2.24 and 3.19.
* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §7.
* [A. Sinkov, *Elementary Cryptanalysis*][Sinkov1966], pp. 125–126, 128 and 132.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF Matrix

universe u

section Ring

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The Hill cipher's map of blocks, `x ↦ x K`, as a permutation. -/
@[expose] def hillPerm (K : GL (Fin m) R) : Equiv.Perm (Fin m → R) where
  toFun x := x ᵥ* (K : Matrix (Fin m) (Fin m) R)
  invFun y := y ᵥ* (↑K⁻¹ : Matrix (Fin m) (Fin m) R)
  left_inv x := by simp [vecMul_vecMul]
  right_inv y := by simp [vecMul_vecMul]

@[simp] theorem hillPerm_apply (K : GL (Fin m) R) (x : Fin m → R) :
    hillPerm K x = x ᵥ* (K : Matrix (Fin m) (Fin m) R) := rfl

@[simp] theorem hillPerm_symm_apply (K : GL (Fin m) R) (y : Fin m → R) :
    (hillPerm K).symm y = y ᵥ* (↑K⁻¹ : Matrix (Fin m) (Fin m) R) := rfl

/-- Different keys give different Hill maps: row `i` of `K` is the image of the `i`-th unit
vector. -/
theorem hillPerm_injective : Function.Injective (hillPerm : GL (Fin m) R → _) := by
  intro K K' h
  ext i j
  simpa using congrFun (congrArg (fun e : Equiv.Perm (Fin m → R) => e (Pi.single i 1)) h) j

/-- **The Hill cipher is pure** in the sense of [Shannon1949Secrecy], §7: its maps form a group. -/
theorem isPure_hillPerm : IsPure (hillPerm : GL (Fin m) R → Equiv.Perm (Fin m → R)) :=
  isPure_of_closed (fun K₁ K₂ => ⟨K₂ * K₁, by ext x; simp [vecMul_vecMul]⟩)
    fun K => ⟨K⁻¹, Equiv.ext fun _ => rfl⟩

/-- The Affine-Hill map `x ↦ x L + b` ([StinsonPaterson2019], Exercise 2.24, p. 55). -/
@[expose] def affineHillPerm (k : GL (Fin m) R × (Fin m → R)) : Equiv.Perm (Fin m → R) :=
  (hillPerm k.1).trans (Equiv.addRight k.2)

@[simp] theorem affineHillPerm_apply (k : GL (Fin m) R × (Fin m → R)) (x : Fin m → R) :
    affineHillPerm k x = x ᵥ* (k.1 : Matrix (Fin m) (Fin m) R) + k.2 := rfl

/-- **Fewer keys than `m`-tuples of blocks**: over a finite ring with more than one element there
are fewer than `(|R|^m)^m` invertible `m × m` matrices, since the zero matrix is not one. This
is the count behind the bound `m / R_L` on the unicity distance that [StinsonPaterson2019],
Exercise 3.19, p. 82, asks for. -/
theorem card_hillKeys_lt [Fintype R] [DecidableEq R] [Nontrivial R] (hm : 0 < m) :
    Fintype.card (GL (Fin m) R) < Fintype.card (Fin m → R) ^ m := by
  have h0 : (0 : Matrix (Fin m) (Fin m) R) ∉ Set.range (Units.val : GL (Fin m) R → _) := by
    rintro ⟨u, hu⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact not_isUnit_zero (hu ▸ u.isUnit)
  calc Fintype.card (GL (Fin m) R)
      < Fintype.card (Matrix (Fin m) (Fin m) R) :=
        Fintype.card_lt_of_injective_of_notMem _ Units.val_injective h0
    _ = Fintype.card (Fin m → R) ^ m := by
        change Fintype.card (Fin m → Fin m → R) = _
        rw [Fintype.card_fun, Fintype.card_fin]

/-! ### The Permutation Cipher as a Hill cipher -/

/-- The Permutation Cipher `x ↦ x ∘ π` is multiplication by a permutation matrix, the matrix
`K_π` with `1` at `(π j, j)` ([StinsonPaterson2019], p. 33). -/
theorem vecMul_permMatrix_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (x : ι → R) : x ᵥ* (π⁻¹.permMatrix R) = x ∘ π := by
  rw [vecMul_permMatrix]
  rfl

/-- The permutation matrix `K_π` as a Hill key. -/
@[expose] def permKey (π : Equiv.Perm (Fin m)) : GL (Fin m) R where
  val := π⁻¹.permMatrix R
  inv := π.permMatrix R
  val_inv := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- **The Permutation Cipher is a Hill cipher** ([StinsonPaterson2019], §2.1.6, pp. 33–34): the
Hill map of the key `K_π` sends `x` to `x ∘ π`. -/
theorem hillPerm_permKey_apply (π : Equiv.Perm (Fin m)) (x : Fin m → R) :
    hillPerm (permKey π) x = x ∘ π :=
  vecMul_permMatrix_symm π x

/-! ### The known-plaintext attack -/

/-- The cipher blocks of `m` plaintext blocks under `K`, as rows, are the rows of `X K`. -/
private theorem of_eq_mul_of_vecMul {X Y : Fin m → Fin m → R} {K : Matrix (Fin m) (Fin m) R}
    (h : ∀ j, Y j = X j ᵥ* K) : Matrix.of Y = Matrix.of X * K := by
  ext i j
  rw [Matrix.of_apply, h i, mul_apply_eq_vecMul]
  rfl

/-- The key the known-plaintext attack computes from `m` plaintext blocks `X` and their cipher
blocks `Y`: `X⁻¹ Y`. -/
@[expose] noncomputable def hillKey (X Y : Fin m → Fin m → R) : Matrix (Fin m) (Fin m) R :=
  (Matrix.of X)⁻¹ * Matrix.of Y

/-- **The known-plaintext attack** ([StinsonPaterson2019], §2.2.4, pp. 48–49): if the plaintext
blocks `X` form an invertible matrix and `Y j = X j K` for each `j`, then `X⁻¹ Y = K`. Sinkov
[Sinkov, §4.5, p. 132][Sinkov1966] observes for `m = 2` that two plain-cipher pairs give four
congruences which might determine the key. -/
theorem hillKey_eq {X Y : Fin m → Fin m → R} {K : Matrix (Fin m) (Fin m) R}
    (hX : IsUnit (Matrix.of X).det) (h : ∀ j, Y j = X j ᵥ* K) : hillKey X Y = K := by
  rw [hillKey, of_eq_mul_of_vecMul h, ← Matrix.mul_assoc, nonsing_inv_mul _ hX, Matrix.one_mul]

/-- Two keys that encipher the rows of an invertible matrix alike are equal: `m` such blocks of
known plaintext fix the key. -/
theorem key_eq_of_vecMul {X : Fin m → Fin m → R} {K K' : Matrix (Fin m) (Fin m) R}
    (hX : IsUnit (Matrix.of X).det) (h : ∀ j, X j ᵥ* K = X j ᵥ* K') : K = K' := by
  rw [← hillKey_eq (Y := fun j => X j ᵥ* K) hX fun _ => rfl,
    hillKey_eq hX fun j => h j]

/-! ### The Affine-Hill cipher -/

/-- The key the attack on the Affine-Hill cipher computes from a block `x₀` with cipher block
`y₀` and `m` more blocks `X` with cipher blocks `Y`: `L` from the differences, then
`b = y₀ − x₀ L`. -/
@[expose] noncomputable def affineHillKey (x₀ y₀ : Fin m → R) (X Y : Fin m → Fin m → R) :
    Matrix (Fin m) (Fin m) R × (Fin m → R) :=
  let L := hillKey (fun j => X j - x₀) (fun j => Y j - y₀)
  (L, y₀ - x₀ ᵥ* L)

/-- **The known-plaintext attack on the Affine-Hill cipher** ([StinsonPaterson2019],
Exercise 2.24, pp. 55–56, which asks for it with `m = 3`): if `y₀ = x₀ L + b`, `Y j = X j L + b`
for each `j`, and the differences `X j − x₀` form an invertible matrix, then `affineHillKey` gives
`(L, b)`. -/
theorem affineHillKey_eq {x₀ y₀ : Fin m → R} {X Y : Fin m → Fin m → R}
    {L : Matrix (Fin m) (Fin m) R} {b : Fin m → R}
    (hX : IsUnit (Matrix.of fun j => X j - x₀).det) (h₀ : y₀ = x₀ ᵥ* L + b)
    (h : ∀ j, Y j = X j ᵥ* L + b) : affineHillKey x₀ y₀ X Y = (L, b) := by
  have hL : hillKey (fun j => X j - x₀) (fun j => Y j - y₀) = L :=
    hillKey_eq hX fun j => by rw [h j, h₀, sub_vecMul]; abel
  simp only [affineHillKey, hL]
  rw [h₀, add_sub_cancel_left]

end Ring

/-! ### Keys on 26 letters -/

/-- Over `ZMod n`, a square matrix is invertible exactly when its determinant is prime to `n`
([StinsonPaterson2019], p. 30). Sinkov [Sinkov, pp. 125–126][Sinkov1966] states the `2 × 2` case
on 26 letters, the determinant odd and not divisible by 13, and proves sufficiency. -/
theorem isUnit_iff_coprime_det {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    (K : Matrix ι ι (ZMod n)) : IsUnit K ↔ K.det.val.Coprime n := by
  rw [isUnit_iff_isUnit_det, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- `GL₂(ℤ₂₆) ≅ GL₂(ℤ₂) × GL₂(ℤ₁₃)`, by the Chinese remainder theorem. -/
private noncomputable def glTwentySixEquiv :
    GL (Fin 2) (ZMod 26) ≃* GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 13) :=
  (Units.mapEquiv (RingEquiv.mapMatrix
    (ZMod.chineseRemainder (m := 2) (n := 13) (by decide))).toMulEquiv).trans
    (GeneralLinearGroup.prodEquiv (Fin 2) (ZMod 2) (ZMod 13))

/-- **The number of `2 × 2` Hill keys on 26 letters** ([StinsonPaterson2019], Exercise 2.13, p. 53):
`|GL₂(ℤ₂₆)| = |GL₂(ℤ₂)| · |GL₂(ℤ₁₃)| = 6 · 26208 = 157248`, by the Chinese remainder theorem and
the count of invertible matrices over a finite field. -/
theorem card_GL_two_zmod_twentySix : Nat.card (GL (Fin 2) (ZMod 26)) = 157248 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_congr glTwentySixEquiv.toEquiv, Nat.card_prod, card_GL_field 2 (𝔽 := ZMod 2),
    card_GL_field 2 (𝔽 := ZMod 13)]
  simp [Fin.prod_univ_two, ZMod.card]

/-! ### Involutory keys -/

/-- **An involutory Hill key on 26 letters has determinant `±1`** ([StinsonPaterson2019],
Exercise 2.14(a), p. 53): `det A ^ 2 = 1`, and `1` and `-1` are the only square roots of `1`
in `ℤ₂₆`. Sinkov [Sinkov, p. 128][Sinkov1966] gives the same argument and notes that the condition
is not sufficient. -/
theorem det_eq_one_or_neg_one_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι (ZMod 26)} (h : A * A = 1) : A.det = 1 ∨ A.det = -1 := by
  have hd := congrArg Matrix.det h
  rw [det_mul, det_one] at hd
  revert hd
  generalize A.det = x
  revert x
  decide

/-- A multiplicative equivalence matches the elements whose square is `1`. -/
private theorem card_mul_self_congr {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) :
    Nat.card {g : G // g * g = 1} = Nat.card {h : H // h * h = 1} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    rw [← map_eq_one_iff e e.injective, map_mul]; rfl)

/-- In a product, an element squares to `1` exactly when both of its parts do. -/
private theorem card_mul_self_prod {G H : Type*} [Monoid G] [Monoid H] :
    Nat.card {p : G × H // p * p = 1} =
      Nat.card {g : G // g * g = 1} * Nat.card {h : H // h * h = 1} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun p => by
    rw [Prod.ext_iff]; rfl).trans (Equiv.subtypeProdEquivProd))

/-- An invertible matrix that squares to `1` is a matrix that squares to `1`. -/
private def glMulSelfEquiv (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    {K : GL ι R // K * K = 1} ≃ {A : Matrix ι ι R // A * A = 1} where
  toFun K := ⟨K.val, by rw [← Units.val_mul, K.property, Units.val_one]⟩
  invFun A := ⟨⟨A.val, A.val, A.property, A.property⟩, Units.ext A.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl

/-- The entries of a `2 × 2` matrix that squares to `1`. -/
private def MulSelfTwo {R : Type*} [CommRing R] (x : (R × R) × (R × R)) : Prop :=
  (x.1.1 * x.1.1 + x.1.2 * x.2.1 = 1 ∧ x.1.1 * x.1.2 + x.1.2 * x.2.2 = 0) ∧
    (x.2.1 * x.1.1 + x.2.2 * x.2.1 = 0 ∧ x.2.1 * x.1.2 + x.2.2 * x.2.2 = 1)

private instance {R : Type*} [CommRing R] [DecidableEq R] (x : (R × R) × (R × R)) :
    Decidable (MulSelfTwo x) := by
  unfold MulSelfTwo; infer_instance

/-- `2 × 2` matrices that square to `1`, as their four entries. -/
private theorem card_mul_self_two (R : Type*) [CommRing R] :
    Nat.card {A : Matrix (Fin 2) (Fin 2) R // A * A = 1} =
      Nat.card {x : (R × R) × (R × R) // MulSelfTwo x} := by
  refine Nat.card_congr ((Matrix.of.symm.trans ((piFinTwoEquiv fun _ => Fin 2 → R).trans
    ((piFinTwoEquiv fun _ => R).prodCongr (piFinTwoEquiv fun _ => R)))).subtypeEquiv
    fun A => ?_)
  rw [← Matrix.ext_iff]
  simp [MulSelfTwo, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- **The number of involutory `2 × 2` Hill keys on 26 letters**, the count [StinsonPaterson2019],
Exercise 2.14(b) (p. 53), asks for: `736 = 4 · 184`. Over `ℤ₂` the four are the identity and the
three matrices of order 2 in `GL₂(ℤ₂) ≅ S₃`; over `ℤ₁₃` they are `±1` and the `182` matrices of
trace `0` and determinant `-1`. Counted through `ℤ₂₆ ≅ ℤ₂ × ℤ₁₃`, and decided over each. -/
theorem card_involutory_GL_two_zmod_twentySix :
    Nat.card {K : GL (Fin 2) (ZMod 26) // K * K = 1} = 736 := by
  rw [card_mul_self_congr glTwentySixEquiv, card_mul_self_prod,
    Nat.card_congr (glMulSelfEquiv _ _), Nat.card_congr (glMulSelfEquiv _ _),
    card_mul_self_two, card_mul_self_two, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

/-! ### The Hill cipher as an encryption scheme -/

section Scheme

variable (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (m : ℕ)

/-- The Hill cipher on one block of `m` letters of a finite ring, with a uniformly random key. -/
@[expose] noncomputable def hillScheme : EncScheme (Fin m → R) (GL (Fin m) R) (Fin m → R) :=
  .ofEquiv (uniformOfFintype _) hillPerm

/-- **On one block the Hill cipher is not perfectly secret**, for blocks of at least one letter
over a ring with more than one element: the zero block is always enciphered as itself, and a unit
vector never is. In the terms of [Shannon1949Secrecy], Theorem 3, the zero block is a residue class
of its own. -/
theorem hillScheme_not_perfectlySecret [Nontrivial R] (hm : 0 < m) :
    ¬(hillScheme R m).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro h
  have h0 : (0 : Fin m → R) ∈ ((hillScheme R m).ciphertextDist 0).support := by
    rw [hillScheme, EncScheme.ciphertextDist_ofEquiv, PMF.mem_support_map_iff]
    exact ⟨1, mem_support_uniformOfFintype _, by simp⟩
  rw [h 0 (Pi.single ⟨0, hm⟩ 1), hillScheme, EncScheme.ciphertextDist_ofEquiv,
    PMF.mem_support_map_iff] at h0
  obtain ⟨K, -, hK⟩ := h0
  have := congrFun ((hillPerm K).injective (hK.trans (by simp : hillPerm K 0 = 0).symm)) ⟨0, hm⟩
  simp at this

end Scheme

end Cslib.Crypto.Protocols.PerfectSecrecy
