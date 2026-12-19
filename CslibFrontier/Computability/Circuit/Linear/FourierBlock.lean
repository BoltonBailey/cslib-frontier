/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite abelian Fourier blocks

A block records the splitting-field hypothesis (`Cslib.Circuits.Admissible`), an enumeration of a
finite abelian group and its character group, and a forward or normalized inverse transform
direction. Independent blocks combine into one block-diagonal batch matrix
(`Cslib.Circuits.batchMatrix`). For a cyclic group `ZMod n`, enumerating the characters by powers
of a primitive root recovers the positive-sign DFT matrix (`Cslib.Circuits.dftMatrix`).

Adapted from `Transform`, `Cyclic`, and `Batched` of the Lean release accompanying
[OpenAI2026FiniteFourier], Theorem 1.1.

## Main definitions

* `Cslib.Circuits.Character`: multiplicative characters of an additive commutative group.
* `Cslib.Circuits.fourierMatrix`, `Cslib.Circuits.inverseFourierMatrix`: forward and normalized
  inverse finite abelian Fourier matrices.
* `Cslib.Circuits.Admissible`: invertibility of the group order and presence of a primitive root of
  the group exponent.
* `Cslib.Circuits.cyclicCharacterEquiv`, `Cslib.Circuits.dftMatrix`: cyclic character enumeration
  and positive-sign DFT matrix.
* `Cslib.Circuits.FourierBlock`, `Cslib.Circuits.FourierBlock.matrix`,
  `Cslib.Circuits.batchMatrix`: a single Fourier transform block and a batch direct sum.

## Main results

* `Cslib.Circuits.card_character`: under `Admissible`, the character group has the same cardinality
  as the group.
* `Cslib.Circuits.fourierMatrix_mul_inverseFourierMatrix`,
  `Cslib.Circuits.inverseFourierMatrix_mul_fourierMatrix`: orthogonality and Fourier inversion.
* `Cslib.Circuits.FourierBlock.det_ne_zero`, `Cslib.Circuits.FourierBlock.entry_ne_zero`,
  `Cslib.Circuits.batchMatrix_det_ne_zero`: non-singularity and dense entries of Fourier blocks.
* `Cslib.Circuits.exists_symmetric_characterEquiv`: symmetric duality pairing on every admissible
  finite abelian group.
* `Cslib.Circuits.fourierMatrix_prod_reindex`: Kronecker product factorization on product groups.
* `Cslib.Circuits.dftMatrix_mul_factorization`: Cooley–Tukey factorization of `dftMatrix (a * b) ζ`.
* `Cslib.Circuits.circulant_eq_inverseDft_mul_diagonal_mul_dft`: diagonalization of circulant
  matrices by the cyclic DFT.
* `Cslib.Circuits.admissible_zmod`: a primitive `n`-th root yields `Admissible (ZMod n) K`.
* `Cslib.Circuits.reindex_fourierMatrix_zmod`: in cyclic frequency order, `fourierMatrix` equals
  `dftMatrix`.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits

universe u v

noncomputable section

open scoped Matrix Kronecker

section Characters

/-- A multiplicative character of a group written additively. -/
abbrev Character (G K : Type*) [AddCommGroup G] [Field K] := Multiplicative G →* Kˣ

variable (G K : Type*) [AddCommGroup G] [Field K]

/-- Fourier matrix in the positive-character convention. -/
@[expose] def fourierMatrix : Matrix (Character G K) G K :=
  Matrix.of fun χ g => (χ (Multiplicative.ofAdd g) : K)

variable [Fintype G]

/-- The order is invertible and the field contains a primitive root of the group exponent. -/
@[expose] def Admissible : Prop :=
  (Fintype.card G : K) ≠ 0 ∧ ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G)

noncomputable instance characterFintype : Fintype (Character G K) := Fintype.ofFinite _

/-- The inverse Fourier matrix has negative-character entries scaled by `1/|G|`. -/
@[expose] def inverseFourierMatrix : Matrix G (Character G K) K :=
  Matrix.of fun g χ => (Fintype.card G : K)⁻¹ * (χ (Multiplicative.ofAdd (-g)) : K)

/-- Under the splitting hypothesis the character group has the same order as the group. -/
theorem card_character (h : Admissible G K) : Fintype.card (Character G K) = Fintype.card G := by
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K

/-- Character orthogonality over any field: the sum of `χ(g) ψ(-g)` over `G` is `|G|` when
`χ = ψ` and `0` otherwise. -/
theorem character_orthogonality {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]
    (χ ψ : Character G K) [Decidable (χ = ψ)] :
    ∑ g : G, (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) =
      if χ = ψ then (Fintype.card G : K) else 0 := by
  classical
  let f : Multiplicative G →* K := (Units.coeHom K).comp (χ / ψ)
  have hsum := sum_hom_units f
  have heval (g : G) : f (Multiplicative.ofAdd g) =
      (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) := by
    change (↑(χ (Multiplicative.ofAdd g) / ψ (Multiplicative.ofAdd g)) : K) =
      _ * ↑(ψ (Multiplicative.ofAdd g)⁻¹)
    simp [div_eq_mul_inv]
  have hequiv : f = 1 ↔ χ = ψ := by
    constructor
    · intro hf
      refine DFunLike.ext _ _ fun g => Units.ext ?_
      have hval := DFunLike.congr_fun hf g
      change (↑(χ g / ψ g) : K) = 1 at hval
      exact (div_eq_one_iff_eq (Units.ne_zero (ψ g))).mp (by simpa using hval)
    · rintro rfl; ext g; simp [f]
  convert hsum using 1
  · rw [← Multiplicative.ofAdd.sum_comp f]
    exact Finset.sum_congr rfl fun g _ => (heval g).symm
  · by_cases h : χ = ψ <;> simp [h, hequiv]

/-- The forward Fourier matrix and normalized inverse Fourier matrix are right inverses. -/
theorem fourierMatrix_mul_inverseFourierMatrix [DecidableEq (Character G K)]
    (hcard : (Fintype.card G : K) ≠ 0) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 := by
  ext χ ψ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [fourierMatrix, inverseFourierMatrix, Matrix.of_apply,
    mul_left_comm (↑(χ _) : K), ← Finset.mul_sum, character_orthogonality]
  split_ifs with heq
  · rw [inv_mul_cancel₀ hcard]
  · rw [mul_zero]

/-- The normalized inverse Fourier matrix and forward Fourier matrix are left inverses. -/
theorem inverseFourierMatrix_mul_fourierMatrix [DecidableEq G] (h : Admissible G K) :
    inverseFourierMatrix G K * fourierMatrix G K = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_character G K h))).mp
    (fourierMatrix_mul_inverseFourierMatrix G K h.1)

/-- An additive group isomorphism induces an equivalence of character groups. -/
@[expose] def characterEquivOfAddEquiv {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]
    (e : G ≃+ H) : Character H K ≃ Character G K where
  toFun χ := χ.comp e.toMultiplicative.toMonoidHom
  invFun ψ := ψ.comp e.symm.toMultiplicative.toMonoidHom
  left_inv χ := by ext x; simp
  right_inv ψ := by ext x; simp

/-- Additive group isomorphisms preserve `Admissible`. -/
theorem admissible_of_addEquiv {G H K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [Field K] (e : G ≃+ H) (h : Admissible G K) :
    Admissible H K := by
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_congr e.toEquiv]; exact h.1
  · have hexp : AddMonoid.exponent H = AddMonoid.exponent G :=
      (Monoid.exponent_eq_of_mulEquiv e.toMultiplicative).symm
    rw [hexp]; exact h.2

/-- Reindexing `fourierMatrix` along an additive group isomorphism recovers the other group's
Fourier matrix. -/
theorem fourierMatrix_addEquiv_reindex {G H K : Type*} [AddCommGroup G] [AddCommGroup H]
    [Field K] (e : G ≃+ H) :
    Matrix.reindex (characterEquivOfAddEquiv e) e.symm.toEquiv (fourierMatrix H K) =
      fourierMatrix G K := by
  ext χ g
  simp [fourierMatrix, characterEquivOfAddEquiv, Matrix.reindex_apply]

/-- Characters of a product group split into pairs of characters of the factors. -/
@[expose] def characterProdEquiv {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] :
    Character (G × H) K ≃ Character G K × Character H K where
  toFun χ :=
    (χ.comp (AddMonoidHom.inl G H).toMultiplicative,
      χ.comp (AddMonoidHom.inr G H).toMultiplicative)
  invFun p :=
    { toFun := fun x => p.1 (Multiplicative.ofAdd (Multiplicative.toAdd x).1) *
        p.2 (Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
        ac_rfl }
  left_inv χ := by
    refine DFunLike.ext _ _ fun x => ?_
    have hx : x = Multiplicative.ofAdd ((Multiplicative.toAdd x).1, (0 : H)) *
        Multiplicative.ofAdd ((0 : G), (Multiplicative.toAdd x).2) := by
      apply Multiplicative.toAdd.injective
      simp
    conv_rhs => rw [hx, map_mul]
    rfl
  right_inv p := by
    rcases p with ⟨χ, ψ⟩
    refine Prod.ext ?_ ?_ <;> refine DFunLike.ext _ _ fun x => by simp

/-- Under `characterProdEquiv`, the Fourier matrix of a product group is the Kronecker product
of the factor Fourier matrices. -/
theorem fourierMatrix_prod_reindex {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] :
    Matrix.reindex (characterProdEquiv (G := G) (H := H) (K := K)) (Equiv.refl (G × H))
      (fourierMatrix (G × H) K) = fourierMatrix G K ⊗ₖ fourierMatrix H K := by
  ext ⟨χ, ψ⟩ ⟨g, h⟩
  simp [fourierMatrix, characterProdEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- Factoring out `Admissible` on product groups. -/
theorem admissible_of_prod {G H K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [Field K] (h : Admissible (G × H) K) :
    Admissible G K ∧ Admissible H K := by
  have hcard : (Fintype.card G : K) * (Fintype.card H : K) ≠ 0 := by
    simpa [Fintype.card_prod, Nat.cast_mul] using h.1
  obtain ⟨ζ, hζ⟩ := h.2
  have hG : AddMonoid.exponent G ∣ AddMonoid.exponent (G × H) := by
    refine AddMonoid.exponent_dvd.mpr fun g => ?_
    have h0 := AddMonoid.exponent_nsmul_eq_zero (g := (g, (0 : H)))
    exact addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.fst h0)
  have hH : AddMonoid.exponent H ∣ AddMonoid.exponent (G × H) := by
    refine AddMonoid.exponent_dvd.mpr fun y => ?_
    have h0 := AddMonoid.exponent_nsmul_eq_zero (g := ((0 : G), y))
    exact addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.snd h0)
  have hexp0 : AddMonoid.exponent (G × H) ≠ 0 :=
    Monoid.exponent_ne_zero_of_finite (G := Multiplicative (G × H))
  obtain ⟨kG, hkG⟩ := hG
  obtain ⟨kH, hkH⟩ := hH
  have hkG0 : kG ≠ 0 := fun hz => hexp0 (by rw [hkG, hz, mul_zero])
  have hkH0 : kH ≠ 0 := fun hz => hexp0 (by rw [hkH, hz, mul_zero])
  have hdG : AddMonoid.exponent (G × H) / kG = AddMonoid.exponent G := by
    rw [hkG, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hkG0)]
  have hdH : AddMonoid.exponent (G × H) / kH = AddMonoid.exponent H := by
    rw [hkH, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hkH0)]
  refine ⟨⟨left_ne_zero_of_mul hcard, ζ ^ kG, ?_⟩, ⟨right_ne_zero_of_mul hcard, ζ ^ kH, ?_⟩⟩
  · simpa only [hdG] using hζ.pow_of_dvd hkG0 ⟨AddMonoid.exponent G, hkG.trans (Nat.mul_comm ..)⟩
  · simpa only [hdH] using hζ.pow_of_dvd hkH0 ⟨AddMonoid.exponent H, hkH.trans (Nat.mul_comm ..)⟩

end Characters

section Cyclic

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {ζ : K}

/-- A primitive root of order `n` gives the splitting hypothesis for `ZMod n`. -/
theorem admissible_zmod (hζ : IsPrimitiveRoot ζ n) : Admissible (ZMod n) K := by
  rw [Admissible, ZMod.card, ZMod.exponent]
  exact ⟨hζ.neZero'.out, ζ, hζ⟩

private noncomputable def cyclicCharacter (hζ : IsPrimitiveRoot ζ n) (j : Fin n) :
    Character (ZMod n) K :=
  (AddChar.zmodChar n ((mem_rootsOfUnity n hζ.toRootsOfUnity.val).mp
    hζ.toRootsOfUnity.property)).toMonoidHom ^ j.val

private theorem cyclicCharacter_natCast (hζ : IsPrimitiveRoot ζ n) (j : Fin n) (a : ℕ) :
    (cyclicCharacter hζ j (Multiplicative.ofAdd (a : ZMod n)) : K) = ζ ^ (j.val * a) := by
  simp only [cyclicCharacter, MonoidHom.pow_apply, AddChar.toMonoidHom_apply,
    toAdd_ofAdd, AddChar.zmodChar_apply', Units.val_pow_eq_pow_val,
    hζ.val_toRootsOfUnity_coe, ← pow_mul, Nat.mul_comm a j.val]

/-- Frequency `j` indexes the character `g ↦ ζ^(j*g)`. -/
noncomputable def cyclicCharacterEquiv (hζ : IsPrimitiveRoot ζ n) :
    Fin n ≃ Character (ZMod n) K :=
  Equiv.ofBijective (cyclicCharacter hζ) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro i j hij
      have he := congrArg (fun χ : Character (ZMod n) K =>
        (χ (Multiplicative.ofAdd ((1 : ℕ) : ZMod n)) : K)) hij
      rw [cyclicCharacter_natCast, cyclicCharacter_natCast, Nat.mul_one, Nat.mul_one] at he
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt he), by
      rw [Fintype.card_fin, card_character _ _ (admissible_zmod hζ), ZMod.card]⟩

/-- The positive-sign Fourier matrix of order `n`, in the chosen primitive root. -/
@[expose] def dftMatrix {R : Type*} [Monoid R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j a => ζ ^ (j.val * a.val)

/-- In cyclic frequency order the character table is the positive-sign DFT. -/
theorem reindex_fourierMatrix_zmod (hζ : IsPrimitiveRoot ζ n) :
    Matrix.reindex (cyclicCharacterEquiv hζ).symm (ZMod.finEquiv n).toEquiv.symm
      (fourierMatrix (ZMod n) K) = dftMatrix n ζ := by
  ext j a
  change (cyclicCharacter hζ j (Multiplicative.ofAdd (ZMod.finEquiv n a)) : K) = _
  rw [ZMod.finEquiv_eq_natCast, cyclicCharacter_natCast]
  rfl

/-- Normalized inverse DFT matrix in cyclic frequency order. -/
@[expose] noncomputable def inverseDftMatrix (hζ : IsPrimitiveRoot ζ n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (cyclicCharacterEquiv hζ).symm
    (inverseFourierMatrix (ZMod n) K)

private theorem reindex_mul_reindex {R α β γ α' β' γ' : Type*} [Semiring R]
    [Fintype β] [Fintype β'] (eα : α ≃ α') (eβ : β ≃ β') (eγ : γ ≃ γ')
    (M : Matrix α β R) (N : Matrix β γ R) :
    Matrix.reindex eα eβ M * Matrix.reindex eβ eγ N = Matrix.reindex eα eγ (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv eβ.symm _ _ fun k => by simp

/-- `dftMatrix n ζ` and `inverseDftMatrix hζ` are right inverses. -/
theorem dftMatrix_mul_inverseDftMatrix (hζ : IsPrimitiveRoot ζ n) :
    dftMatrix n ζ * inverseDftMatrix hζ = 1 := by
  classical
  rw [← reindex_fourierMatrix_zmod hζ, inverseDftMatrix, reindex_mul_reindex,
    fourierMatrix_mul_inverseFourierMatrix (ZMod n) K (admissible_zmod hζ).1]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- `inverseDftMatrix hζ` and `dftMatrix n ζ` are left inverses. -/
theorem inverseDftMatrix_mul_dftMatrix (hζ : IsPrimitiveRoot ζ n) :
    inverseDftMatrix hζ * dftMatrix n ζ = 1 := by
  classical
  rw [← reindex_fourierMatrix_zmod hζ, inverseDftMatrix, reindex_mul_reindex,
    inverseFourierMatrix_mul_fourierMatrix (ZMod n) K (admissible_zmod hζ)]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- A cyclic DFT diagonalizes every circulant matrix on `ZMod n` (indexed via `Fin n`) whenever
`ω ^ n = 1`. -/
theorem dftMatrix_mul_circulant {R : Type*} [CommSemiring R] {n : ℕ} {ω : R}
    (hω : ω ^ n = 1) (v : Fin n → R) :
    dftMatrix n ω * Matrix.circulant v =
      Matrix.diagonal (dftMatrix n ω *ᵥ v) * dftMatrix n ω := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext k; exact k.elim0
  have : NeZero n := ⟨hn⟩
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [dftMatrix, Matrix.of_apply, Matrix.circulant_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  let e : Fin n ≃ Fin n := Equiv.addRight j
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hadd : (d + j).val ≡ d.val + j.val [MOD n] := by
    have hcast (x : Fin n) : (x.val : ZMod n) = ZMod.finEquiv n x :=
      (ZMod.finEquiv_eq_natCast x).symm
    have h1 : ((d + j).val : ZMod n) = ((d.val + j.val : ℕ) : ZMod n) := by
      rw [Nat.cast_add, hcast, hcast, hcast, ← map_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  have hmod : k.val * (d + j).val ≡ k.val * (d.val + j.val) [MOD n] :=
    Nat.ModEq.mul_left k.val hadd
  have hpow : ω ^ (k.val * (d + j).val) = ω ^ (k.val * d.val) * ω ^ (k.val * j.val) := by
    rw [pow_eq_pow_of_modEq hmod hω, mul_add, pow_add]
  change ω ^ (k.val * (d + j).val) * v (d + j - j) = _
  rw [add_sub_cancel_right, hpow]
  ring

/-- Every circulant matrix factors through the cyclic DFT, a diagonal multiplier, and the
inverse cyclic DFT. -/
theorem circulant_eq_inverseDft_mul_diagonal_mul_dft (hζ : IsPrimitiveRoot ζ n) (v : Fin n → K) :
    Matrix.circulant v =
      inverseDftMatrix hζ * Matrix.diagonal (dftMatrix n ζ *ᵥ v) * dftMatrix n ζ := by
  have h := congrArg (inverseDftMatrix hζ * ·) (dftMatrix_mul_circulant hζ.pow_eq_one v)
  rw [← Matrix.mul_assoc, inverseDftMatrix_mul_dftMatrix hζ, Matrix.one_mul,
    ← Matrix.mul_assoc] at h
  exact h

/-- Cooley–Tukey factorization of `dftMatrix (a * b) ω` when `ω ^ (a * b) = 1`: reindexing rows
by `j₁ + a * j₂` and columns by `x₁ * b + x₂` factors the transform into a block-diagonal
`dftMatrix a (ω ^ b)`, a diagonal twiddle layer `ω ^ (j₁ * x₂)`, and a block-diagonal
`dftMatrix b (ω ^ a)`. -/
theorem dftMatrix_mul_factorization {R : Type*} [Semiring R] {a b : ℕ}
    {ω : R} (hω : ω ^ (a * b) = 1) :
    let eOut : Fin a × Fin b ≃ Fin (a * b) :=
      (Equiv.prodComm (Fin a) (Fin b)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b a)))
    let eIn : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
    Matrix.reindex eOut.symm eIn.symm (dftMatrix (a * b) ω) =
      (Matrix.reindex (Equiv.prodComm (Fin b) (Fin a)) (Equiv.prodComm (Fin b) (Fin a))
        (Matrix.blockDiagonal fun _ : Fin a => dftMatrix b (ω ^ a))) *
      Matrix.diagonal (fun p : Fin a × Fin b => ω ^ (p.fst.val * p.snd.val)) *
      (Matrix.blockDiagonal fun _ : Fin b => dftMatrix a (ω ^ b)) := by
  ext ⟨j₁, j₂⟩ ⟨x₁, x₂⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner (k₁ : Fin a) :
      (∑ k₂ : Fin b,
        ((Matrix.reindex (Equiv.prodComm (Fin b) (Fin a)) (Equiv.prodComm (Fin b) (Fin a))
            (Matrix.blockDiagonal fun _ : Fin a => dftMatrix b (ω ^ a))) *
          Matrix.diagonal (fun p : Fin a × Fin b => ω ^ (p.fst.val * p.snd.val)))
            (j₁, j₂) (k₁, k₂) *
        (Matrix.blockDiagonal fun _ : Fin b => dftMatrix a (ω ^ b)) (k₁, k₂) (x₁, x₂)) =
      (if j₁ = k₁ then (ω ^ a) ^ (j₂.val * x₂.val) else 0) * ω ^ (k₁.val * x₂.val) *
        (ω ^ b) ^ (k₁.val * x₁.val) := by
    rw [Finset.sum_eq_single x₂]
    · simp [Matrix.mul_diagonal, Matrix.reindex_apply, Matrix.blockDiagonal_apply, dftMatrix]
    · intro k₂ _ hk₂
      simp [Matrix.blockDiagonal_apply, hk₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun k₁ _ => hinner k₁, Finset.sum_eq_single j₁]
  · simp only [Equiv.symm_symm, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      finCongr_apply, Fin.val_cast, dftMatrix, Matrix.of_apply, ↓reduceIte, ← pow_mul, ← pow_add]
    have hval {p q : ℕ} (u : Fin p) (v : Fin q) :
        (finProdFinEquiv (u, v)).val = q * u.val + v.val := by
      simp [finProdFinEquiv]
      ring
    rw [hval j₂ j₁, hval x₁ x₂]
    have hexp : (a * j₂.val + j₁.val) * (b * x₁.val + x₂.val) =
        (a * b) * (j₂.val * x₁.val) +
          (a * (j₂.val * x₂.val) + j₁.val * x₂.val + b * (j₁.val * x₁.val)) := by ring
    rw [hexp, pow_add, pow_mul, hω, one_pow, one_mul]
  · intro k₁ _ hk₁; simp [Ne.symm hk₁]
  · intro h; exact absurd (Finset.mem_univ _) h

end Cyclic

section Duality

private theorem cyclicFactor_dvd_exponent {G ι : Type*} [AddCommGroup G] {d : ι → ℕ}
    (e : G ≃+ ∀ i, ZMod (d i)) (i : ι) : d i ∣ AddMonoid.exponent G := by
  classical
  have h0 : AddMonoid.exponent G • (Pi.single i (1 : ZMod (d i)) : ∀ j, ZMod (d j)) = 0 := by
    have := congrArg e (AddMonoid.exponent_nsmul_eq_zero
      (g := e.symm (Pi.single i (1 : ZMod (d i)))))
    simpa [map_nsmul, map_zero] using this
  have h1 : (AddMonoid.exponent G : ZMod (d i)) = 0 := by
    have hi := congrFun h0 i
    simpa [Pi.single_eq_same] using hi
  exact (ZMod.natCast_eq_zero_iff _ _).mp h1

/-- Every finite abelian group admissible over `K` decomposes as a finite product of cyclic groups
`ZMod (d i)` (`d i ≥ 2`), each equipped with a primitive `d i`-th root of unity in `K`. -/
theorem exists_equiv_pi_zmod_admissible {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]
    (h : Admissible G K) :
    ∃ (k : ℕ) (d : Fin k → ℕ), (∀ i, 2 ≤ d i) ∧
      (∀ i, ∃ ω : K, IsPrimitiveRoot ω (d i)) ∧ Nonempty (G ≃+ ∀ i, ZMod (d i)) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eι := Fintype.equivFin ι
  let reidx : (∀ i : ι, ZMod (n i)) ≃+ (∀ i : Fin (Fintype.card ι), ZMod (n (eι.symm i))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) eι
      map_add' := fun _ _ => funext fun _ => rfl }
  let eprod : G ≃+ ∀ i : Fin (Fintype.card ι), ZMod (n (eι.symm i)) :=
    e.trans ((DirectSum.addEquivProd _).trans reidx)
  obtain ⟨ζ, hζ⟩ := h.2
  refine ⟨Fintype.card ι, fun i => n (eι.symm i), fun i => hn (eι.symm i), fun i => ?_, ⟨eprod⟩⟩
  obtain ⟨q, hq⟩ := cyclicFactor_dvd_exponent eprod i
  have hq0 : q ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hq
    exact (Monoid.exponent_ne_zero_of_finite (G := Multiplicative G)) hq
  have hdiv : AddMonoid.exponent G / q = n (eι.symm i) := by
    rw [hq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq0)]
  exact ⟨ζ ^ q, by simpa only [hdiv] using hζ.pow_of_dvd hq0 ⟨_, hq.trans (Nat.mul_comm ..)⟩⟩

private theorem cyclicCharacterEquiv_eval {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ω : K} (hω : IsPrimitiveRoot ω m) (x y : ZMod m) :
    (cyclicCharacterEquiv hω ((ZMod.finEquiv m).symm x) (Multiplicative.ofAdd y) : K) =
      ω ^ (((ZMod.finEquiv m).symm x).val * ((ZMod.finEquiv m).symm y).val) := by
  have h := congrFun (congrFun (reindex_fourierMatrix_zmod hω)
    ((ZMod.finEquiv m).symm x)) ((ZMod.finEquiv m).symm y)
  change (cyclicCharacterEquiv hω ((ZMod.finEquiv m).symm x)
    (Multiplicative.ofAdd ((ZMod.finEquiv m) ((ZMod.finEquiv m).symm y))) : K) = _ at h
  simpa only [RingEquiv.apply_symm_apply, dftMatrix, Matrix.of_apply] using h

/-- Every admissible finite abelian group admits a symmetric character enumeration
`e : G ≃ Character G K` with `(e a)(b) = (e b)(a)` for all `a, b : G`. -/
theorem exists_symmetric_characterEquiv {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]
    (h : Admissible G K) :
    ∃ e : G ≃ Character G K,
      ∀ a b : G, fourierMatrix G K (e a) b = fourierMatrix G K (e b) a := by
  classical
  obtain ⟨k, d, hd, hω, ⟨eG⟩⟩ := exists_equiv_pi_zmod_admissible h
  choose ω hprim using hω
  have : ∀ i : Fin k, NeZero (d i) := fun i => ⟨by have := hd i; omega⟩
  let pair (x y : ∀ i, ZMod (d i)) : Kˣ :=
    ∏ i : Fin k, cyclicCharacterEquiv (hprim i) ((ZMod.finEquiv (d i)).symm (x i))
      (Multiplicative.ofAdd (y i))
  have hpair_symm (x y : ∀ i, ZMod (d i)) : pair x y = pair y x := by
    refine Finset.prod_congr rfl fun i _ => Units.ext ?_
    rw [cyclicCharacterEquiv_eval (hprim i), cyclicCharacterEquiv_eval (hprim i), Nat.mul_comm]
  let toChar (a : G) : Character G K :=
    { toFun := fun b => pair (eG a) (eG (Multiplicative.toAdd b))
      map_one' := by
        simp only [pair, toAdd_one, map_zero, Pi.zero_apply, ofAdd_zero, map_one,
          Finset.prod_const_one]
      map_mul' := fun b c => by
        simp only [pair, toAdd_mul, map_add, Pi.add_apply, ofAdd_add, map_mul,
          Finset.prod_mul_distrib] }
  have hinj : Function.Injective toChar := by
    intro a₁ a₂ h12
    apply eG.injective
    funext i
    have hval := congrArg (fun χ : Character G K =>
      χ (Multiplicative.ofAdd (eG.symm (Pi.single i (1 : ZMod (d i)))))) h12
    have hsingle (x : ∀ j, ZMod (d j)) :
        pair x (Pi.single i (1 : ZMod (d i))) =
          cyclicCharacterEquiv (hprim i) ((ZMod.finEquiv (d i)).symm (x i))
            (Multiplicative.ofAdd (1 : ZMod (d i))) := by
      simp only [pair]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [toChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      AddEquiv.apply_symm_apply, hsingle] at hval
    have hval' := congrArg Units.val hval
    rw [cyclicCharacterEquiv_eval (hprim i), cyclicCharacterEquiv_eval (hprim i)] at hval'
    have h1val : ((ZMod.finEquiv (d i)).symm 1).val = 1 := by
      have hlt : 1 < d i := by have := hd i; omega
      have heq : ZMod.finEquiv (d i) ⟨1, hlt⟩ = 1 := by
        rw [ZMod.finEquiv_eq_natCast]; simp
      simpa [heq] using congrArg Fin.val ((ZMod.finEquiv (d i)).symm_apply_apply ⟨1, hlt⟩)
    rw [h1val, mul_one, mul_one] at hval'
    exact (ZMod.finEquiv (d i)).symm.injective
      (Fin.ext ((hprim i).pow_inj ((ZMod.finEquiv (d i)).symm (eG a₁ i)).isLt
        ((ZMod.finEquiv (d i)).symm (eG a₂ i)).isLt hval'))
  refine ⟨Equiv.ofBijective toChar ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, (card_character G K h).symm⟩), fun a b => ?_⟩
  change (pair (eG a) (eG b) : K) = (pair (eG b) (eG a) : K)
  rw [hpair_symm]

end Duality

/-- One order-`n` transform over a common splitting field, in arbitrary coordinates. -/
structure FourierBlock (K : Type v) [Field K] (n : ℕ) where
  /-- Underlying group. -/
  G : Type u
  /-- Addition on the group. -/
  [group : AddCommGroup G]
  /-- Enumeration of all group elements. -/
  [finiteGroup : Fintype G]
  /-- The scalar field splits the group and its order is invertible. -/
  admissible : Admissible G K
  /-- Coordinates of the group elements. -/
  points : Fin n ≃ G
  /-- Coordinates of the characters. -/
  frequencies : Fin n ≃ Character G K
  /-- Select the normalized inverse transform when true. -/
  inverse : Bool

attribute [instance] FourierBlock.group FourierBlock.finiteGroup

variable {K : Type v} [Field K] {n J : ℕ}

namespace FourierBlock

/-- The selected forward or normalized inverse transform in the given coordinates. -/
@[expose] def matrix (B : FourierBlock K n) : Matrix (Fin n) (Fin n) K :=
  if B.inverse then
    Matrix.reindex B.points.symm B.frequencies.symm (inverseFourierMatrix B.G K)
  else
    Matrix.reindex B.frequencies.symm B.points.symm (fourierMatrix B.G K)

/-- The underlying group of an order-`n` Fourier block has cardinality `n`. -/
@[simp]
theorem card_group (B : FourierBlock K n) : Fintype.card B.G = n := by
  simpa using (Fintype.card_congr B.points).symm

/-- Every entry of a Fourier block matrix is nonzero. -/
theorem entry_ne_zero (B : FourierBlock K n) (a b : Fin n) : B.matrix a b ≠ 0 := by
  unfold matrix
  split_ifs
  · exact mul_ne_zero (inv_ne_zero B.admissible.1) (Units.ne_zero _)
  · exact Units.ne_zero _

private theorem reindexed_det_ne_zero {α β : Type*} [Fintype β]
    [DecidableEq α] (M : Matrix α β K) (N : Matrix β α K)
    (e₁ : Fin n ≃ α) (e₂ : Fin n ≃ β) (hMN : M * N = 1) :
    (Matrix.reindex e₁.symm e₂.symm M).det ≠ 0 := by
  have hprod : Matrix.reindex e₁.symm e₂.symm M * Matrix.reindex e₂.symm e₁.symm N = 1 := by
    rw [reindex_mul_reindex, hMN]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

/-- Every Fourier block matrix is invertible. -/
theorem det_ne_zero (B : FourierBlock K n) : B.matrix.det ≠ 0 := by
  classical
  unfold matrix
  split_ifs
  · exact reindexed_det_ne_zero _ _ B.points B.frequencies
      (inverseFourierMatrix_mul_fourierMatrix B.G K B.admissible)
  · exact reindexed_det_ne_zero _ _ B.frequencies B.points
      (fourierMatrix_mul_inverseFourierMatrix B.G K B.admissible.1)

end FourierBlock

/-- The direct sum of the selected transforms. Circuit gates may mix all batch indices. -/
@[expose] def batchMatrix (B : Fin J → FourierBlock K n) :
    Matrix (Fin n × Fin J) (Fin n × Fin J) K :=
  Matrix.blockDiagonal (fun j => (B j).matrix)

/-- A batch of Fourier blocks is always invertible. -/
theorem batchMatrix_det_ne_zero (B : Fin J → FourierBlock K n) : (batchMatrix B).det ≠ 0 := by
  rw [batchMatrix, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (B j).det_ne_zero

end

end Cslib.Circuits
