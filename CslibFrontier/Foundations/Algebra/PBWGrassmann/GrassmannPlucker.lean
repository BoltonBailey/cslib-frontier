/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Odd Alternating Determinants and Grassmann–Sylvester–Plücker Quadratic Relations

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of:

1. **Universal Odd Alternating Determinant Vanishing:** every `(2 * m + 1) × (2 * m + 1)`
   alternating matrix (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring `R` (including
   characteristic `2` and `ZMod 4`) has determinant `0`.
2. **Sylvester–Plücker Quadratic Exchange Identity (Sylvester 1851; Plücker 1868):** universal
   all-`CommRing` quadratic exchange relation satisfied by maximal minors `plueckerMinorVec M`.
3. **Grassmann–Plücker Two-Way Decomposability (`iff`, Grassmann 1844; Plücker 1868):** complete
   all-field equivalence (including `ZMod 2`) between `IsPlueckerDecomposable p`,
   `SatisfiesSingleSwapPluecker p`, and `SatisfiesSylvesterPluecker p`, together with unconditional
   `GL_k` covariance (`plueckerMinorVec_mul`) and exact projective left-`GL_k(K)` uniqueness
   (`grassmann_pluecker_gl_unique`).
4. **Klein's `G(2, 4)` Quadric (Klein 1870):** the canonical quadratic form `kleinQuadric p`
   vanishes on all `2 × 4` minor vectors over every commutative ring and characterizes
   decomposability over every field.

## Main results

* `Cslib.Algebra.PBWAndGrassmannPlucker.altMatrix_odd_det_eq_zero`: universal odd alternating
  determinant vanishing over any `[CommRing R]`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.PlueckerIdx`, `card_plueckerIdx`, `plueckerMinorVec`,
  `plueckerAltEval`, `plueckerAltEval_comp_perm`, and `plueckerAltEval_plueckerMinorVec`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.SatisfiesSylvesterPluecker`,
  `SatisfiesSingleSwapPluecker`, and `sylvester_pluecker_exchange`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.IsPlueckerRealization`, `IsPlueckerDecomposable`,
  `grassmann_pluecker_decomposable_iff`, `plueckerMinorVec_mul`, and
  `grassmann_pluecker_gl_unique`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.kleinQuadric`, `kleinQuadric_eq_altEval`,
  `klein_quadric_g24_minor_identity`, and `klein_quadric_g24_decomposable_iff`.

## Implementation notes

* All definitions are strictly computable (`0 noncomputable`) and avoid `Real` and `Complex`.
* `altMatrix_odd_det_eq_zero` specializes a universal generic alternating matrix over
  `MvPolynomial _ ℤ`, avoiding any division by `2` and therefore holding in characteristic `2`.
* `grassmann_pluecker_decomposable_iff` factors the normalized pivot matrix `plueckerPivotMatrix`,
  the swap distance `plueckerSwapDist`, and the column-`0` Laplace cofactor expansion
  `det_submatrix_cons_pivot_col` into standalone lemmas so the main induction reads directly as a
  descent on `|I₀ \ J|`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.PBWAndGrassmannPlucker

open scoped BigOperators Matrix

universe u v

/-! ### 1. Universal odd-size alternating determinant vanishing -/

section OddAlternatingDet

private abbrev UpperOddIdx (m : ℕ) : Type :=
  {ij : Fin (2 * m + 1) × Fin (2 * m + 1) // ij.fst < ij.snd}

private theorem odd_skew_det_eq_zero_of_two_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) {m : ℕ} {U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) D}
    (hUt : Uᵀ = -U) : U.det = 0 := by
  have hdet_neg : U.det = -U.det := by
    calc U.det = Uᵀ.det := (Matrix.det_transpose U).symm
      _ = (-U).det := by rw [hUt]
      _ = (-1 : D) ^ (2 * m + 1) * U.det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -U.det := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have h2U : (2 : D) * U.det = 0 := by
    calc (2 : D) * U.det = U.det + U.det := two_mul U.det
      _ = U.det + -U.det := by conv_rhs => rw [← hdet_neg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2U).resolve_left h2

/-- Every odd-size alternating matrix (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring
`R` (including characteristic `2` and `ZMod 4`) has determinant `0`. -/
theorem altMatrix_odd_det_eq_zero {R : Type u} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R}
    (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    A.det = 0 := by
  have hskew (i j : Fin (2 * m + 1)) : A j i = -A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  -- Specialize the universal integral alternating matrix via `MvPolynomial.eval₂Hom`.
  let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial (UpperOddIdx m) ℤ) :=
    Matrix.of fun i j =>
      if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
      else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
      else 0
  have hUt : Uᵀ = -U := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, U, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ j < i := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte, neg_zero]
    · have hnot : ¬ i < j := not_lt_of_gt hgt
      simp only [hgt, hnot, ↓reduceDIte, neg_neg]
  have h2ne : (2 : MvPolynomial (UpperOddIdx m) ℤ) ≠ 0 := fun h0 =>
    absurd (MvPolynomial.C_eq_zero.mp (by simpa only [map_ofNat] using h0 :
      MvPolynomial.C (2 : ℤ) = (0 : MvPolynomial (UpperOddIdx m) ℤ))) (by decide)
  let φ : MvPolynomial (UpperOddIdx m) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.val.fst ij.val.snd)
  have hmap : φ.mapMatrix U = A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, U, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt, ↓reduceDIte, φ, MvPolynomial.eval₂Hom_X']
    · simp only [lt_irrefl, ↓reduceDIte, map_zero, hdiag]
    · have hnot : ¬ i < j := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceDIte, map_neg, φ, MvPolynomial.eval₂Hom_X']
      rw [hskew j i]
  rw [← hmap, ← φ.map_det U, odd_skew_det_eq_zero_of_two_ne_zero h2ne hUt, map_zero]

end OddAlternatingDet

/-! ### 2. Plücker coordinates, alternating evaluation, and Sylvester–Plücker exchange -/

section PlueckerCoordinates

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- Strictly increasing `k`-element index tuples in `Fin n`, indexing Grassmann–Plücker
coordinates of `G(k, n)` (`Fintype.card = Nat.choose n k`). -/
@[expose] def PlueckerIdx (n k : ℕ) : Type :=
  {I : Fin k → Fin n // StrictMono I}

/-- Computable `DecidableEq` on `PlueckerIdx n k`. -/
instance instDecidableEqPlueckerIdx (n k : ℕ) : DecidableEq (PlueckerIdx n k) :=
  fun I J => decidable_of_iff (I.val = J.val) Subtype.ext_iff.symm

private def plueckerFun (I : PlueckerIdx n k) : Fin k → Fin n := I.val
private theorem plueckerStrictMono (I : PlueckerIdx n k) : StrictMono (plueckerFun I) := I.property
private def plueckerMk (f : Fin k → Fin n) (hf : StrictMono f) : PlueckerIdx n k := ⟨f, hf⟩
private theorem plueckerFun_mk (f : Fin k → Fin n) (hf : StrictMono f) :
    plueckerFun (plueckerMk f hf) = f := rfl
private theorem plueckerIdx_ext {I J : PlueckerIdx n k} (h : plueckerFun I = plueckerFun J) :
    I = J := Subtype.ext h

private def plueckerIdxEquivPowerset (n k : ℕ) :
    PlueckerIdx n k ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) where
  toFun I :=
    ⟨Finset.univ.image (plueckerFun I), Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (plueckerStrictMono I).injective, Finset.card_fin]⟩⟩
  invFun s :=
    let hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).right
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin hs
    plueckerMk (fun r => (iso r).val) (fun _ _ h => iso.strictMono h)
  left_inv I := by
    apply plueckerIdx_ext
    funext r
    let s : Finset (Fin n) := Finset.univ.image (plueckerFun I)
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ (plueckerStrictMono I).injective, Finset.card_fin]
    let iso1 : Fin k ≃o s := s.orderIsoOfFin hs
    let g : Fin k → s := fun i =>
      ⟨plueckerFun I i, Finset.mem_image_of_mem (plueckerFun I) (Finset.mem_univ i)⟩
    have hg : StrictMono g := fun _ _ h => plueckerStrictMono I h
    have hsurj : Function.Surjective g := fun ⟨_, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩
    have heq : iso1 = hg.orderIsoOfSurjective g hsurj := Subsingleton.elim _ _
    change (iso1 r).val = plueckerFun I r
    rw [heq]
    rfl
  right_inv s := by
    apply Subtype.ext
    let hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).right
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin hs
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      exact (iso r).property
    · intro hx
      refine ⟨iso.symm ⟨x, hx⟩, ?_⟩
      change (iso (iso.symm ⟨x, hx⟩)).val = x
      exact congrArg Subtype.val (iso.apply_symm_apply _)

/-- Computable `Fintype` on `PlueckerIdx n k`. -/
@[no_expose] instance instFintypePlueckerIdx (n k : ℕ) : Fintype (PlueckerIdx n k) :=
  Fintype.ofEquiv (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (plueckerIdxEquivPowerset n k).symm

/-- Computable `k × k` maximal-minor Plücker coordinate vector of `M : Matrix (Fin k) (Fin n) R`. -/
@[expose] def plueckerMinorVec (M : Matrix (Fin k) (Fin n) R) (I : PlueckerIdx n k) : R :=
  (M.submatrix id I.val).det

private instance instDecidableInjectiveFin (f : Fin k → Fin n) : Decidable (Function.Injective f) :=
  decidable_of_iff (∀ a b : Fin k, f a = f b → a = b) Iff.rfl

/-- Computable alternating extension of a Plücker vector `p : PlueckerIdx n k → R` to all
`k`-tuples `f : Fin k → Fin n`. -/
def plueckerAltEval (p : PlueckerIdx n k → R) (f : Fin k → Fin n) : R :=
  if h : Function.Injective f then
    ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
      p (plueckerMk (f ∘ Tuple.sort f)
        ((Tuple.monotone_sort f).strictMono_of_injective (h.comp (Tuple.sort f).injective)))
  else 0

private theorem plueckerAltEval_of_injective (p : PlueckerIdx n k → R) {f : Fin k → Fin n}
    (h : Function.Injective f) :
    plueckerAltEval p f =
      ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
        p (plueckerMk (f ∘ Tuple.sort f)
          ((Tuple.monotone_sort f).strictMono_of_injective (h.comp (Tuple.sort f).injective))) := by
  dsimp only [plueckerAltEval]
  simp only [h, ↓reduceDIte]

/-- `plueckerAltEval p f = 0` whenever `f` is not injective. -/
theorem plueckerAltEval_of_not_injective (p : PlueckerIdx n k → R) {f : Fin k → Fin n}
    (h : ¬ Function.Injective f) :
    plueckerAltEval p f = 0 := by
  dsimp only [plueckerAltEval]
  simp only [h, ↓reduceDIte]

/-- Cardinality `|PlueckerIdx n k| = Nat.choose n k` for all `n, k : ℕ`. -/
theorem card_plueckerIdx (n k : ℕ) : Fintype.card (PlueckerIdx n k) = Nat.choose n k := by
  rw [Fintype.card_congr (plueckerIdxEquivPowerset n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

/-- `plueckerAltEval p` agrees with `p` on sorted `PlueckerIdx` tuples. -/
@[simp] theorem plueckerAltEval_sorted (p : PlueckerIdx n k → R) (I : PlueckerIdx n k) :
    plueckerAltEval p I.val = p I := by
  have hinj : Function.Injective (plueckerFun I) := (plueckerStrictMono I).injective
  change plueckerAltEval p (plueckerFun I) = p I
  rw [plueckerAltEval_of_injective p hinj]
  have hsort : Tuple.sort (plueckerFun I) = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr (plueckerStrictMono I).monotone
  have hidx : plueckerMk (plueckerFun I ∘ Tuple.sort (plueckerFun I))
      ((Tuple.monotone_sort (plueckerFun I)).strictMono_of_injective
        (hinj.comp (Tuple.sort (plueckerFun I)).injective)) = I := by
    apply plueckerIdx_ext
    rw [plueckerFun_mk, hsort]
    rfl
  rw [hidx, hsort, map_one, Units.val_one, Int.cast_one, one_mul]

/-- Permutation equivariance of `plueckerAltEval`. -/
theorem plueckerAltEval_comp_perm (p : PlueckerIdx n k → R) (f : Fin k → Fin n)
    (σ : Equiv.Perm (Fin k)) :
    plueckerAltEval p (f ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : R) * plueckerAltEval p f := by
  by_cases hf : Function.Injective f
  · have hfσ : Function.Injective (f ∘ σ) := hf.comp σ.injective
    rw [plueckerAltEval_of_injective p hfσ, plueckerAltEval_of_injective p hf]
    have hcomp : (f ∘ σ) ∘ Tuple.sort (f ∘ σ) = f ∘ Tuple.sort f :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hidx : plueckerMk ((f ∘ σ) ∘ Tuple.sort (f ∘ σ))
        ((Tuple.monotone_sort (f ∘ σ)).strictMono_of_injective
          (hfσ.comp (Tuple.sort (f ∘ σ)).injective)) =
        plueckerMk (f ∘ Tuple.sort f)
          ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)) :=
      plueckerIdx_ext hcomp
    have htau : σ * Tuple.sort (f ∘ σ) = Tuple.sort f :=
      Equiv.ext fun i => hf (congrFun hcomp i)
    have hsign : Equiv.Perm.sign (Tuple.sort (f ∘ σ)) =
        Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort f) := by
      have h1 := congrArg Equiv.Perm.sign htau
      rw [map_mul] at h1
      have hsq : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := Int.units_mul_self _
      calc Equiv.Perm.sign (Tuple.sort (f ∘ σ))
          = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) * Equiv.Perm.sign (Tuple.sort (f ∘ σ)) := by
            rw [hsq, one_mul]
        _ = Equiv.Perm.sign σ * (Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort (f ∘ σ))) := by
            rw [mul_assoc]
        _ = Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort f) := by rw [h1]
    rw [hidx, hsign, Units.val_mul, Int.cast_mul, mul_assoc]
  · have hfσ : ¬ Function.Injective (f ∘ σ) := fun h => by
      apply hf
      intro a b hab
      have h1 : σ (σ.symm a) = σ (σ.symm b) := by
        have h2 : (f ∘ σ) (σ.symm a) = (f ∘ σ) (σ.symm b) := by simp [hab]
        exact congrArg σ (h h2)
      simpa using h1
    rw [plueckerAltEval_of_not_injective p hfσ, plueckerAltEval_of_not_injective p hf, mul_zero]

/-- `plueckerAltEval` of a matrix's maximal minors recovers the `k × k` submatrix determinant. -/
@[simp] theorem plueckerAltEval_plueckerMinorVec (M : Matrix (Fin k) (Fin n) R)
    (f : Fin k → Fin n) :
    plueckerAltEval (plueckerMinorVec M) f = (M.submatrix id f).det := by
  by_cases hf : Function.Injective f
  · rw [plueckerAltEval_of_injective _ hf]
    dsimp only [plueckerMinorVec, plueckerMk]
    have hsub : M.submatrix id (f ∘ Tuple.sort f) =
        (M.submatrix id f).submatrix id (Tuple.sort f) := rfl
    rw [hsub, Matrix.det_permute', ← mul_assoc]
    have hsq : ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
        ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [hsq, one_mul]
  · rw [plueckerAltEval_of_not_injective _ hf]
    symm
    have hex : ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
      by_contra hnone
      push Not at hnone
      exact hf fun i j hij => by_contra fun hne => hnone i j hne hij
    obtain ⟨i, j, hij, hfij⟩ := hex
    exact Matrix.det_zero_of_column_eq hij fun r => by simp [hfij]

/-- Full J. J. Sylvester–J. Plücker quadratic exchange predicate on `p : PlueckerIdx n k → R`. -/
@[expose] def SatisfiesSylvesterPluecker (p : PlueckerIdx n k → R) : Prop :=
  ∀ (r : ℕ) (hk : k = r + 1) (α : Fin r → Fin n) (β : Fin (r + 2) → Fin n),
    let p' : PlueckerIdx n (r + 1) → R := hk ▸ p
    ∑ t : Fin (r + 2),
      (-1 : R) ^ t.val * plueckerAltEval p' (Fin.snoc α (β t)) *
        plueckerAltEval p' (β ∘ t.succAbove) = 0

/-- Single-swap quadratic Plücker predicate: for every pair of sorted `k`-subsets `I, J` and every
slot `u : Fin k`, swapping `I u` against `J` gives zero alternating quadratic sum. -/
@[expose] def SatisfiesSingleSwapPluecker (p : PlueckerIdx n k → R) : Prop :=
  ∀ (r : ℕ) (hk : k = r + 1) (I J : PlueckerIdx n (r + 1)) (u : Fin (r + 1)),
    let p' : PlueckerIdx n (r + 1) → R := hk ▸ p
    let β : Fin (r + 2) → Fin n := Fin.cons (I.val u) J.val
    ∑ t : Fin (r + 2),
      (-1 : R) ^ t.val * plueckerAltEval p' (Fin.snoc (I.val ∘ u.succAbove) (β t)) *
        plueckerAltEval p' (β ∘ t.succAbove) = 0

private theorem det_updateCol_finset_sum {ι : Type} (A : Matrix (Fin n) (Fin n) R) (j : Fin n)
    (s : Finset ι) (c : ι → R) (v : ι → Fin n → R) :
    (A.updateCol j (fun i => ∑ t ∈ s, c t * v t i)).det =
      ∑ t ∈ s, c t * (A.updateCol j (v t)).det := by
  let B : Fin n → Fin n → R := fun r col => A col r
  have htr (w : Fin n → R) : (A.updateCol j w)ᵀ = Matrix.of (Function.update B j w) := by
    ext r col
    by_cases hr : r = j <;> simp [B, hr]
  have hvec : (fun i => ∑ t ∈ s, c t * v t i) = ∑ t ∈ s, c t • v t := by
    funext i
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hvec, ← Matrix.det_transpose, htr]
  change Matrix.detRowAlternating (Function.update B j (∑ t ∈ s, c t • v t)) = _
  rw [Matrix.detRowAlternating.map_update_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.detRowAlternating.map_update_smul, smul_eq_mul]
  congr 1
  change (Matrix.of (Function.update B j (v t))).det = (A.updateCol j (v t)).det
  rw [← htr, Matrix.det_transpose]

/-- Universal Sylvester–Plücker quadratic exchange identity (1851/1868, all commutative rings,
all `n, k : ℕ`). -/
theorem sylvester_pluecker_exchange (M : Matrix (Fin k) (Fin n) R) :
    SatisfiesSylvesterPluecker (plueckerMinorVec M) := by
  intro r hk α' β'
  cases hk
  -- Cramer/Laplace column relation: each row of `M` vanishes against the cofactor combination.
  have hcol_zero (i : Fin (r + 1)) :
      ∑ t : Fin (r + 2),
        ((-1 : R) ^ t.val * (M.submatrix id (β' ∘ t.succAbove)).det) * M i (β' t) = 0 := by
    let C : Matrix (Fin (r + 2)) (Fin (r + 2)) R :=
      Matrix.of fun row t => Fin.cases (M i (β' t)) (fun s => M s (β' t)) row
    have hC0 : C.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by
      funext t
      simp [C])
    have hexp := Matrix.det_succ_row_zero C
    rw [hC0] at hexp
    symm
    rw [hexp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : C.submatrix Fin.succ t.succAbove = M.submatrix id (β' ∘ t.succAbove) := by
      ext s j
      simp [C]
    rw [hsub]
    simp only [C, Matrix.of_apply, Fin.cases_zero]
    ring
  -- Replace the last column of `M.submatrix id (Fin.snoc α' (β' 0))` by the zero combination.
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R := M.submatrix id (Fin.snoc α' (β' 0))
  have hdet0 : (A.updateCol (Fin.last r) (fun i =>
      ∑ t : Fin (r + 2),
        ((-1 : R) ^ t.val * (M.submatrix id (β' ∘ t.succAbove)).det) * M i (β' t))).det = 0 := by
    rw [← Matrix.det_transpose]
    refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun i => ?_
    simp [hcol_zero i]
  rw [det_updateCol_finset_sum] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hupd : A.updateCol (Fin.last r) (fun i => M i (β' t)) =
      M.submatrix id (Fin.snoc α' (β' t)) := by
    ext i j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      simp [A, Fin.castSucc_ne_last]
  rw [hupd, plueckerAltEval_plueckerMinorVec, plueckerAltEval_plueckerMinorVec]
  ring

/-- Unconditional `GL_k` left-multiplication covariance
`plueckerMinorVec (G * M) = G.det • plueckerMinorVec M` over every commutative ring `R` and all
`n, k : ℕ` (including `k > n`). -/
theorem plueckerMinorVec_mul (G : Matrix (Fin k) (Fin k) R) (M : Matrix (Fin k) (Fin n) R) :
    plueckerMinorVec (G * M) = G.det • plueckerMinorVec M := by
  funext I
  simp only [plueckerMinorVec, Pi.smul_apply, smul_eq_mul]
  have hsub : (G * M).submatrix id I.val = G * M.submatrix id I.val := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [hsub, Matrix.det_mul]

end PlueckerCoordinates

/-! ### 3. Grassmann–Plücker two-way decomposability (`iff`) and projective `GL_k` uniqueness -/

section Decomposability

/-- Witness predicate stating that `(c, M)` realizes the Plücker coordinate vector `p`:
`c ≠ 0`, `M` has full row rank (`M.vecMul` injective), and `p = c • plueckerMinorVec M`. -/
structure IsPlueckerRealization {K : Type u} [Field K] {n k : ℕ}
    (p : PlueckerIdx n k → K) (c : K) (M : Matrix (Fin k) (Fin n) K) : Prop where
  /-- The projective scaling factor is nonzero. -/
  scale_ne_zero : c ≠ 0
  /-- The rows of `M` are linearly independent (`M.vecMul` is injective). -/
  vecMul_injective : Function.Injective M.vecMul
  /-- `p` equals `c • plueckerMinorVec M`. -/
  eq_smul_minorVec : p = c • plueckerMinorVec M

/-- A Plücker coordinate vector `p : PlueckerIdx n k → K` is *decomposable* (lies in the image of
the Plücker embedding of `G(k, n)`) if it admits a realization `IsPlueckerRealization p c M`. -/
abbrev IsPlueckerDecomposable {K : Type u} [Field K] {n k : ℕ}
    (p : PlueckerIdx n k → K) : Prop :=
  ∃ (c : K) (M : Matrix (Fin k) (Fin n) K), IsPlueckerRealization p c M

private def shiftToLastFun {r : ℕ} (u : Fin (r + 1)) : Fin (r + 1) → Fin (r + 1) :=
  Fin.lastCases u u.succAbove

private def shiftToLastInv {r : ℕ} (u j : Fin (r + 1)) : Fin (r + 1) :=
  if h : j = u then Fin.last r
  else if hlt : j < u then
    (j.castLT (lt_of_lt_of_le hlt (Nat.le_of_lt_succ u.isLt))).castSucc
  else
    (j.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le u)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h))))).castSucc

private theorem shiftToLast_left_inv {r : ℕ} (u : Fin (r + 1)) :
    Function.LeftInverse (shiftToLastInv u) (shiftToLastFun u) := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp [shiftToLastFun, shiftToLastInv]
  · intro i
    simp only [shiftToLastFun, Fin.lastCases_castSucc, shiftToLastInv, Fin.succAbove_ne u i,
      ↓reduceDIte]
    by_cases hiu : i.castSucc < u
    · simp only [Fin.succAbove_of_castSucc_lt u i hiu, hiu, ↓reduceDIte]
      exact Fin.ext rfl
    · have hle : u ≤ i.castSucc := not_lt.mp hiu
      have hge : ¬ i.succ < u := not_lt.mpr (le_trans hle (Fin.le_of_lt Fin.castSucc_lt_succ))
      simp only [Fin.succAbove_of_le_castSucc u i hle, hge, ↓reduceDIte]
      exact Fin.ext rfl

private theorem shiftToLast_right_inv {r : ℕ} (u : Fin (r + 1)) :
    Function.RightInverse (shiftToLastInv u) (shiftToLastFun u) := by
  intro j
  by_cases hj : j = u
  · subst hj
    simp [shiftToLastFun, shiftToLastInv]
  · simp only [shiftToLastInv, hj, ↓reduceDIte]
    by_cases hlt : j < u
    · simp only [hlt, ↓reduceDIte, shiftToLastFun, Fin.lastCases_castSucc]
      have hcast : (j.castLT (lt_of_lt_of_le hlt (Nat.le_of_lt_succ u.isLt))).castSucc < u := hlt
      rw [Fin.succAbove_of_castSucc_lt u _ hcast]
      exact Fin.ext rfl
    · simp only [hlt, ↓reduceDIte, shiftToLastFun, Fin.lastCases_castSucc]
      have huj : u < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj)
      have hne0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) huj)
      have hle : u ≤ (j.pred hne0).castSucc := by
        change u.val ≤ j.val - 1
        have hltv : u.val < j.val := huj
        omega
      rw [Fin.succAbove_of_le_castSucc u _ hle]
      exact Fin.succ_pred j hne0

private def shiftToLast {r : ℕ} (u : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) where
  toFun := shiftToLastFun u
  invFun := shiftToLastInv u
  left_inv := shiftToLast_left_inv u
  right_inv := shiftToLast_right_inv u

private theorem snoc_succAbove_eq_update_comp {n r : ℕ} (f : Fin (r + 1) → Fin n)
    (u : Fin (r + 1)) (x : Fin n) :
    Fin.snoc (f ∘ u.succAbove) x = Function.update f u x ∘ shiftToLast u := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [shiftToLast, shiftToLastFun, Fin.snoc_last]
  · intro i
    simp [Fin.snoc_castSucc, shiftToLast, shiftToLastFun]

private theorem singleSwap_of_sylvester {R : Type u} [CommRing R] {n k : ℕ}
    {p : PlueckerIdx n k → R} (h : SatisfiesSylvesterPluecker p) :
    SatisfiesSingleSwapPluecker p :=
  fun r hk I J u => h r hk (I.val ∘ u.succAbove) (Fin.cons (I.val u) J.val)

section FieldResults

variable {K : Type u} [Field K] {n k : ℕ}

private theorem plueckerMinorVec_smul_satisfies (c : K) (M : Matrix (Fin k) (Fin n) K) :
    SatisfiesSylvesterPluecker (c • plueckerMinorVec M) := by
  intro r hk α β
  cases hk
  have hscale (f : Fin (r + 1) → Fin n) :
      plueckerAltEval (c • plueckerMinorVec M) f = c * plueckerAltEval (plueckerMinorVec M) f := by
    by_cases hf : Function.Injective f
    · rw [plueckerAltEval_of_injective _ hf, plueckerAltEval_of_injective _ hf]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [plueckerAltEval_of_not_injective _ hf, plueckerAltEval_of_not_injective _ hf, mul_zero]
  simp_rw [hscale]
  rw [← mul_zero (c * c), ← sylvester_pluecker_exchange M r rfl α β, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem submatrix_one_apply {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin n) K}
    {I₀ : PlueckerIdx n (r + 1)} (hM : M.submatrix id (plueckerFun I₀) = 1)
    (i j : Fin (r + 1)) : M i (plueckerFun I₀ j) = if i = j then 1 else 0 := by
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] using congrFun (congrFun hM i) j

/-- Normalized pivot matrix associated to a nonzero Plücker coordinate `p I₀ ≠ 0`. -/
private def plueckerPivotMatrix {r : ℕ} (p : PlueckerIdx n (r + 1) → K)
    (I₀ : PlueckerIdx n (r + 1)) : Matrix (Fin (r + 1)) (Fin n) K :=
  Matrix.of fun u j => (p I₀)⁻¹ * plueckerAltEval p (Function.update (plueckerFun I₀) u j)

private theorem plueckerPivotMatrix_submatrix_pivot {r : ℕ} (p : PlueckerIdx n (r + 1) → K)
    {I₀ : PlueckerIdx n (r + 1)} (hI₀ : p I₀ ≠ 0) :
    (plueckerPivotMatrix p I₀).submatrix id (plueckerFun I₀) = 1 := by
  ext u v
  simp only [Matrix.submatrix_apply, id_eq, plueckerPivotMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    have hI : plueckerAltEval p (plueckerFun I₀) = p I₀ := plueckerAltEval_sorted p I₀
    rw [Function.update_eq_self, hI]
    simp only [inv_mul_cancel₀ hI₀, ↓reduceIte]
  · have hnotinj :
        ¬ Function.Injective (Function.update (plueckerFun I₀) u (plueckerFun I₀ v)) := fun hinj =>
      huv (hinj (by rw [Function.update_self, Function.update_of_ne (Ne.symm huv)]))
    rw [plueckerAltEval_of_not_injective p hnotinj, mul_zero]
    simp only [huv, ↓reduceIte]

private theorem vecMul_injective_of_submatrix_one {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin n) K}
    {I₀ : PlueckerIdx n (r + 1)} (hM : M.submatrix id (plueckerFun I₀) = 1) :
    Function.Injective M.vecMul := by
  intro v w hvw
  funext u
  have hvec (x : Fin (r + 1) → K) : M.vecMul x (plueckerFun I₀ u) = x u := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_eq_single u fun i hi => by
      simp only [submatrix_one_apply hM i u, hi, ↓reduceIte, mul_zero]]
    simp only [submatrix_one_apply hM u u, ↓reduceIte, mul_one]
  rw [← hvec v, ← hvec w]
  exact congrFun hvw (plueckerFun I₀ u)

/-- Number of entries of the pivot `I₀` missing from `J` (Hamming/swap distance `|I₀ \ J|`). -/
private def plueckerSwapDist {r : ℕ} (I₀ J : PlueckerIdx n (r + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin (r + 1))).filter
    fun u => plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J)).card

private theorem plueckerSwapDist_eq_zero_imp {r : ℕ} {I₀ J : PlueckerIdx n (r + 1)}
    (h0 : plueckerSwapDist I₀ J = 0) : J = I₀ := by
  have hsub : Finset.univ.image (plueckerFun I₀) ⊆ Finset.univ.image (plueckerFun J) :=
    fun _ hx => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      by_contra hnot
      exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0) (Finset.mem_univ u) hnot
  have heq_img : Finset.univ.image (plueckerFun I₀) = Finset.univ.image (plueckerFun J) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ (plueckerStrictMono I₀).injective,
        Finset.card_image_of_injective _ (plueckerStrictMono J).injective])
  exact (plueckerIdxEquivPowerset n (r + 1)).injective (Subtype.ext heq_img.symm)

private theorem cons_succAbove_injective {r : ℕ} {I₀ J : PlueckerIdx n (r + 1)}
    {u v : Fin (r + 1)} (hu_not : plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J)) :
    Function.Injective (Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove)) := by
  intro a b
  refine Fin.cases ?_ (fun a' => ?_) a
  · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
    rw [Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hab
    exact absurd (hab ▸ Finset.mem_image_of_mem (plueckerFun J)
      (Finset.mem_univ (v.succAbove b'))) hu_not
  · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
    · rw [Fin.cons_succ, Fin.cons_zero, Function.comp_apply] at hab
      exact absurd (hab.symm ▸ Finset.mem_image_of_mem (plueckerFun J)
        (Finset.mem_univ (v.succAbove a'))) hu_not
    · rw [Fin.cons_succ, Fin.cons_succ, Function.comp_apply, Function.comp_apply] at hab
      exact congrArg Fin.succ
        (Fin.succAbove_right_injective ((plueckerStrictMono J).injective hab))

private theorem plueckerSwapDist_replace_lt {r : ℕ} {I₀ J J' : PlueckerIdx n (r + 1)}
    {u v : Fin (r + 1)} (hu_not : plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J))
    (hJv_not : plueckerFun J v ∉ Finset.univ.image (plueckerFun I₀))
    (hJ'_img : Finset.univ.image (plueckerFun J') =
      Finset.univ.image (Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove))) :
    plueckerSwapDist I₀ J' < plueckerSwapDist I₀ J := by
  have himg_eq : Finset.univ.image (plueckerFun J') =
      insert (plueckerFun I₀ u)
        ((Finset.univ.image (plueckerFun J)).erase (plueckerFun J v)) := by
    rw [hJ'_img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨j', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => Fin.succAbove_ne v j'
          ((plueckerStrictMono J).injective h), v.succAbove j', rfl⟩
    · rintro (rfl | ⟨hne, w, rfl⟩)
      · exact ⟨0, rfl⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq
          (fun h => hne (congrArg (plueckerFun J) h))
        exact ⟨j'.succ, rfl⟩
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro hmem
    apply hw
    rw [himg_eq, Finset.mem_insert, Finset.mem_erase]
    refine Or.inr ⟨fun heq => hJv_not ?_, hmem⟩
    rw [← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
  · intro hsub
    have hu : u ∈ (Finset.univ.filter
        fun w => plueckerFun I₀ w ∉ Finset.univ.image (plueckerFun J)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_not⟩
    have hu_not' := (Finset.mem_filter.mp (hsub hu)).right
    rw [himg_eq] at hu_not'
    exact hu_not' (Finset.mem_insert_self _ _)

/-- Column-`0` Laplace cofactor expansion when `M` has the identity matrix in columns `I₀`. -/
private theorem det_submatrix_cons_pivot_col {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin n) K}
    {I₀ J : PlueckerIdx n (r + 1)} (hM : M.submatrix id (plueckerFun I₀) = 1)
    (u v : Fin (r + 1)) :
    (M.submatrix id (Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove))).det =
      (-1 : K) ^ u.val *
        ((M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove).det := by
  rw [Matrix.det_succ_column_zero, Fintype.sum_eq_single u]
  · have hsub :
        (M.submatrix id (Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove))).submatrix
          u.succAbove Fin.succ =
        (M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Fin.cons_succ, Function.comp_apply]
    simp only [Matrix.submatrix_apply, id_eq, Fin.cons_zero, submatrix_one_apply hM u u,
      ↓reduceIte, mul_one, hsub]
  · intro i hi
    simp only [Matrix.submatrix_apply, id_eq, Fin.cons_zero, submatrix_one_apply hM i u,
      hi, ↓reduceIte, mul_zero, zero_mul]

/-- H. Grassmann (1844) and J. Plücker's (1868) complete two-way decomposability theorem (`iff`,
over every field `K`, including `ZMod 2`). -/
theorem grassmann_pluecker_decomposable_iff {p : PlueckerIdx n k → K} (hp : p ≠ 0) :
    (IsPlueckerDecomposable p ↔ SatisfiesSingleSwapPluecker p) ∧
      (SatisfiesSingleSwapPluecker p ↔ SatisfiesSylvesterPluecker p) := by
  have hdecom_to_sylv : IsPlueckerDecomposable p → SatisfiesSylvesterPluecker p :=
    fun ⟨c, M, ⟨_, _, hEq⟩⟩ => hEq ▸ plueckerMinorVec_smul_satisfies c M
  have hss_to_decom : SatisfiesSingleSwapPluecker p → IsPlueckerDecomposable p := fun hss => by
    obtain ⟨I₀, hI₀⟩ := Function.ne_iff.mp hp
    cases k with
    | zero =>
      refine ⟨p I₀, 0, ⟨hI₀, fun _ _ _ => funext fun i => Fin.elim0 i, funext fun J => ?_⟩⟩
      obtain rfl : J = I₀ := plueckerIdx_ext (funext fun i => Fin.elim0 i)
      simp [plueckerMinorVec]
    | succ r =>
      let c : K := p I₀
      let M : Matrix (Fin (r + 1)) (Fin n) K := plueckerPivotMatrix p I₀
      have hM_pivot : M.submatrix id (plueckerFun I₀) = 1 :=
        plueckerPivotMatrix_submatrix_pivot p hI₀
      -- Prove `p J = c * plueckerMinorVec M J` by strong induction on `plueckerSwapDist I₀ J`.
      have hminor_eq : ∀ (d : ℕ) (J : PlueckerIdx n (r + 1)), plueckerSwapDist I₀ J ≤ d →
          p J = c * plueckerMinorVec M J := by
        intro d
        induction d with
        | zero =>
          intro J hJ0
          rw [plueckerSwapDist_eq_zero_imp (Nat.le_zero.mp hJ0)]
          change c = c * (M.submatrix id (plueckerFun I₀)).det
          rw [hM_pivot, Matrix.det_one, mul_one]
        | succ d ih =>
          intro J hJd
          by_cases hJle : plueckerSwapDist I₀ J ≤ d
          · exact ih J hJle
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < plueckerSwapDist I₀ J)
            have hu_not : plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J) :=
              (Finset.mem_filter.mp hu).right
            let β : Fin (r + 2) → Fin n := Fin.cons (plueckerFun I₀ u) (plueckerFun J)
            have hrel := hss r rfl I₀ J u
            dsimp only at hrel
            rw [Fin.sum_univ_succ] at hrel
            let ε : K := ((Equiv.Perm.sign (shiftToLast u) : ℤˣ) : K)
            have hε : ε ≠ 0 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign (shiftToLast u)) with h | h <;>
                simp [ε, h]
            have hsnoc (x : Fin n) :
                plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) x) =
                  ε * plueckerAltEval p (Function.update (plueckerFun I₀) u x) := by
              rw [snoc_succAbove_eq_update_comp (plueckerFun I₀) u x]
              exact plueckerAltEval_comp_perm p _ (shiftToLast u)
            -- Evaluate the `t = 0` term and each `t = v.succ` term in the single-swap sum.
            have ht0 :
                (-1 : K) ^ (0 : Fin (r + 2)).val *
                    plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β 0)) *
                    plueckerAltEval p (β ∘ (0 : Fin (r + 2)).succAbove) =
                  ε * c * p J := by
              have hβs : β ∘ (0 : Fin (r + 2)).succAbove = plueckerFun J :=
                funext fun i => by simp [β, Fin.succAbove_zero]
              have hβ0 : β 0 = plueckerFun I₀ u := Fin.cons_zero _ _
              rw [hβ0, hβs, hsnoc, Function.update_eq_self]
              change (-1 : K) ^ (0 : Fin (r + 2)).val * (ε * plueckerAltEval p I₀.val) *
                plueckerAltEval p J.val = ε * c * p J
              rw [plueckerAltEval_sorted, plueckerAltEval_sorted]
              simp [c]
            have htv (v : Fin (r + 1)) :
                (-1 : K) ^ v.succ.val *
                    plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β v.succ)) *
                    plueckerAltEval p (β ∘ v.succ.succAbove) =
                  -(ε * c) * (c * ((-1 : K) ^ (u.val + v.val) * M u (plueckerFun J v) *
                    ((M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove).det)) := by
              have hβv : β v.succ = plueckerFun J v := Fin.cons_succ _ _ _
              have hupd_eq :
                  plueckerAltEval p (Function.update (plueckerFun I₀) u (plueckerFun J v)) =
                    c * M u (plueckerFun J v) := by
                simp only [M, c, plueckerPivotMatrix, Matrix.of_apply, mul_inv_cancel_left₀ hI₀]
              rw [hβv, hsnoc, hupd_eq]
              by_cases hJv_in : plueckerFun J v ∈ Finset.univ.image (plueckerFun I₀)
              · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hJv_in
                have hwu : u ≠ w := fun h =>
                  hu_not (h ▸ hw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
                simp only [← hw, submatrix_one_apply hM_pivot u w, hwu, ↓reduceIte,
                  mul_zero, zero_mul]
              · let g : Fin (r + 1) → Fin n :=
                  Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove)
                have hg_eq : β ∘ v.succ.succAbove = g := funext fun j =>
                  Fin.cases (by simp [g, β]) (fun j' => by
                    simp only [g, β, Function.comp_apply, Fin.cons_succ]
                    rw [Fin.succ_succAbove_succ, Fin.cons_succ]) j
                have hg_inj : Function.Injective g := cons_succAbove_injective hu_not
                let J' : PlueckerIdx n (r + 1) :=
                  plueckerMk (g ∘ Tuple.sort g)
                    ((Tuple.monotone_sort g).strictMono_of_injective
                      (hg_inj.comp (Tuple.sort g).injective))
                have hJ'_img : Finset.univ.image (plueckerFun J') = Finset.univ.image g := by
                  change Finset.univ.image (g ∘ Tuple.sort g) = Finset.univ.image g
                  rw [← Finset.image_image,
                    Finset.image_univ_of_surjective (Tuple.sort g).surjective]
                have hdist_lt := plueckerSwapDist_replace_lt hu_not hJv_in hJ'_img
                have hpJ' : p J' = c * plueckerMinorVec M J' := ih J' (by omega)
                have hpg : plueckerAltEval p g = c * (M.submatrix id g).det := by
                  rw [plueckerAltEval_of_injective p hg_inj,
                    ← plueckerAltEval_plueckerMinorVec M g,
                    plueckerAltEval_of_injective (plueckerMinorVec M) hg_inj]
                  dsimp only [J'] at hpJ'
                  rw [hpJ', mul_left_comm]
                rw [hg_eq, hpg, det_submatrix_cons_pivot_col hM_pivot u v,
                  Fin.val_succ, pow_succ, pow_add]
                ring
            -- Reassemble the `v`-sum via Laplace expansion along row `u`.
            change (-1 : K) ^ (0 : Fin (r + 2)).val *
                plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β 0)) *
                plueckerAltEval p (β ∘ (0 : Fin (r + 2)).succAbove) +
              ∑ v : Fin (r + 1), (-1 : K) ^ v.succ.val *
                plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β v.succ)) *
                plueckerAltEval p (β ∘ v.succ.succAbove) = 0 at hrel
            rw [ht0] at hrel
            simp_rw [htv] at hrel
            have hdet :
                (∑ i : Fin (r + 1), (-1 : K) ^ (u.val + i.val) * M u (plueckerFun J i) *
                  ((M.submatrix id (plueckerFun J)).submatrix u.succAbove i.succAbove).det) =
                (M.submatrix id (plueckerFun J)).det :=
              (Matrix.det_succ_row (M.submatrix id (plueckerFun J)) u).symm
            rw [← Finset.mul_sum, ← Finset.mul_sum, hdet] at hrel
            have hfac : (ε * c) * (p J - c * plueckerMinorVec M J) = 0 := by
              change (ε * c) * (p J - c * (M.submatrix id (plueckerFun J)).det) = 0
              rw [← hrel]
              ring
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hε hI₀))
      refine ⟨c, M, ⟨hI₀, vecMul_injective_of_submatrix_one hM_pivot, funext fun J => ?_⟩⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hminor_eq (plueckerSwapDist I₀ J) J le_rfl
  refine ⟨⟨fun h => singleSwap_of_sylvester (hdecom_to_sylv h), hss_to_decom⟩,
    ⟨fun h => hdecom_to_sylv (hss_to_decom h), singleSwap_of_sylvester⟩⟩

/-- Cramer entry recovery: when `N` has the identity matrix in columns `I₀`, every entry `N u j`
equals the maximal minor obtained by substituting column `j` into slot `u` of `I₀`. -/
private theorem matrix_entry_eq_det_update_of_submatrix_one (N : Matrix (Fin k) (Fin n) K)
    {I₀ : PlueckerIdx n k} (hpiv : N.submatrix id (plueckerFun I₀) = 1) (u : Fin k) (j : Fin n) :
    N u j = (N.submatrix id (Function.update (plueckerFun I₀) u j)).det := by
  cases k with
  | zero => exact Fin.elim0 u
  | succ r =>
    rw [Matrix.det_succ_column (N.submatrix id (Function.update (plueckerFun I₀) u j)) u,
      Fintype.sum_eq_single u]
    · have hsign : (-1 : K) ^ (u.val + u.val) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (N.submatrix id (Function.update (plueckerFun I₀) u j)).submatrix
          u.succAbove u.succAbove = 1 := by
        ext a b
        simp only [Matrix.submatrix_apply, id_eq, Function.update_of_ne (Fin.succAbove_ne u b)]
        have := congrFun (congrFun hpiv (u.succAbove a)) (u.succAbove b)
        simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          Fin.succAbove_right_injective.eq_iff] using this
      rw [Matrix.submatrix_apply, id_eq, Function.update_self, hsign, one_mul, hsub,
        Matrix.det_one, mul_one]
    · intro i hi
      have hzero : ((N.submatrix id (Function.update (plueckerFun I₀) u j)).submatrix
          i.succAbove u.succAbove).det = 0 := by
        obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hi.symm
        refine Matrix.det_eq_zero_of_row_eq_zero u' fun b => ?_
        simp only [Matrix.submatrix_apply, id_eq, hu',
          Function.update_of_ne (Fin.succAbove_ne u b)]
        have := congrFun (congrFun hpiv u) (u.succAbove b)
        simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          (Fin.succAbove_ne u b).symm, ↓reduceIte] using this
      rw [hzero, mul_zero]

/-- Projective `GL_k(K)` left-action exact uniqueness (`∃!`) from proportional Plücker vectors. -/
theorem grassmann_pluecker_gl_unique {M₁ M₂ : Matrix (Fin k) (Fin n) K}
    (hM₁ : plueckerMinorVec M₁ ≠ 0) {c : K} (hc : c ≠ 0)
    (hprop : plueckerMinorVec M₂ = c • plueckerMinorVec M₁) :
    ∃! H : Matrix (Fin k) (Fin k) K, M₂ = H * M₁ ∧ IsUnit H ∧ H.det = c := by
  obtain ⟨I₀, hI₀⟩ := Function.ne_iff.mp hM₁
  let P₁ : Matrix (Fin k) (Fin k) K := M₁.submatrix id (plueckerFun I₀)
  let P₂ : Matrix (Fin k) (Fin k) K := M₂.submatrix id (plueckerFun I₀)
  have hP₁_det : P₁.det ≠ 0 := hI₀
  have hP₂_det_eq : P₂.det = c * P₁.det := congrFun hprop I₀
  have hP₂_det : P₂.det ≠ 0 := hP₂_det_eq.symm ▸ mul_ne_zero hc hP₁_det
  have hP₁_unit : IsUnit P₁.det := Ne.isUnit hP₁_det
  have hP₂_unit : IsUnit P₂.det := Ne.isUnit hP₂_det
  let H : Matrix (Fin k) (Fin k) K := P₂ * P₁⁻¹
  have hH_det : H.det = c := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hP₂_det_eq,
      mul_assoc, mul_inv_cancel₀ hP₁_det, mul_one]
  have hH_unit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (hH_det ▸ Ne.isUnit hc)
  -- Normalize both matrices to identity on pivot columns `I₀` and compare entries via minors.
  have hH_mul : M₂ = H * M₁ := by
    let N₁ : Matrix (Fin k) (Fin n) K := P₁⁻¹ * M₁
    let N₂ : Matrix (Fin k) (Fin n) K := P₂⁻¹ * M₂
    have hpiv (M : Matrix (Fin k) (Fin n) K)
        (hP : IsUnit (M.submatrix id (plueckerFun I₀)).det) :
        ((M.submatrix id (plueckerFun I₀))⁻¹ * M).submatrix id (plueckerFun I₀) = 1 := by
      have hsub : ((M.submatrix id (plueckerFun I₀))⁻¹ * M).submatrix id (plueckerFun I₀) =
          (M.submatrix id (plueckerFun I₀))⁻¹ * M.submatrix id (plueckerFun I₀) := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [hsub, Matrix.nonsing_inv_mul _ hP]
    have hN₁_piv : N₁.submatrix id (plueckerFun I₀) = 1 := hpiv M₁ hP₁_unit
    have hN₂_piv : N₂.submatrix id (plueckerFun I₀) = 1 := hpiv M₂ hP₂_unit
    have hN_pl : plueckerMinorVec N₁ = plueckerMinorVec N₂ := by
      dsimp only [N₁, N₂]
      rw [plueckerMinorVec_mul, plueckerMinorVec_mul, hprop, smul_smul,
        Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        hP₂_det_eq, mul_inv, mul_right_comm c⁻¹ P₁.det⁻¹ c, inv_mul_cancel₀ hc, one_mul]
    have hN_eq : N₁ = N₂ := by
      ext u j
      rw [matrix_entry_eq_det_update_of_submatrix_one N₁ hN₁_piv u j,
        matrix_entry_eq_det_update_of_submatrix_one N₂ hN₂_piv u j,
        ← plueckerAltEval_plueckerMinorVec N₁, ← plueckerAltEval_plueckerMinorVec N₂, hN_pl]
    calc M₂ = P₂ * N₂ := by
          dsimp only [N₂]
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P₂ hP₂_unit, Matrix.one_mul]
      _ = P₂ * N₁ := by rw [hN_eq]
      _ = H * M₁ := by
          dsimp only [H, N₁]
          rw [Matrix.mul_assoc]
  -- Uniqueness follows immediately from comparing the invertible pivot block `P₂ = H' * P₁`.
  refine ⟨H, ⟨hH_mul, hH_unit, hH_det⟩, fun H' ⟨hH'mul, _, _⟩ => ?_⟩
  have hP₂' : P₂ = H' * P₁ := by
    ext i j
    have h := congrFun (congrFun hH'mul i) (plueckerFun I₀ j)
    simpa only [P₁, P₂, Matrix.submatrix_apply, id_eq, Matrix.mul_apply] using h
  calc H' = H' * (P₁ * P₁⁻¹) := by rw [Matrix.mul_nonsing_inv P₁ hP₁_unit, mul_one]
    _ = (H' * P₁) * P₁⁻¹ := by rw [Matrix.mul_assoc]
    _ = H := by rw [← hP₂']

end FieldResults

end Decomposability

/-! ### 4. Klein's `G(2, 4)` quadric identity and decomposability characterization -/

section KleinQuadric

/-- Helper constructor for strictly ordered pairs `(i, j)` in `PlueckerIdx 4 2`. -/
@[expose] def plueckerPair4 (i j : Fin 4) (hij : i < j) : PlueckerIdx 4 2 :=
  ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact hij
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)⟩

/-- Underlying pair tuple of `plueckerPair4 i j hij`. -/
@[simp] theorem plueckerPair4_val (i j : Fin 4) (hij : i < j) :
    (plueckerPair4 i j hij).val = ![i, j] := rfl

/-- Klein's `G(2, 4)` quadratic Plücker form `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂`. -/
abbrev kleinQuadric {R : Type u} [CommRing R] (p : PlueckerIdx 4 2 → R) : R :=
  p (plueckerPair4 0 1 (by decide)) * p (plueckerPair4 2 3 (by decide)) -
    p (plueckerPair4 0 2 (by decide)) * p (plueckerPair4 1 3 (by decide)) +
    p (plueckerPair4 0 3 (by decide)) * p (plueckerPair4 1 2 (by decide))

/-- Express `kleinQuadric p` in terms of `plueckerAltEval p` on ordered pairs. -/
theorem kleinQuadric_eq_altEval {R : Type u} [CommRing R] (p : PlueckerIdx 4 2 → R) :
    kleinQuadric p =
      plueckerAltEval p ![0, 1] * plueckerAltEval p ![2, 3] -
        plueckerAltEval p ![0, 2] * plueckerAltEval p ![1, 3] +
        plueckerAltEval p ![0, 3] * plueckerAltEval p ![1, 2] := by
  change _ = plueckerAltEval p (plueckerPair4 0 1 (by decide)).val *
      plueckerAltEval p (plueckerPair4 2 3 (by decide)).val -
    plueckerAltEval p (plueckerPair4 0 2 (by decide)).val *
      plueckerAltEval p (plueckerPair4 1 3 (by decide)).val +
    plueckerAltEval p (plueckerPair4 0 3 (by decide)).val *
      plueckerAltEval p (plueckerPair4 1 2 (by decide)).val
  simp only [plueckerAltEval_sorted, kleinQuadric]

private theorem klein_quadric_alt_of_canonical {K : Type v} [Field K] (p : PlueckerIdx 4 2 → K)
    (hklein : kleinQuadric p = 0) :
    ∀ a b c d : Fin 4,
      plueckerAltEval p ![a, b] * plueckerAltEval p ![c, d] -
        plueckerAltEval p ![a, c] * plueckerAltEval p ![b, d] +
        plueckerAltEval p ![a, d] * plueckerAltEval p ![b, c] = 0 := by
  let q (x y : Fin 4) : K := plueckerAltEval p ![x, y]
  have hdiag (x : Fin 4) : q x x = 0 :=
    plueckerAltEval_of_not_injective p fun hinj =>
      absurd (hinj (show (![x, x] : Fin 2 → Fin 4) 0 = ![x, x] 1 from rfl)) (by decide)
  have hskew (x y : Fin 4) : q y x = -q x y := by
    have hcomp : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 :=
      funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have h := plueckerAltEval_comp_perm p ![x, y] (Equiv.swap (0 : Fin 2) 1)
    rw [← hcomp, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using h
  let Q (a b c d : Fin 4) : K := q a b * q c d - q a c * q b d + q a d * q b c
  have hQ_ab (a b c d : Fin 4) : Q b a c d = -Q a b c d := by
    dsimp only [Q]
    rw [hskew a b]
    ring
  have hQ_cd (a b c d : Fin 4) : Q a b d c = -Q a b c d := by
    dsimp only [Q]
    rw [hskew c d]
    ring
  have hQ_cd_ab (a b c d : Fin 4) : Q c d a b = Q a b c d := by
    dsimp only [Q]
    rw [hskew a c, hskew b d, hskew a d, hskew b c]
    ring
  have hQ_ac_bd (a b c d : Fin 4) : Q a c b d = -Q a b c d := by
    dsimp only [Q]
    rw [hskew c b]
    ring
  -- Any repeated index makes `Q a b c d` vanish by alternating skew-symmetry of `q`.
  have hQ_eq (a b c d : Fin 4) (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
      Q a b c d = 0 := by
    dsimp only [Q]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hdiag]
      ring
    · rw [hdiag, hskew b a]
      ring
    · rw [hdiag, hskew c a, hskew b a]
      ring
    · rw [hdiag]
      ring
    · rw [hdiag, hskew b c]
      ring
    · rw [hdiag]
      ring
  have h0123 : Q 0 1 2 3 = 0 := (kleinQuadric_eq_altEval p).symm.trans hklein
  have h0312 : Q 0 3 1 2 = 0 := by
    rw [← neg_neg (Q 0 3 1 2), ← hQ_cd 0 3 1 2, hQ_ac_bd 0 2 3 1, hQ_cd 0 2 1 3,
      hQ_ac_bd 0 1 2 3, h0123, neg_zero, neg_zero, neg_zero, neg_zero]
  -- Reduce distinct ordered pairs `a < b`, `c < d` with `a < c` directly to the 3 cases on `Fin 4`.
  have hQ_ordered (a b c d : Fin 4) (hab : a < b) (hcd : c < d) (hac : a < c)
      (hbc : b ≠ c) (hbd : b ≠ d) : Q a b c d = 0 := by
    have ha0 : a = 0 := Fin.ext (by omega)
    subst ha0
    rcases (by omega : b.val = 1 ∨ b.val = 2 ∨ b.val = 3) with hb | hb | hb
    · obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ c = 2 ∧ d = 3 :=
        ⟨Fin.ext hb, Fin.ext (by omega), Fin.ext (by omega)⟩
      exact h0123
    · obtain ⟨rfl, rfl, rfl⟩ : b = 2 ∧ c = 1 ∧ d = 3 :=
        ⟨Fin.ext hb, Fin.ext (by omega), Fin.ext (by omega)⟩
      rw [hQ_ac_bd, h0123, neg_zero]
    · obtain ⟨rfl, rfl, rfl⟩ : b = 3 ∧ c = 1 ∧ d = 2 :=
        ⟨Fin.ext hb, Fin.ext (by omega), Fin.ext (by omega)⟩
      exact h0312
  have hQ_sorted (a b c d : Fin 4) (hab : a < b) (hcd : c < d) : Q a b c d = 0 := by
    by_cases hdisj : a = c ∨ a = d ∨ b = c ∨ b = d
    · rcases hdisj with h | h | h | h <;> exact hQ_eq a b c d (by simp only [h, true_or, or_true])
    · push Not at hdisj
      obtain ⟨hac, had, hbc, hbd⟩ := hdisj
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · exact hQ_ordered a b c d hab hcd hlt hbc hbd
      · rw [← hQ_cd_ab]
        exact hQ_ordered c d a b hcd hab hgt (Ne.symm had) (Ne.symm hbd)
  have hQ_ab_lt (a b c d : Fin 4) (hab : a < b) : Q a b c d = 0 := by
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hQ_sorted a b c d hab hcd
    · exact hQ_eq a b c c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [← neg_neg (Q a b c d), ← hQ_cd, hQ_sorted a b d c hab hdc, neg_zero]
  intro a b c d
  change Q a b c d = 0
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hQ_ab_lt a b c d hab
  · exact hQ_eq a a c d (Or.inl rfl)
  · rw [← neg_neg (Q a b c d), ← hQ_ab, hQ_ab_lt b a c d hba, neg_zero]

/-- F. Klein's `G(2, 4)` quadric identity on `2 × 4` minors over any commutative ring `R`. -/
theorem klein_quadric_g24_minor_identity {R : Type u} [CommRing R]
    (M : Matrix (Fin 2) (Fin 4) R) :
    kleinQuadric (plueckerMinorVec M) = 0 := by
  simp [kleinQuadric, plueckerMinorVec, Matrix.det_fin_two]
  ring

/-- F. Klein's `G(2, 4)` quadric decomposability characterization (`iff`, over every field `K`). -/
theorem klein_quadric_g24_decomposable_iff {K : Type v} [Field K]
    {p : PlueckerIdx 4 2 → K} (hp : p ≠ 0) :
    IsPlueckerDecomposable p ↔ kleinQuadric p = 0 := by
  have hfin2 (f g : Fin 2 → Fin 4) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
    funext fun j => match j with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
  have hsum3 (α0 : Fin 1 → Fin 4) (β0 : Fin 3 → Fin 4) :
      (∑ t : Fin 3,
        (-1 : K) ^ t.val * plueckerAltEval p (Fin.snoc α0 (β0 t)) *
          plueckerAltEval p (β0 ∘ t.succAbove)) =
      plueckerAltEval p ![α0 0, β0 0] * plueckerAltEval p ![β0 1, β0 2] -
        plueckerAltEval p ![α0 0, β0 1] * plueckerAltEval p ![β0 0, β0 2] +
        plueckerAltEval p ![α0 0, β0 2] * plueckerAltEval p ![β0 0, β0 1] := by
    rw [Fin.sum_univ_three]
    have hsn (t : Fin 3) : Fin.snoc (α := fun _ => Fin 4) α0 (β0 t) = ![α0 0, β0 t] :=
      hfin2 _ _ rfl rfl
    rw [hsn 0, hsn 1, hsn 2,
      hfin2 (β0 ∘ Fin.succAbove (0 : Fin 3)) ![β0 1, β0 2] rfl rfl,
      hfin2 (β0 ∘ Fin.succAbove (1 : Fin 3)) ![β0 0, β0 2] rfl rfl,
      hfin2 (β0 ∘ Fin.succAbove (2 : Fin 3)) ![β0 0, β0 1] rfl rfl]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq]
    ring
  -- Show equivalence between single-swap Plücker relations and Klein's single quadric.
  have hiff : SatisfiesSingleSwapPluecker p ↔ kleinQuadric p = 0 := by
    constructor
    · intro hss
      have h :=
        hss 1 rfl (plueckerPair4 0 1 (by decide)) (plueckerPair4 2 3 (by decide)) (1 : Fin 2)
      dsimp only at h
      rw [hsum3] at h
      exact (kleinQuadric_eq_altEval p).trans h
    · intro hklein r hk I J u
      cases hk
      dsimp only
      rw [hsum3]
      exact klein_quadric_alt_of_canonical p hklein _ _ _ _
  exact (grassmann_pluecker_decomposable_iff hp).left.trans hiff

end KleinQuadric

end Cslib.Algebra.PBWAndGrassmannPlucker
