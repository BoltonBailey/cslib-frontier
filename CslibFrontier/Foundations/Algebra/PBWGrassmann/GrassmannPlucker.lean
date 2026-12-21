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
      _ = (-1 : D) ^ (2 * m + 1) * U.det := by rw [hUt, Matrix.det_neg, Fintype.card_fin]
      _ = -U.det := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have h2U : (2 : D) * U.det = 0 := by
    rw [two_mul]
    conv_lhs =>
      arg 2
      rw [hdet_neg]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2U).resolve_left h2

/-- Every odd-size alternating matrix (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring
`R` (including characteristic `2` and `ZMod 4`) has determinant `0`. -/
theorem altMatrix_odd_det_eq_zero {R : Type u} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R}
    (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    A.det = 0 := by
  have hskew (i j : Fin (2 * m + 1)) : A j i = -A i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial (UpperOddIdx m) ℤ) :=
    Matrix.of fun i j =>
      if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
      else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
      else 0
  have hUt : Uᵀ = -U := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, U, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt, not_lt_of_gt hlt, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte, neg_zero]
    · simp only [hgt, not_lt_of_gt hgt, ↓reduceDIte, neg_neg]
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
    · simp only [not_lt_of_gt hgt, hgt, ↓reduceDIte, map_neg, φ, MvPolynomial.eval₂Hom_X',
        hskew j i]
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

private def plueckerIdxEquivPowerset (n k : ℕ) :
    PlueckerIdx n k ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) where
  toFun I :=
    ⟨Finset.univ.image I.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ I.property.injective, Finset.card_fin]⟩⟩
  invFun s :=
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).right
    ⟨fun r => (iso r).val, fun _ _ h => iso.strictMono h⟩
  left_inv I := Subtype.ext <| funext fun r => by
    let s : Finset (Fin n) := Finset.univ.image I.val
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ I.property.injective, Finset.card_fin]
    let g : Fin k → s := fun i => ⟨I.val i, Finset.mem_image_of_mem I.val (Finset.mem_univ i)⟩
    have hg : StrictMono g := fun _ _ h => I.property h
    have hsurj : Function.Surjective g := fun ⟨_, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩
    exact congrArg Subtype.val
      (congrFun (congrArg DFunLike.coe (Subsingleton.elim (s.orderIsoOfFin hs)
        (hg.orderIsoOfSurjective g hsurj))) r)
  right_inv s := Subtype.ext <| Finset.ext fun x => by
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).right
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => hr ▸ (iso r).property,
      fun hx => ⟨iso.symm ⟨x, hx⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Computable `Fintype` on `PlueckerIdx n k`. -/
@[no_expose] instance instFintypePlueckerIdx (n k : ℕ) : Fintype (PlueckerIdx n k) :=
  Fintype.ofEquiv (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (plueckerIdxEquivPowerset n k).symm

/-- Computable `k × k` maximal-minor Plücker coordinate vector of `M : Matrix (Fin k) (Fin n) R`. -/
@[expose] def plueckerMinorVec (M : Matrix (Fin k) (Fin n) R) (I : PlueckerIdx n k) : R :=
  (M.submatrix id I.val).det

private instance instDecidableInjectiveFin (f : Fin k → Fin n) : Decidable (Function.Injective f) :=
  decidable_of_iff (∀ a b : Fin k, f a = f b → a = b) Iff.rfl

private def plueckerMk (f : Fin k → Fin n) (hf : StrictMono f) : PlueckerIdx n k := ⟨f, hf⟩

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
  simp only [plueckerAltEval, h, ↓reduceDIte]

/-- `plueckerAltEval p f = 0` whenever `f` is not injective. -/
theorem plueckerAltEval_of_not_injective (p : PlueckerIdx n k → R) {f : Fin k → Fin n}
    (h : ¬ Function.Injective f) :
    plueckerAltEval p f = 0 := by
  simp only [plueckerAltEval, h, ↓reduceDIte]

/-- Cardinality `|PlueckerIdx n k| = Nat.choose n k` for all `n, k : ℕ`. -/
theorem card_plueckerIdx (n k : ℕ) : Fintype.card (PlueckerIdx n k) = Nat.choose n k := by
  rw [Fintype.card_congr (plueckerIdxEquivPowerset n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

/-- `plueckerAltEval p` agrees with `p` on sorted `PlueckerIdx` tuples. -/
@[simp] theorem plueckerAltEval_sorted (p : PlueckerIdx n k → R) (I : PlueckerIdx n k) :
    plueckerAltEval p I.val = p I := by
  have hsort : Tuple.sort I.val = 1 := Tuple.sort_eq_refl_iff_monotone.mpr I.property.monotone
  rw [plueckerAltEval_of_injective p I.property.injective]
  simp only [hsort, map_one, Units.val_one, Int.cast_one, one_mul]
  exact congrArg p (Subtype.ext rfl)

/-- Permutation equivariance of `plueckerAltEval`. -/
theorem plueckerAltEval_comp_perm (p : PlueckerIdx n k → R) (f : Fin k → Fin n)
    (σ : Equiv.Perm (Fin k)) :
    plueckerAltEval p (f ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : R) * plueckerAltEval p f := by
  by_cases hf : Function.Injective f
  · have hfσ : Function.Injective (f ∘ σ) := hf.comp σ.injective
    rw [plueckerAltEval_of_injective p hfσ, plueckerAltEval_of_injective p hf]
    have hcomp : (f ∘ σ) ∘ Tuple.sort (f ∘ σ) = f ∘ Tuple.sort f :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have htau : σ * Tuple.sort (f ∘ σ) = Tuple.sort f :=
      Equiv.ext fun i => hf (congrFun hcomp i)
    have hsign : Equiv.Perm.sign (Tuple.sort (f ∘ σ)) =
        Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort f) := by
      rw [← htau, map_mul, ← mul_assoc, Int.units_mul_self, one_mul]
    rw [show plueckerMk ((f ∘ σ) ∘ Tuple.sort (f ∘ σ)) _ = plueckerMk (f ∘ Tuple.sort f) _ from
        Subtype.ext hcomp,
      hsign, Units.val_mul, Int.cast_mul, mul_assoc]
  · have hfσ : ¬ Function.Injective (f ∘ σ) := fun h =>
      hf (by simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
        h.comp σ.symm.injective)
    rw [plueckerAltEval_of_not_injective p hfσ, plueckerAltEval_of_not_injective p hf, mul_zero]

/-- `plueckerAltEval` of a matrix's maximal minors recovers the `k × k` submatrix determinant. -/
@[simp] theorem plueckerAltEval_plueckerMinorVec (M : Matrix (Fin k) (Fin n) R)
    (f : Fin k → Fin n) :
    plueckerAltEval (plueckerMinorVec M) f = (M.submatrix id f).det := by
  by_cases hf : Function.Injective f
  · rw [plueckerAltEval_of_injective _ hf]
    dsimp only [plueckerMinorVec, plueckerMk]
    rw [show M.submatrix id (f ∘ Tuple.sort f) =
        (M.submatrix id f).submatrix id (Tuple.sort f) from rfl,
      Matrix.det_permute', ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, one_mul]
  · rw [plueckerAltEval_of_not_injective _ hf]
    obtain ⟨i, j, hfij, hij⟩ := Function.not_injective_iff.mp hf
    exact (Matrix.det_zero_of_column_eq hij fun r => by simp [hfij]).symm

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

private theorem det_updateCol_finset_sum {ι : Type} (A : Matrix (Fin n) (Fin n) R)
    (j : Fin n) (s : Finset ι) (c : ι → R) (v : ι → Fin n → R) :
    (A.updateCol j (fun i => ∑ t ∈ s, c t * v t i)).det =
      ∑ t ∈ s, c t * (A.updateCol j (v t)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp
  | insert a s ha ih =>
    have hfun : (fun i => ∑ t ∈ insert a s, c t * v t i) =
        c a • v a + fun i => ∑ t ∈ s, c t * v t i :=
      funext fun i => by simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih, Finset.sum_insert ha]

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
    have hC0 : C.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (funext fun t => by simp [C])
    rw [← hC0, Matrix.det_succ_row_zero C]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : C.submatrix Fin.succ t.succAbove = M.submatrix id (β' ∘ t.succAbove) := by
      ext s j
      simp [C]
    rw [hsub]
    simp only [C, Matrix.of_apply, Fin.cases_zero]
    ring
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R := M.submatrix id (Fin.snoc α' (β' 0))
  have hdet0 : (A.updateCol (Fin.last r) (fun i =>
      ∑ t : Fin (r + 2),
        ((-1 : R) ^ t.val * (M.submatrix id (β' ∘ t.succAbove)).det) * M i (β' t))).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun i => by simp [hcol_zero i]
  rw [det_updateCol_finset_sum] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hupd : A.updateCol (Fin.last r) (fun i => M i (β' t)) =
      M.submatrix id (Fin.snoc α' (β' t)) := by
    ext i j
    refine Fin.lastCases (by simp) (fun j' => by simp [A, Fin.castSucc_ne_last]) j
  rw [hupd, plueckerAltEval_plueckerMinorVec, plueckerAltEval_plueckerMinorVec]
  ring

private theorem submatrix_id_mul (G : Matrix (Fin k) (Fin k) R) (M : Matrix (Fin k) (Fin n) R)
    (f : Fin k → Fin n) :
    (G * M).submatrix id f = G * M.submatrix id f := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]

/-- Unconditional `GL_k` left-multiplication covariance
`plueckerMinorVec (G * M) = G.det • plueckerMinorVec M` over every commutative ring `R` and all
`n, k : ℕ` (including `k > n`). -/
theorem plueckerMinorVec_mul (G : Matrix (Fin k) (Fin k) R) (M : Matrix (Fin k) (Fin n) R) :
    plueckerMinorVec (G * M) = G.det • plueckerMinorVec M := funext fun I => by
  simp only [plueckerMinorVec, Pi.smul_apply, smul_eq_mul, submatrix_id_mul, Matrix.det_mul]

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

private def shiftToLast {r : ℕ} (u : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) :=
  finSuccEquivLast.trans (finSuccEquiv' u).symm

private theorem snoc_succAbove_eq_update_comp {n r : ℕ} (f : Fin (r + 1) → Fin n)
    (u : Fin (r + 1)) (x : Fin n) :
    Fin.snoc (f ∘ u.succAbove) x = Function.update f u x ∘ shiftToLast u :=
  funext fun j => Fin.lastCases
    (by
      dsimp only [shiftToLast, finSuccEquivLast]
      rw [Fin.snoc_last, Function.comp_apply, Equiv.trans_apply, finSuccEquiv'_at,
        finSuccEquiv'_symm_none, Function.update_self])
    (fun i => by simp [shiftToLast, Fin.succAbove_ne u i]) j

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
    {I₀ : PlueckerIdx n (r + 1)} (hM : M.submatrix id I₀.val = 1)
    (i j : Fin (r + 1)) : M i (I₀.val j) = if i = j then 1 else 0 := by
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] using congrFun (congrFun hM i) j

/-- Normalized pivot matrix associated to a nonzero Plücker coordinate `p I₀ ≠ 0`. -/
private def plueckerPivotMatrix {r : ℕ} (p : PlueckerIdx n (r + 1) → K)
    (I₀ : PlueckerIdx n (r + 1)) : Matrix (Fin (r + 1)) (Fin n) K :=
  Matrix.of fun u j => (p I₀)⁻¹ * plueckerAltEval p (Function.update I₀.val u j)

private theorem plueckerPivotMatrix_submatrix_pivot {r : ℕ} (p : PlueckerIdx n (r + 1) → K)
    {I₀ : PlueckerIdx n (r + 1)} (hI₀ : p I₀ ≠ 0) :
    (plueckerPivotMatrix p I₀).submatrix id I₀.val = 1 := by
  ext u v
  simp only [Matrix.submatrix_apply, id_eq, plueckerPivotMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Function.update_eq_self, plueckerAltEval_sorted, inv_mul_cancel₀ hI₀, ↓reduceIte]
  · have hnotinj : ¬ Function.Injective (Function.update I₀.val u (I₀.val v)) := fun hinj =>
      huv (hinj (by rw [Function.update_self, Function.update_of_ne (Ne.symm huv)]))
    simp only [plueckerAltEval_of_not_injective p hnotinj, mul_zero, huv, ↓reduceIte]

private theorem vecMul_injective_of_submatrix_one {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin n) K}
    {I₀ : PlueckerIdx n (r + 1)} (hM : M.submatrix id I₀.val = 1) :
    Function.Injective M.vecMul := fun v w hvw => funext fun u => by
  have hvec (x : Fin (r + 1) → K) : M.vecMul x (I₀.val u) = x u := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_eq_single u fun i hi => by
      simp only [submatrix_one_apply hM i u, hi, ↓reduceIte, mul_zero]]
    simp only [submatrix_one_apply hM u u, ↓reduceIte, mul_one]
  rw [← hvec v, ← hvec w]
  exact congrFun hvw (I₀.val u)

/-- Number of entries of the pivot `I₀` missing from `J` (Hamming/swap distance `|I₀ \ J|`). -/
private def plueckerSwapDist {r : ℕ} (I₀ J : PlueckerIdx n (r + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin (r + 1))).filter
    fun u => I₀.val u ∉ Finset.univ.image J.val).card

private theorem plueckerSwapDist_eq_zero_imp {r : ℕ} {I₀ J : PlueckerIdx n (r + 1)}
    (h0 : plueckerSwapDist I₀ J = 0) : J = I₀ := by
  have hsub : Finset.univ.image I₀.val ⊆ Finset.univ.image J.val := fun _ hx => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0) (Finset.mem_univ u) hnot
  have heq_img : Finset.univ.image I₀.val = Finset.univ.image J.val :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ I₀.property.injective,
        Finset.card_image_of_injective _ J.property.injective])
  exact (plueckerIdxEquivPowerset n (r + 1)).injective (Subtype.ext heq_img.symm)

private theorem cons_succAbove_injective {r : ℕ} {I₀ J : PlueckerIdx n (r + 1)}
    {u v : Fin (r + 1)} (hu_not : I₀.val u ∉ Finset.univ.image J.val) :
    Function.Injective (Fin.cons (I₀.val u) (J.val ∘ v.succAbove)) := by
  intro a b
  refine Fin.cases ?_ (fun a' => ?_) a
  · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
    rw [Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hab
    exact absurd (hab ▸ Finset.mem_image_of_mem J.val (Finset.mem_univ (v.succAbove b'))) hu_not
  · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
    · rw [Fin.cons_succ, Fin.cons_zero, Function.comp_apply] at hab
      exact absurd (hab.symm ▸ Finset.mem_image_of_mem J.val
        (Finset.mem_univ (v.succAbove a'))) hu_not
    · exact congrArg Fin.succ (Fin.succAbove_right_injective (J.property.injective hab))

private theorem plueckerSwapDist_replace_lt {r : ℕ} {I₀ J : PlueckerIdx n (r + 1)}
    {u v : Fin (r + 1)} (hu_not : I₀.val u ∉ Finset.univ.image J.val)
    (hJv_not : J.val v ∉ Finset.univ.image I₀.val)
    (hsm : StrictMono (Fin.cons (α := fun _ => Fin n) (I₀.val u) (J.val ∘ v.succAbove) ∘
      Tuple.sort (Fin.cons (α := fun _ => Fin n) (I₀.val u) (J.val ∘ v.succAbove)))) :
    plueckerSwapDist I₀ (plueckerMk _ hsm) < plueckerSwapDist I₀ J := by
  let g : Fin (r + 1) → Fin n := Fin.cons (I₀.val u) (J.val ∘ v.succAbove)
  have himg_eq : Finset.univ.image (g ∘ Tuple.sort g) =
      insert (I₀.val u) ((Finset.univ.image J.val).erase (J.val v)) := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective (Tuple.sort g).surjective]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨j', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => Fin.succAbove_ne v j' (J.property.injective h), v.succAbove j', rfl⟩
    · rintro (rfl | ⟨hne, w, rfl⟩)
      · exact ⟨0, rfl⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg J.val h))
        exact ⟨j'.succ, rfl⟩
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro hmem
    apply hw
    dsimp only [plueckerMk]
    rw [himg_eq, Finset.mem_insert, Finset.mem_erase]
    exact Or.inr ⟨fun heq => hJv_not (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w)), hmem⟩
  · have hu_not' := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu_not⟩))).right
    exact hu_not' (himg_eq.symm ▸ Finset.mem_insert_self _ _)

/-- Column-`0` Laplace cofactor expansion when `M` has the identity matrix in columns `I₀`. -/
private theorem det_submatrix_cons_pivot_col {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin n) K}
    {I₀ J : PlueckerIdx n (r + 1)} (hM : M.submatrix id I₀.val = 1)
    (u v : Fin (r + 1)) :
    (M.submatrix id (Fin.cons (I₀.val u) (J.val ∘ v.succAbove))).det =
      (-1 : K) ^ u.val * ((M.submatrix id J.val).submatrix u.succAbove v.succAbove).det := by
  rw [Matrix.det_succ_column_zero, Fintype.sum_eq_single u]
  · have hsub : (M.submatrix id (Fin.cons (I₀.val u) (J.val ∘ v.succAbove))).submatrix
        u.succAbove Fin.succ = (M.submatrix id J.val).submatrix u.succAbove v.succAbove := by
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
      obtain rfl : J = I₀ := Subtype.ext (funext fun i => Fin.elim0 i)
      simp [plueckerMinorVec]
    | succ r =>
      let c : K := p I₀
      let M : Matrix (Fin (r + 1)) (Fin n) K := plueckerPivotMatrix p I₀
      have hM_pivot : M.submatrix id I₀.val = 1 := plueckerPivotMatrix_submatrix_pivot p hI₀
      have hminor_eq : ∀ (d : ℕ) (J : PlueckerIdx n (r + 1)), plueckerSwapDist I₀ J ≤ d →
          p J = c * plueckerMinorVec M J := by
        intro d
        induction d with
        | zero =>
          intro J hJ0
          rw [plueckerSwapDist_eq_zero_imp (Nat.le_zero.mp hJ0)]
          simp only [plueckerMinorVec, hM_pivot, Matrix.det_one, mul_one, c]
        | succ d ih =>
          intro J hJd
          by_cases hJle : plueckerSwapDist I₀ J ≤ d
          · exact ih J hJle
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < plueckerSwapDist I₀ J)
            have hu_not : I₀.val u ∉ Finset.univ.image J.val := (Finset.mem_filter.mp hu).right
            let ε : K := ((Equiv.Perm.sign (shiftToLast u) : ℤˣ) : K)
            have hε : ε ≠ 0 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign (shiftToLast u)) with h | h <;>
                simp [ε, h]
            have hsnoc (x : Fin n) :
                plueckerAltEval p (Fin.snoc (I₀.val ∘ u.succAbove) x) =
                  ε * plueckerAltEval p (Function.update I₀.val u x) := by
              rw [snoc_succAbove_eq_update_comp I₀.val u x]
              exact plueckerAltEval_comp_perm p _ (shiftToLast u)
            have hrel := hss r rfl I₀ J u
            dsimp only at hrel
            have hβs : Fin.cons (α := fun _ => Fin n) (I₀.val u) J.val ∘
                (0 : Fin (r + 2)).succAbove = J.val := funext fun i => by
              simp only [Function.comp_apply, Fin.succAbove_zero, Fin.cons_succ]
            rw [Fin.sum_univ_succ] at hrel
            simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, hβs, hsnoc,
              Function.update_eq_self, plueckerAltEval_sorted, Fin.cons_succ] at hrel
            have htv (v : Fin (r + 1)) :
                (-1 : K) ^ v.succ.val *
                    (ε * plueckerAltEval p (Function.update I₀.val u (J.val v))) *
                    plueckerAltEval p
                      (Fin.cons (α := fun _ => Fin n) (I₀.val u) J.val ∘ v.succ.succAbove) =
                  -(ε * c) * (c * ((-1 : K) ^ (u.val + v.val) * M u (J.val v) *
                    ((M.submatrix id J.val).submatrix u.succAbove v.succAbove).det)) := by
              have hupd_eq :
                  plueckerAltEval p (Function.update I₀.val u (J.val v)) = c * M u (J.val v) := by
                simp only [M, c, plueckerPivotMatrix, Matrix.of_apply, mul_inv_cancel_left₀ hI₀]
              rw [hupd_eq]
              by_cases hJv_in : J.val v ∈ Finset.univ.image I₀.val
              · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hJv_in
                have hwu : u ≠ w := fun h =>
                  hu_not (h ▸ hw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
                simp only [← hw, submatrix_one_apply hM_pivot u w, hwu, ↓reduceIte,
                  mul_zero, zero_mul]
              · let g : Fin (r + 1) → Fin n := Fin.cons (I₀.val u) (J.val ∘ v.succAbove)
                have hg_eq : Fin.cons (α := fun _ => Fin n) (I₀.val u) J.val ∘
                    v.succ.succAbove = g := funext fun j => Fin.cases rfl
                  (fun j' => by simp only [g, Function.comp_apply, Fin.cons_succ,
                    Fin.succ_succAbove_succ]) j
                have hg_inj : Function.Injective g := cons_succAbove_injective hu_not
                have hdist_lt :
                    plueckerSwapDist I₀ (plueckerMk (g ∘ Tuple.sort g)
                      ((Tuple.monotone_sort g).strictMono_of_injective
                        (hg_inj.comp (Tuple.sort g).injective))) < plueckerSwapDist I₀ J :=
                  plueckerSwapDist_replace_lt hu_not hJv_in _
                have hpg : plueckerAltEval p g = c * (M.submatrix id g).det := by
                  rw [plueckerAltEval_of_injective p hg_inj, ← plueckerAltEval_plueckerMinorVec M g,
                    plueckerAltEval_of_injective (plueckerMinorVec M) hg_inj,
                    ih (plueckerMk (g ∘ Tuple.sort g) _) (by omega), mul_left_comm]
                rw [hg_eq, hpg, det_submatrix_cons_pivot_col hM_pivot u v,
                  Fin.val_succ, pow_succ, pow_add]
                ring
            simp_rw [htv] at hrel
            rw [← Finset.mul_sum, ← Finset.mul_sum,
              show (∑ i : Fin (r + 1), (-1 : K) ^ (u.val + i.val) * M u (J.val i) *
                  ((M.submatrix id J.val).submatrix u.succAbove i.succAbove).det) =
                (M.submatrix id J.val).det from (Matrix.det_succ_row (M.submatrix id J.val) u).symm]
              at hrel
            have hfac : (ε * c) * (p J - c * plueckerMinorVec M J) = 0 := by
              dsimp only [plueckerMinorVec]
              rw [← hrel]
              ring
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hε hI₀))
      exact ⟨c, M, ⟨hI₀, vecMul_injective_of_submatrix_one hM_pivot, funext fun J =>
        hminor_eq (plueckerSwapDist I₀ J) J le_rfl⟩⟩
  exact ⟨⟨fun h => singleSwap_of_sylvester (hdecom_to_sylv h), hss_to_decom⟩,
    ⟨fun h => hdecom_to_sylv (hss_to_decom h), singleSwap_of_sylvester⟩⟩

/-- Cramer entry recovery: when `N` has the identity matrix in columns `I₀`, every entry `N u j`
equals the maximal minor obtained by substituting column `j` into slot `u` of `I₀`. -/
private theorem matrix_entry_eq_det_update_of_submatrix_one (N : Matrix (Fin k) (Fin n) K)
    {I₀ : PlueckerIdx n k} (hpiv : N.submatrix id I₀.val = 1) (u : Fin k) (j : Fin n) :
    N u j = (N.submatrix id (Function.update I₀.val u j)).det := by
  cases k with
  | zero => exact Fin.elim0 u
  | succ r =>
    rw [Matrix.det_succ_column (N.submatrix id (Function.update I₀.val u j)) u,
      Fintype.sum_eq_single u]
    · have hsign : (-1 : K) ^ (u.val + u.val) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (N.submatrix id (Function.update I₀.val u j)).submatrix
          u.succAbove u.succAbove = 1 := by
        ext a b
        simp only [Matrix.submatrix_apply, id_eq, Function.update_of_ne (Fin.succAbove_ne u b)]
        simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          Fin.succAbove_right_injective.eq_iff] using
            congrFun (congrFun hpiv (u.succAbove a)) (u.succAbove b)
      rw [Matrix.submatrix_apply, id_eq, Function.update_self, hsign, one_mul, hsub,
        Matrix.det_one, mul_one]
    · intro i hi
      have hzero : ((N.submatrix id (Function.update I₀.val u j)).submatrix
          i.succAbove u.succAbove).det = 0 := by
        obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hi.symm
        refine Matrix.det_eq_zero_of_row_eq_zero u' fun b => ?_
        simp only [Matrix.submatrix_apply, id_eq, hu', Function.update_of_ne (Fin.succAbove_ne u b)]
        simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          (Fin.succAbove_ne u b).symm, ↓reduceIte] using congrFun (congrFun hpiv u) (u.succAbove b)
      rw [hzero, mul_zero]

/-- Projective `GL_k(K)` left-action exact uniqueness (`∃!`) from proportional Plücker vectors. -/
theorem grassmann_pluecker_gl_unique {M₁ M₂ : Matrix (Fin k) (Fin n) K}
    (hM₁ : plueckerMinorVec M₁ ≠ 0) {c : K} (hc : c ≠ 0)
    (hprop : plueckerMinorVec M₂ = c • plueckerMinorVec M₁) :
    ∃! H : Matrix (Fin k) (Fin k) K, M₂ = H * M₁ ∧ IsUnit H ∧ H.det = c := by
  obtain ⟨I₀, hI₀⟩ := Function.ne_iff.mp hM₁
  let P₁ : Matrix (Fin k) (Fin k) K := M₁.submatrix id I₀.val
  let P₂ : Matrix (Fin k) (Fin k) K := M₂.submatrix id I₀.val
  have hP₂_det_eq : P₂.det = c * P₁.det := congrFun hprop I₀
  have hP₁_unit : IsUnit P₁.det := Ne.isUnit hI₀
  have hP₂_unit : IsUnit P₂.det := Ne.isUnit (hP₂_det_eq.symm ▸ mul_ne_zero hc hI₀)
  let H : Matrix (Fin k) (Fin k) K := P₂ * P₁⁻¹
  have hH_det : H.det = c := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hP₂_det_eq,
      mul_assoc, mul_inv_cancel₀ (show P₁.det ≠ 0 from hI₀), mul_one]
  have hH_mul : M₂ = H * M₁ := by
    let N₁ : Matrix (Fin k) (Fin n) K := P₁⁻¹ * M₁
    let N₂ : Matrix (Fin k) (Fin n) K := P₂⁻¹ * M₂
    have hN₁_piv : N₁.submatrix id I₀.val = 1 := by
      rw [submatrix_id_mul, Matrix.nonsing_inv_mul _ hP₁_unit]
    have hN₂_piv : N₂.submatrix id I₀.val = 1 := by
      rw [submatrix_id_mul, Matrix.nonsing_inv_mul _ hP₂_unit]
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
          rw [show P₂ * N₂ = (P₂ * P₂⁻¹) * M₂ from (Matrix.mul_assoc ..).symm,
            Matrix.mul_nonsing_inv P₂ hP₂_unit, Matrix.one_mul]
      _ = H * M₁ := by rw [← hN_eq, Matrix.mul_assoc]
  refine ⟨H, ⟨hH_mul, (Matrix.isUnit_iff_isUnit_det H).mpr (hH_det ▸ Ne.isUnit hc), hH_det⟩,
    fun H' ⟨hH'mul, _, _⟩ => ?_⟩
  have hP₂' : P₂ = H' * P₁ := by
    rw [← submatrix_id_mul, ← hH'mul]
  calc H' = (H' * P₁) * P₁⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P₁ hP₁_unit, mul_one]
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
  rw [← plueckerPair4_val 0 1 (by decide), ← plueckerPair4_val 2 3 (by decide),
    ← plueckerPair4_val 0 2 (by decide), ← plueckerPair4_val 1 3 (by decide),
    ← plueckerPair4_val 0 3 (by decide), ← plueckerPair4_val 1 2 (by decide)]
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
  have hQ_ab (a b c d : Fin 4) (h : Q b a c d = 0) : Q a b c d = 0 := by
    dsimp only [Q] at h ⊢
    rw [← neg_zero, ← h, hskew b a]
    ring
  have hQ_bc (a b c d : Fin 4) (h : Q a c b d = 0) : Q a b c d = 0 := by
    dsimp only [Q] at h ⊢
    rw [← neg_zero, ← h, hskew b c]
    ring
  have hQ_cd (a b c d : Fin 4) (h : Q a b d c = 0) : Q a b c d = 0 := by
    dsimp only [Q] at h ⊢
    rw [← neg_zero, ← h, hskew d c]
    ring
  have h_mon (a b c d : Fin 4) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : Q a b c d = 0 := by
    rcases eq_or_lt_of_le hab with rfl | hab'
    · dsimp only [Q]
      rw [hdiag]
      ring
    rcases eq_or_lt_of_le hbc with rfl | hbc'
    · dsimp only [Q]
      rw [hdiag]
      ring
    rcases eq_or_lt_of_le hcd with rfl | hcd'
    · dsimp only [Q]
      rw [hdiag]
      ring
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 :=
      ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    exact (kleinQuadric_eq_altEval p).symm.trans hklein
  have h_bcd (a b c d : Fin 4) (hbc : b ≤ c) (hcd : c ≤ d) : Q a b c d = 0 := by
    rcases le_total a b with hab | hba
    · exact h_mon a b c d hab hbc hcd
    rcases le_total a c with hac | hca
    · exact hQ_ab _ _ _ _ (h_mon b a c d hba hac hcd)
    rcases le_total a d with had | hda
    · exact hQ_ab _ _ _ _ (hQ_bc _ _ _ _ (h_mon b c a d hbc hca had))
    · exact hQ_ab _ _ _ _ (hQ_bc _ _ _ _ (hQ_cd _ _ _ _ (h_mon b c d a hbc hcd hda)))
  have h_cd (a b c d : Fin 4) (hcd : c ≤ d) : Q a b c d = 0 := by
    rcases le_total b c with hbc | hcb
    · exact h_bcd a b c d hbc hcd
    rcases le_total b d with hbd | hdb
    · exact hQ_bc _ _ _ _ (h_bcd a c b d hcb hbd)
    · exact hQ_bc _ _ _ _ (hQ_cd _ _ _ _ (h_bcd a c d b hcd hdb))
  intro a b c d
  rcases le_total c d with hcd | hdc
  · exact h_cd a b c d hcd
  · exact hQ_cd _ _ _ _ (h_cd a b d c hdc)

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
