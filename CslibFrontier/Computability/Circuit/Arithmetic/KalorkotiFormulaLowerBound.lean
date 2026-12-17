/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Kalorkoti's `Ω(n³)` arithmetic formula lower bound for determinant and permanent

This module proves Kalorkoti's unconditional `Ω(n³)` variable-leaf lower bound for division-free
arithmetic formulas computing the `n × n` determinant `(genericMatrix K n).det` or permanent
`(genericMatrix K n).permanent` over **every field `K`** (of arbitrary characteristic, including
characteristic `2`) [Kalorkoti][Kalorkoti1985]:

* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `det_n`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `perm_n`.

## Proof

1. **Formula-contraction generator bound (`kalorkoti_exists_generators`):** Given any variable
   subset `V : Finset (Fin m)` and any `K`-algebra evaluation of the remaining variables into a
   field `E`, structural induction on an arithmetic formula `F` with `k = F.leafSizeIn V ≥ 1`
   produces `a, b ∈ E`, a finite set `S ⊆ E` of size at most `2 * k - 2`, and a polynomial `P` in
   the `V`-variables with all coefficients in `IntermediateField.adjoin K S` such that the
   partially evaluated formula equals `C a * P + C b`. Thus every coefficient of the formula in
   the `V`-variables lies in a subfield of `E` generated over `K` by at most `2 * k` elements.
2. **All-characteristic quadratic algebraicity on the main diagonal:** Specializing the `n - 1`
   first-row off-diagonal variables `X_{0, j} ↦ 1` (`j ≠ 0`) works inside
   `E = FractionRing (MvPolynomial Y K)` over the `(n - 1)²` remaining off-diagonal indeterminates
   `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` (with no denominator-vanishing issues). The `2`-cycle minors give
   `± X_{j, 0}` and `± X_{i, j} X_{j, i}`, and the `3`-cycle minors (which are even permutations in
   both `det` and `perm`) give `X_{i, j} X_{j, 0} + X_{j, i} X_{i, 0}`. Hence
   `u = X_{i, j} X_{j, 0}` and `v = X_{j, i} X_{i, 0}` satisfy the monic degree-`2` equation
   `T² - q_{i, j} T + p_{i, j} p_{0, i} p_{0, j} = 0` over the coefficient subfield in **every
   characteristic** (zero Jacobian criterion needed). Thus `E` is algebraic over the
   `≤ 2 * F.leafSizeIn V₀`-generated subfield, yielding `(n - 1)² ≤ 2 * F.leafSizeIn V₀`.
3. **Cyclic diagonal partition:** Renaming columns by `j ↦ j + c` transfers the main-diagonal
   lower bound to all `n` pairwise disjoint cyclic diagonals `V_c = {(r, r + c)}`, and
   `Formula.sum_leafSizeIn_le_leafSize` yields `n * (n - 1)² ≤ 2 * F.leafSize`.

## Scope

This module proves Kalorkoti's `Ω(n³)` lower bound for division-free arithmetic formulas over
`Cslib.Circuits.arithSignature K` (binary `+`, `*`, and field constants in `K`) measured by
`Cslib.Circuits.Formula.leafSize` over every field `K`. Rational formulas with division gates (the
full model of [Kalorkoti][Kalorkoti1985], which incurs a constant factor `3` per edge instead of
`2`) are outside `arithSignature K` and left to future work.

## Main results

* `Cslib.Circuits.Arithmetic.kalorkoti_exists_generators`: formula-contraction subfield generator
  bound (`≤ 2 * F.leafSizeIn V` generators for all coefficients in a variable block `V`).
* `Cslib.Circuits.Arithmetic.kalorkoti_weightedMatrixPoly_leafSize_ge`: unified `Ω(n³)` lower bound
  for any multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) ∏ r, X_{r, σ r}`.
* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).det` over every field `K`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).permanent` over every field `K`.

## References

* [K. A. Kalorkoti, *A Lower Bound for the Formula Size of Rational Functions*][Kalorkoti1985]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset

universe u

section FormulaContraction

variable {K : Type u} [Field K] {E : Type*} [Field E] [Algebra K E] {m : ℕ}

/-- Partially evaluate a variable into `MvPolynomial {i : Fin m // i ∈ V} E`: variables in `V`
stay formal indeterminates, while variables outside `V` are evaluated by `env : Fin m → E`. -/
private noncomputable def splitAssign (V : Finset (Fin m)) (env : Fin m → E) (i : Fin m) :
    MvPolynomial {j : Fin m // j ∈ V} E :=
  if hi : i ∈ V then X ⟨i, hi⟩ else C (env i)

/-- A polynomial in `MvPolynomial σ E` has all its coefficients in a subfield `L₀` of `E`. -/
private def CoeffsIn {σ : Type*} (L₀ : IntermediateField K E) (P : MvPolynomial σ E) : Prop :=
  ∀ d : σ →₀ ℕ, P.coeff d ∈ L₀

private theorem coeffsIn_X {σ : Type*} (L₀ : IntermediateField K E) (v : σ) :
    CoeffsIn L₀ (X v : MvPolynomial σ E) := fun d => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private theorem coeffsIn_C_of_mem_finset {σ : Type*} {S : Finset E} {c : E} (hc : c ∈ S) :
    CoeffsIn (IntermediateField.adjoin K (S : Set E)) (C c : MvPolynomial σ E) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  · exact IntermediateField.subset_adjoin K (S : Set E) (Finset.mem_coe.mpr hc)
  · exact zero_mem _

private theorem coeffsIn_adjoin_mono {σ : Type*} {S T : Finset E} (h : S ⊆ T)
    {P : MvPolynomial σ E} (hP : CoeffsIn (IntermediateField.adjoin K (S : Set E)) P) :
    CoeffsIn (IntermediateField.adjoin K (T : Set E)) P :=
  fun d => IntermediateField.adjoin.mono K _ _ (Finset.coe_subset.mpr h) (hP d)

private theorem coeffsIn_add {σ : Type*} {L₀ : IntermediateField K E} {P Q : MvPolynomial σ E}
    (hP : CoeffsIn L₀ P) (hQ : CoeffsIn L₀ Q) : CoeffsIn L₀ (P + Q) :=
  fun d => show P.coeff d + Q.coeff d ∈ L₀ from add_mem (hP d) (hQ d)

private theorem coeffsIn_mul {σ : Type*} {L₀ : IntermediateField K E} {P Q : MvPolynomial σ E}
    (hP : CoeffsIn L₀ P) (hQ : CoeffsIn L₀ Q) : CoeffsIn L₀ (P * Q) := fun d => by
  classical
  rw [coeff_mul]
  exact sum_mem fun p _ => mul_mem (hP p.1) (hQ p.2)

/-- Applying a `K`-algebra homomorphism `φ` commutes with evaluating an arithmetic formula. -/
private theorem map_eval_arithFormula {R : Type*} [CommRing R] [Algebra K R]
    (φ : MvPolynomial (Fin m) K →ₐ[K] R) (F : Formula (arithSignature K) m) :
    φ (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (algebraMap K R)) (fun i => φ (X i)) :=
  F.map_eval ⟨φ, fun op _ => by
    cases op <;> simp [arithInterpretationWith, -algebraMap_eq, C_eq_algebraMap]⟩ X

private theorem eval_splitAssign_eq_aeval (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) :
    aeval (splitAssign V env)
        (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) := by
  have halg : (algebraMap K (MvPolynomial {j : Fin m // j ∈ V} E) : K → _) =
      C ∘ algebraMap K E := by
    ext c
    simp [IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin m // j ∈ V} E)]
  simpa only [aeval_X, halg] using
    map_eval_arithFormula (R := MvPolynomial {j : Fin m // j ∈ V} E) (aeval (splitAssign V env)) F

/-- Affine generator representation of a partially evaluated formula on `V` with leaf count `k`:
`P = C a * Q + C b` with `Q` having coefficients in `adjoin K S` for `S.card ≤ 2 * k - 2`, and
`a = 0` when `k = 0`. -/
private def HasAffRep (V : Finset (Fin m)) (k : ℕ)
    (P : MvPolynomial {j : Fin m // j ∈ V} E) : Prop :=
  ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
    (k = 0 → a = 0) ∧ S.card ≤ 2 * k - 2 ∧
      CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b

/-- Structural-induction core of Kalorkoti's formula-contraction lemma: every formula evaluates
under `splitAssign V env` to `C a * P + C b` where `P` has all coefficients in
`IntermediateField.adjoin K S` for a finite set `S` of size `≤ 2 * F.leafSizeIn V - 2`, and
`a = 0` when `F.leafSizeIn V = 0`. -/
private theorem kalorkoti_rep (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) :
    HasAffRep (K := K) V (F.leafSizeIn V)
      (F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env)) := by
  classical
  induction F with
  | input i =>
    by_cases hi : i ∈ V
    · exact ⟨1, 0, ∅, X ⟨i, hi⟩, by simp [hi], by simp, coeffsIn_X _ _, by simp [splitAssign, hi]⟩
    · exact ⟨0, env i, ∅, 0, fun _ => rfl, by simp, fun _ => by simp, by simp [splitAssign, hi]⟩
  | gate op args ih =>
    cases op with
    | const c =>
      exact ⟨0, algebraMap K E c, ∅, 0, fun _ => rfl, by simp, fun _ => by simp, by
        simp [arithInterpretationWith]⟩
    | add =>
      obtain ⟨a₀, b₀, S₀, P₀, hz₀, hS₀, hP₀, hE₀⟩ := ih 0
      obtain ⟨a₁, b₁, S₁, P₁, hz₁, hS₁, hP₁, hE₁⟩ := ih 1
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two, Formula.eval_gate,
        arithInterpretationWith]
      rw [hE₀, hE₁]
      by_cases ha₀ : a₀ = 0
      · exact ⟨a₁, b₀ + b₁, S₁, P₁, fun h => hz₁ (by omega), by omega, hP₁, by
          rw [ha₀, map_zero, zero_mul, zero_add, map_add, add_left_comm]⟩
      · by_cases ha₁ : a₁ = 0
        · exact ⟨a₀, b₀ + b₁, S₀, P₀, fun h => hz₀ (by omega), by omega, hP₀, by
            rw [ha₁, map_zero, zero_mul, zero_add, map_add, add_assoc]⟩
        · have h0 : 0 < (args 0).leafSizeIn V := Nat.pos_of_ne_zero (mt hz₀ ha₀)
          have h1 : 0 < (args 1).leafSizeIn V := Nat.pos_of_ne_zero (mt hz₁ ha₁)
          set S := insert (a₁ / a₀) (S₀ ∪ S₁)
          refine ⟨a₀, b₀ + b₁, S, P₀ + C (a₁ / a₀) * P₁, fun h => by omega, by finset_card,
            coeffsIn_add (coeffsIn_adjoin_mono (T := S) (fun z hz => by simp [S, hz]) hP₀)
              (coeffsIn_mul (coeffsIn_C_of_mem_finset (Finset.mem_insert_self _ _))
                (coeffsIn_adjoin_mono (T := S) (fun z hz => by simp [S, hz]) hP₁)), ?_⟩
          rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha₀, map_add]
          ring
    | mul =>
      obtain ⟨a₀, b₀, S₀, P₀, hz₀, hS₀, hP₀, hE₀⟩ := ih 0
      obtain ⟨a₁, b₁, S₁, P₁, hz₁, hS₁, hP₁, hE₁⟩ := ih 1
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two, Formula.eval_gate,
        arithInterpretationWith]
      rw [hE₀, hE₁]
      by_cases ha₀ : a₀ = 0
      · exact ⟨b₀ * a₁, b₀ * b₁, S₁, P₁, fun h => by simp [hz₁ (by omega)], by omega, hP₁, by
          rw [ha₀, map_zero, zero_mul, zero_add, mul_add, ← mul_assoc, ← map_mul, ← map_mul]⟩
      · by_cases ha₁ : a₁ = 0
        · exact ⟨a₀ * b₁, b₀ * b₁, S₀, P₀, fun h => by simp [hz₀ (by omega)], by omega, hP₀, by
            rw [ha₁, map_zero, zero_mul, zero_add, add_mul, mul_right_comm, ← map_mul, ← map_mul]⟩
        · have h0 : 0 < (args 0).leafSizeIn V := Nat.pos_of_ne_zero (mt hz₀ ha₀)
          have h1 : 0 < (args 1).leafSizeIn V := Nat.pos_of_ne_zero (mt hz₁ ha₁)
          set S := insert (b₀ / a₀) (insert (b₁ / a₁) (S₀ ∪ S₁))
          have hP₀' := coeffsIn_adjoin_mono (T := S) (fun z hz => by simp [S, hz]) hP₀
          have hP₁' := coeffsIn_adjoin_mono (T := S) (fun z hz => by simp [S, hz]) hP₁
          refine ⟨a₀ * a₁, b₀ * b₁, S, P₀ * P₁ + C (b₁ / a₁) * P₀ + C (b₀ / a₀) * P₁,
            fun h => by omega, by finset_card,
            coeffsIn_add (coeffsIn_add (coeffsIn_mul hP₀' hP₁')
              (coeffsIn_mul (coeffsIn_C_of_mem_finset (by simp [S])) hP₀'))
              (coeffsIn_mul (coeffsIn_C_of_mem_finset (by simp [S])) hP₁'), ?_⟩
          have hc1 : a₀ * a₁ * (b₁ / a₁) = a₀ * b₁ := by field_simp
          have hc2 : a₀ * a₁ * (b₀ / a₀) = b₀ * a₁ := by field_simp
          simp only [mul_add, ← mul_assoc, ← map_mul, hc1, hc2]
          simp only [map_mul]
          ring

/-- **Kalorkoti's formula-contraction generator bound** [Kalorkoti][Kalorkoti1985]:
given any arithmetic formula `F` over a field `K` computing a polynomial `f`, any variable block
`V : Finset (Fin m)` with `0 < F.leafSizeIn V`, and any evaluation `env : Fin m → E` of the
variables outside `V` into an extension field `E / K`, there exists a finite set `G ⊆ E` of at
most `2 * F.leafSizeIn V` generators such that every coefficient of the partially evaluated
polynomial lies in `IntermediateField.adjoin K G`. -/
theorem kalorkoti_exists_generators (V : Finset (Fin m)) (env : Fin m → E)
    {F : Formula (arithSignature K) m} (hpos : 0 < F.leafSizeIn V) :
    ∃ G : Finset E, G.card ≤ 2 * F.leafSizeIn V ∧
      ∀ d : {j : Fin m // j ∈ V} →₀ ℕ,
        (aeval (fun i => if hi : i ∈ V then (X ⟨i, hi⟩ : MvPolynomial {j : Fin m // j ∈ V} E)
            else C (env i))
          (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X)).coeff d ∈
          IntermediateField.adjoin K (G : Set E) := by
  classical
  obtain ⟨a, b, S, P, -, hS, hP, hE⟩ := kalorkoti_rep V env F
  set G := insert a (insert b S)
  refine ⟨G, by finset_card, fun d => ?_⟩
  change (aeval (splitAssign V env) _).coeff d ∈ _
  rw [eval_splitAssign_eq_aeval, hE]
  exact coeffsIn_add
    (coeffsIn_mul (coeffsIn_C_of_mem_finset (by simp [G]))
      (coeffsIn_adjoin_mono (fun z hz => by simp [G, hz]) hP))
    (coeffsIn_C_of_mem_finset (by simp [G])) d

end FormulaContraction

section MatrixLowerBounds

variable {K : Type u} [Field K]

/-- Multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) * ∏ r, X_{r, σ r}` over `K`.
Specializing `χ = Equiv.Perm.sign` gives `(genericMatrix K n).det`; specializing `χ = 1` gives
`(genericMatrix K n).permanent`. -/
private noncomputable def weightedMatrixPoly (K : Type u) [CommRing K] (n : ℕ)
    (χ : Equiv.Perm (Fin n) →* K) : MvPolynomial (Fin (n * n)) K :=
  ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))

private theorem prod_X_eq_prod_genericMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∏ r : Fin n, (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
      ∏ i : Fin n, (genericMatrix K n) (σ⁻¹ i) i :=
  Fintype.prod_equiv σ _ _ fun r => by simp [genericMatrix]

private theorem weightedMatrixPoly_sign (n : ℕ) :
    weightedMatrixPoly K n ((Int.castRingHom K).toMonoidHom.comp
        ((Units.coeHom ℤ).comp Equiv.Perm.sign)) =
      (genericMatrix K n).det := by
  rw [weightedMatrixPoly, Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [prod_X_eq_prod_genericMatrix]
  change C ((Equiv.Perm.sign σ : ℤ) : K) * _ = (Equiv.Perm.sign σ⁻¹ : ℤ) * _
  rw [Equiv.Perm.sign_inv σ, map_intCast]
  rfl

private theorem weightedMatrixPoly_one (n : ℕ) :
    weightedMatrixPoly K n 1 = (genericMatrix K n).permanent := by
  rw [weightedMatrixPoly, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [prod_X_eq_prod_genericMatrix]
  change C (1 : K) * _ = _
  rw [map_one, one_mul]
  rfl

/-- Cyclic diagonal `c` of the `n × n` matrix: `{(r, r + c) | r : Fin n}`. -/
private def cyclicDiag (n : ℕ) (c : Fin n) : Finset (Fin (n * n)) :=
  Finset.univ.image fun r : Fin n => finProdFinEquiv (r, r + c)

private theorem mem_cyclicDiag_iff {n : ℕ} {c r j : Fin n} :
    finProdFinEquiv (r, j) ∈ cyclicDiag n c ↔ j = r + c := by
  simp [cyclicDiag, eq_comm]

private theorem pairwiseDisjoint_cyclicDiag (n : ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (cyclicDiag n) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro idx h1 h2
  obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp h1
  exact hne (add_left_cancel (mem_cyclicDiag_iff.mp h2))

/-- Column-shift renaming on `Fin (n * n)` sending `(r, j)` to `(r, j + c)`. -/
private def colShiftEquiv (n : ℕ) [NeZero n] (c : Fin n) : Fin (n * n) ≃ Fin (n * n) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr (Equiv.addRight c))).trans
    finProdFinEquiv

private theorem colShiftEquiv_apply (n : ℕ) [NeZero n] (c r j : Fin n) :
    colShiftEquiv n c (finProdFinEquiv (r, j)) = finProdFinEquiv (r, j + c) := by
  simp [colShiftEquiv]

private theorem rename_weightedMatrixPoly_colShift (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (c : Fin n) :
    rename (colShiftEquiv n (-c)) (weightedMatrixPoly K n χ) =
      C (χ (Equiv.addRight c)) * weightedMatrixPoly K n χ := by
  rw [weightedMatrixPoly, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.addRight (-c))) _ _ fun σ => ?_
  rw [map_mul, rename_C, map_prod]
  have hprod : ∏ r : Fin n, rename (colShiftEquiv n (-c))
      (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
      ∏ r : Fin n, (X (finProdFinEquiv (r, (Equiv.addRight (-c) * σ) r)) :
        MvPolynomial (Fin (n * n)) K) :=
    Finset.prod_congr rfl fun r _ => by
      rw [rename_X, colShiftEquiv_apply]
      rfl
  rw [hprod, ← mul_assoc, ← map_mul]
  congr 2
  have hinv : Equiv.addRight c * Equiv.addRight (-c) = 1 := by
    ext j
    simp
  calc χ σ = χ ((Equiv.addRight c * Equiv.addRight (-c)) * σ) := by rw [hinv, one_mul]
    _ = χ (Equiv.addRight c) * χ (Equiv.addRight (-c) * σ) := by rw [mul_assoc, map_mul]

omit [Field K] in
private theorem leafSizeIn_rename_colShift (n : ℕ) [NeZero n] (c : Fin n)
    (F : Formula (arithSignature K) (n * n)) :
    (F.rename (colShiftEquiv n (-c))).leafSizeIn (cyclicDiag n 0) =
      F.leafSizeIn (cyclicDiag n c) := by
  induction F with
  | input i =>
    obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Formula.rename, Formula.input_bind, Formula.leafSizeIn_input, colShiftEquiv_apply,
      mem_cyclicDiag_iff, add_zero, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  | gate op args ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.leafSizeIn_gate] at ih ⊢
    exact Finset.sum_congr rfl fun j _ => ih j

/-- The `(n - 1)²` free off-diagonal coordinates `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` for `[NeZero n]`. -/
private abbrev FreeOffDiag (n : ℕ) [NeZero n] := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ e.1 ≠ 0}

private theorem card_freeOffDiag (n : ℕ) [NeZero n] :
    Fintype.card (FreeOffDiag n) = (n - 1) ^ 2 := by
  classical
  let e : FreeOffDiag n ≃ Σ i : {i : Fin n // i ≠ 0}, {j : Fin n // j ≠ i.val} :=
    { toFun := fun ⟨⟨i, j⟩, hij, hi0⟩ => ⟨⟨i, hi0⟩, ⟨j, hij.symm⟩⟩
      invFun := fun ⟨⟨i, hi0⟩, ⟨j, hji⟩⟩ => ⟨(i, j), hji.symm, hi0⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  simp [Fintype.card_congr e, Fintype.card_subtype_compl, sq]

/-- Specialized off-diagonal assignment into `E = FractionRing (MvPolynomial (FreeOffDiag n) K)`:
row `0` off-diagonal entries map to `1`, and all other off-diagonal entries map to their formal
indeterminates in `FreeOffDiag n`. -/
private noncomputable def specOffDiagEnv (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (idx : Fin (n * n)) : FractionRing (MvPolynomial (FreeOffDiag n) K) :=
  let e := finProdFinEquiv.symm idx
  if h1 : e.1 ≠ e.2 then
    if h0 : e.1 ≠ 0 then
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨e, h1, h0⟩)
    else
      1
  else
    0

private theorem specOffDiagEnv_free (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {i j : Fin n} (hij : i ≠ j) (hi0 : i ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (i, j)) =
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨(i, j), hij, hi0⟩) := by
  simp [specOffDiagEnv, hij, hi0]

private theorem specOffDiagEnv_row0 (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {j : Fin n} (hj : j ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (0, j)) = 1 := by
  simp [specOffDiagEnv, hj.symm]

/-- Main-diagonal coordinate `(r, r)` as a subtype of `cyclicDiag n 0`. -/
private def diagEntry (n : ℕ) [NeZero n] (r : Fin n) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} :=
  ⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩

private theorem diagEntry_injective (n : ℕ) [NeZero n] : Function.Injective (diagEntry n) :=
  fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h))

/-- Auxiliary multidegree picking the product of all diagonal variables outside a set `T`. -/
private noncomputable def diagComplMon (n : ℕ) [NeZero n] (T : Finset (Fin n)) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} →₀ ℕ :=
  Finsupp.indicator (Tᶜ.image (diagEntry n)) fun _ _ => 1

/-- Exact coefficient of `diagComplMon n T` in the main-diagonal partial evaluation of
`weightedMatrixPoly K n χ`: it sums over permutations whose support is `T`. -/
private theorem coeff_diagComplMon_weightedMatrixPoly (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (T : Finset (Fin n)) :
    (aeval (splitAssign (cyclicDiag n 0) (specOffDiagEnv K n)) (weightedMatrixPoly K n χ)).coeff
        (diagComplMon n T) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = T),
        algebraMap K _ (χ σ) * ∏ r ∈ T, specOffDiagEnv K n (finProdFinEquiv (r, σ r)) := by
  classical
  set V₀ := cyclicDiag n 0
  set E := FractionRing (MvPolynomial (FreeOffDiag n) K)
  set env := specOffDiagEnv K n
  rw [weightedMatrixPoly, map_sum, coeff_sum]
  have hdeg_eq (S₁ S₂ : Finset (Fin n)) : diagComplMon n S₁ = diagComplMon n S₂ ↔ S₁ = S₂ := by
    refine ⟨fun hEq => compl_injective (Finset.ext fun r => ?_), fun h => h ▸ rfl⟩
    have hr := congrArg (fun f => f (diagEntry n r)) hEq
    simp only [diagComplMon, Finsupp.indicator_apply, Finset.mem_image,
      (diagEntry_injective n).eq_iff, exists_eq_right] at hr
    by_cases h1 : r ∈ S₁ᶜ <;> by_cases h2 : r ∈ S₂ᶜ <;> simp [h1, h2] at hr ⊢
  have hterm (σ : Equiv.Perm (Fin n)) :
      (aeval (splitAssign V₀ env) (C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r)))).coeff
          (diagComplMon n T) =
        if σ.supportFinset = T then
          algebraMap K E (χ σ) * ∏ r ∈ T, env (finProdFinEquiv (r, σ r))
        else 0 := by
    rw [map_mul, aeval_C, map_prod, ← Finset.prod_mul_prod_compl σ.supportFinset]
    have hoff : ∏ r ∈ σ.supportFinset,
        aeval (splitAssign V₀ env) (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        C (∏ r ∈ σ.supportFinset, env (finProdFinEquiv (r, σ r))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hnot : finProdFinEquiv (r, σ r) ∉ V₀ := by
        simpa [V₀, mem_cyclicDiag_iff] using Equiv.Perm.mem_supportFinset_iff.mp hr
      simp only [aeval_X, splitAssign, hnot, ↓reduceDIte]
    have hdiag : ∏ r ∈ σ.supportFinsetᶜ,
        aeval (splitAssign V₀ env) (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        monomial (diagComplMon n σ.supportFinset) (1 : E) := by
      calc ∏ r ∈ σ.supportFinsetᶜ, aeval (splitAssign V₀ env)
              (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K)
          = ∏ r ∈ σ.supportFinsetᶜ,
              (X (diagEntry n r) : MvPolynomial {j : Fin (n * n) // j ∈ V₀} E) := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have hfix : σ r = r := Equiv.Perm.notMem_supportFinset_iff.mp (Finset.mem_compl.mp hr)
              have hmem : finProdFinEquiv (r, r) ∈ V₀ := (diagEntry n r).property
              simp only [aeval_X, hfix, splitAssign, hmem, ↓reduceDIte]
              rfl
        _ = ∏ y ∈ σ.supportFinsetᶜ.image (diagEntry n),
              (X y : MvPolynomial {j : Fin (n * n) // j ∈ V₀} E) ^ 1 := by
              rw [Finset.prod_image fun _ _ _ _ h => diagEntry_injective n h]
              simp only [pow_one]
        _ = monomial (diagComplMon n σ.supportFinset) (1 : E) := MvPolynomial.prod_X_pow _ _
    rw [hoff, hdiag,
      IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin (n * n) // j ∈ V₀} E),
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
    simp only [hdeg_eq, eq_comm (a := T)]
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- The unique permutation with support `{a, b}` (`a ≠ b`) is `Equiv.swap a b`. -/
private theorem filter_perm_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = {a, b}) =
      {Equiv.swap a b} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ Equiv.Perm.supportFinset_swap hab⟩
  refine Equiv.Perm.supportFinset_congr (by simp [h, Equiv.Perm.supportFinset_swap hab])
    fun r hr => ?_
  have hmem : σ r ∈ ({a, b} : Finset (Fin n)) :=
    h ▸ Equiv.Perm.apply_mem_supportFinset.mpr (by rwa [h, ← Equiv.Perm.supportFinset_swap hab])
  have hne : σ r ≠ r :=
    Equiv.Perm.mem_supportFinset_iff.mp (by rwa [h, ← Equiv.Perm.supportFinset_swap hab])
  simp only [Equiv.Perm.supportFinset_swap hab, Finset.mem_insert, Finset.mem_singleton] at hr hmem
  rcases hr with rfl | rfl
  · rw [Equiv.swap_apply_left, hmem.resolve_left hne]
  · rw [Equiv.swap_apply_right, hmem.resolve_right hne]

/-- Permutations with support `{a, b, c}` are precisely the two `3`-cycles `(a b c)` and
`(a c b)`. -/
private theorem filter_perm_triple {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = {a, b, c}) =
      {Equiv.swap a b * Equiv.swap b c, Equiv.swap a c * Equiv.swap c b} := by
  have hsupp : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → y ≠ z →
      (Equiv.swap x y * Equiv.swap y z).supportFinset = {x, y, z} :=
    fun hxy hxz hyz => Equiv.Perm.supportFinset_swap_mul_swap (by simp [hxy, hxz, hyz])
  have heq_cyc : ∀ {x y z : Fin n} (σ : Equiv.Perm (Fin n)), x ≠ y → x ≠ z → y ≠ z →
      σ.supportFinset = {x, y, z} → σ x = y → σ = Equiv.swap x y * Equiv.swap y z := by
    intro x y z σ hxy hxz hyz hsup hσx
    have hmem : ∀ r ∈ ({x, y, z} : Finset (Fin n)),
        σ r ∈ ({x, y, z} : Finset (Fin n)) ∧ σ r ≠ r :=
      fun r hr => ⟨hsup ▸ Equiv.Perm.apply_mem_supportFinset.mpr (hsup ▸ hr),
        Equiv.Perm.mem_supportFinset_iff.mp (hsup ▸ hr)⟩
    have hσz : σ z = x := by
      have ⟨hz, hzn⟩ := hmem z (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · exact h
      · exact absurd (σ.injective (h.trans hσx.symm)) hxz.symm
      · exact absurd h hzn
    have hσy : σ y = z := by
      have ⟨hy, hyn⟩ := hmem y (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      exact (hy.resolve_left fun h => hyz (σ.injective (h.trans hσz.symm))).resolve_left hyn
    refine Equiv.Perm.supportFinset_congr (by rw [hsup, hsupp hxy hxz hyz]) fun r hr => ?_
    simp only [hsupp hxy hxz hyz, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · simp [hσx, Equiv.swap_apply_of_ne_of_ne hxy hxz]
    · simp [hσy, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
    · simp [hσz]
  have hset : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by
    ext r
    simp [or_comm]
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsup
    have ha : σ a ∈ ({a, b, c} : Finset (Fin n)) :=
      hsup ▸ Equiv.Perm.apply_mem_supportFinset.mpr (hsup ▸ by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha.resolve_left (Equiv.Perm.mem_supportFinset_iff.mp (hsup ▸ by simp)) with h | h
    · exact Or.inl (heq_cyc σ hab hac hbc hsup h)
    · exact Or.inr (heq_cyc σ hac hab hbc.symm (hsup.trans hset.symm) h)
  · rintro (rfl | rfl)
    · exact hsupp hab hac hbc
    · exact (hsupp hac hab hbc.symm).trans hset

/-- Any formula computing `weightedMatrixPoly K n χ` (`n ≥ 1`) reads at least one main-diagonal
variable, since the `∏_r X_{r, r}` monomial has nonzero coefficient `χ 1 = 1`. -/
private theorem leafSizeIn_cyclicDiag_pos {n : ℕ} [NeZero n] (χ : Equiv.Perm (Fin n) →* K)
    {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      weightedMatrixPoly K n χ) :
    0 < F.leafSizeIn (cyclicDiag n 0) := by
  classical
  by_contra h0
  obtain ⟨a, b, _, _, ha, _, _, hb⟩ := kalorkoti_rep (cyclicDiag n 0) (specOffDiagEnv K n) F
  rw [ha (Nat.eq_zero_of_not_pos h0), map_zero, zero_mul, zero_add] at hb
  have hcoeff := coeff_diagComplMon_weightedMatrixPoly (K := K) n χ ∅
  rw [← hF, eval_splitAssign_eq_aeval, hb, coeff_C] at hcoeff
  have hmon_ne : diagComplMon n ∅ ≠ 0 := fun hzero => by
    have hval := congrArg (fun f => f (diagEntry n 0)) hzero
    simp [diagComplMon, Finsupp.indicator_apply] at hval
  simp only [hmon_ne, ↓reduceIte, Equiv.Perm.supportFinset_eq_empty_iff, Finset.filter_eq',
    Finset.mem_univ, Finset.sum_singleton, Finset.prod_empty, mul_one, map_one] at hcoeff
  exact zero_ne_one hcoeff

/-- Core main-diagonal lower bound: `(n - 1)² ≤ 2 * F.leafSizeIn (cyclicDiag n 0)`. -/
private theorem kalorkoti_mainDiag_ge {n : ℕ} [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (hχ_ne : ∀ σ, χ σ ≠ 0)
    (hχ_three : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      χ (Equiv.swap a b * Equiv.swap b c) = 1)
    {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      weightedMatrixPoly K n χ) :
    (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n 0) := by
  classical
  set V₀ := cyclicDiag n 0
  set E := FractionRing (MvPolynomial (FreeOffDiag n) K)
  set env := specOffDiagEnv K n
  obtain ⟨G, hGcard, hGmem⟩ :=
    kalorkoti_exists_generators (E := E) V₀ env (leafSizeIn_cyclicDiag_pos χ hF)
  set F₀ : IntermediateField K E := IntermediateField.adjoin K (G : Set E)
  have hcoeff_mem (T : Finset (Fin n)) :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.supportFinset = T),
        algebraMap K E (χ σ) * ∏ r ∈ T, env (finProdFinEquiv (r, σ r)) ∈ F₀ := by
    rw [← coeff_diagComplMon_weightedMatrixPoly (K := K) n χ T, ← hF]
    exact hGmem (diagComplMon n T)
  have hpair_mem (a b : Fin n) (hab : a ≠ b) :
      env (finProdFinEquiv (a, b)) * env (finProdFinEquiv (b, a)) ∈ F₀ := by
    have hm := hcoeff_mem {a, b}
    rw [filter_perm_pair hab, Finset.sum_singleton, Finset.prod_pair hab,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hm
    have hne : algebraMap K E (χ (Equiv.swap a b)) ≠ 0 := by simp [hχ_ne]
    simpa [mul_assoc, inv_mul_cancel_left₀ hne] using
      mul_mem (inv_mem (F₀.algebraMap_mem (χ (Equiv.swap a b)))) hm
  have hcol0 (r : Fin n) (hr0 : r ≠ 0) : env (finProdFinEquiv (r, 0)) ∈ F₀ := by
    simpa only [env, specOffDiagEnv_row0 K n hr0, one_mul] using hpair_mem 0 r hr0.symm
  have htriple_mem (i j : Fin n) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
      env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0)) +
        env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0)) ∈ F₀ := by
    have hne12 : Equiv.swap 0 i * Equiv.swap i j ≠ Equiv.swap 0 j * Equiv.swap j i := fun h =>
      hij (by simpa [Equiv.swap_apply_of_ne_of_ne, hi0.symm, hj0.symm] using
        congrArg (fun f : Equiv.Perm (Fin n) => f 0) h)
    have hm := hcoeff_mem {0, i, j}
    rw [filter_perm_triple hi0.symm hj0.symm hij, Finset.sum_pair hne12,
      hχ_three 0 i j hi0.symm hj0.symm hij, hχ_three 0 j i hj0.symm hi0.symm hij.symm,
      map_one, one_mul, one_mul, Finset.prod_insert (by simp [hi0.symm, hj0.symm]),
      Finset.prod_pair hij, Finset.prod_insert (by simp [hi0.symm, hj0.symm]),
      Finset.prod_pair hij] at hm
    simpa [Equiv.swap_apply_of_ne_of_ne, hi0, hi0.symm, hj0, hj0.symm, hij, hij.symm,
      env, specOffDiagEnv_row0, mul_comm] using hm
  have hX_alg : ∀ y : FreeOffDiag n,
      IsAlgebraic F₀ (algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) := by
    rintro ⟨⟨i, j⟩, hij, hi0⟩
    dsimp only at hij hi0
    by_cases hj0 : j = 0
    · subst hj0
      rw [← specOffDiagEnv_free K n hij hi0]
      exact isAlgebraic_algebraMap (⟨_, hcol0 i hi0⟩ : F₀)
    · set u : E := env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0))
      set v : E := env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0))
      have hprod_mem : u * v ∈ F₀ := by
        rw [show u * v = (env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, i))) *
            (env (finProdFinEquiv (i, 0)) * env (finProdFinEquiv (j, 0))) by ring]
        exact mul_mem (hpair_mem i j hij) (mul_mem (hcol0 i hi0) (hcol0 j hj0))
      have hu_alg : IsAlgebraic F₀ u :=
        ⟨Polynomial.X ^ 2 - Polynomial.C ⟨u + v, htriple_mem i j hi0 hj0 hij⟩ * Polynomial.X +
            Polynomial.C ⟨u * v, hprod_mem⟩,
          fun hzero => by simpa [Polynomial.coeff_X_pow] using congrArg (fun p => p.coeff 2) hzero,
          by
            simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
              IntermediateField.algebraMap_apply]
            ring⟩
      have hxj0_ne : env (finProdFinEquiv (j, 0)) ≠ 0 := by
        simp [env, specOffDiagEnv_free K n hj0 hj0]
      simpa [u, env, mul_assoc, mul_inv_cancel₀ hxj0_ne, specOffDiagEnv_free K n hij hi0] using
        hu_alg.mul (isAlgebraic_algebraMap (⟨_, inv_mem (hcol0 j hj0)⟩ : F₀))
  have := IsLocalization.isAlgebraic E (nonZeroDivisors (MvPolynomial (FreeOffDiag n) K))
  have hv := (IsTranscendenceBasis.mvPolynomial (FreeOffDiag n) K).algebraMap_comp (A := E)
  have : Algebra.IsAlgebraic F₀ E := hv.isAlgebraic_iff.mpr hX_alg
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : Algebra.IsAlgebraic (Algebra.adjoin K (G : Set E)) E := .trans _ F₀ E
  have h12 : (((n - 1) ^ 2 : ℕ) : Cardinal) ≤ (G.card : Cardinal) := by
    simpa [Cardinal.mk_fintype, card_freeOffDiag, Cardinal.mk_coe_finset] using
      hv.lift_cardinalMk_eq_trdeg.le.trans
        (Cardinal.lift_le.mpr (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (G : Set E)))
  exact (Nat.cast_le.mp h12).trans hGcard

/-- **Unified Kalorkoti `Ω(n³)` arithmetic formula lower bound** [Kalorkoti][Kalorkoti1985]:
for every field `K`, every `n : ℕ`, and every multiplicative character
`χ : Equiv.Perm (Fin n) →* K`, every division-free arithmetic formula `F` computing
`∑ σ, χ(σ) ∏ r, X_{r, σ r}` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_weightedMatrixPoly_leafSize_ge {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  have hχ_ne (σ : Equiv.Perm (Fin n)) : χ σ ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel, map_one])
  have hχ_three (a b c : Fin n) (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
      χ (Equiv.swap a b * Equiv.swap b c) = 1 := by
    have hsq (u v : Fin n) : χ (Equiv.swap u v) * χ (Equiv.swap u v) = 1 := by
      rw [← map_mul, Equiv.swap_mul_self, map_one]
    rw [← Equiv.swap_mul_swap_mul_swap hbc hab.symm, map_mul, map_mul, map_mul,
      mul_right_comm (χ (Equiv.swap c a)), hsq c a, one_mul, hsq b c]
  by_cases hn3 : 3 ≤ n
  · have : NeZero n := ⟨by omega⟩
    have hdiag (c : Fin n) : (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n c) := by
      let F' : Formula (arithSignature K) (n * n) :=
        Formula.gate₂ .mul rfl
          (Formula.gate (.const (χ (Equiv.addRight (-c)))) Fin.elim0)
          (F.rename (colShiftEquiv n (-c)))
      have hF'eval : F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
          weightedMatrixPoly K n χ := by
        change C (χ (Equiv.addRight (-c))) *
            (F.rename (colShiftEquiv n (-c))).eval
              (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X = _
        have hren : (F.rename (colShiftEquiv n (-c))).eval
            (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
            rename (colShiftEquiv n (-c))
              (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X) := by
          simpa only [Formula.eval_rename, Function.comp_def, rename_X, MvPolynomial.algebraMap_eq]
            using (map_eval_arithFormula (rename (colShiftEquiv n (-c))) F).symm
        have hadd_inv : Equiv.addRight (-c) * Equiv.addRight c = 1 := by
          ext j
          simp
        rw [hren, hF, ← weightedMatrixPoly, rename_weightedMatrixPoly_colShift, ← mul_assoc,
          ← map_mul, ← map_mul, hadd_inv, map_one, map_one, one_mul]
      have hF'leaf : F'.leafSizeIn (cyclicDiag n 0) = F.leafSizeIn (cyclicDiag n c) := by
        simp [F', Formula.gate₂, Formula.leafSizeIn_gate, Fin.sum_univ_two,
          leafSizeIn_rename_colShift]
      exact hF'leaf ▸ kalorkoti_mainDiag_ge χ hχ_ne hχ_three hF'eval
    calc n * (n - 1) ^ 2
        = ∑ _c : Fin n, (n - 1) ^ 2 := by simp
      _ ≤ ∑ c : Fin n, 2 * F.leafSizeIn (cyclicDiag n c) := Finset.sum_le_sum fun c _ => hdiag c
      _ = 2 * ∑ c : Fin n, F.leafSizeIn (cyclicDiag n c) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * F.leafSize :=
          Nat.mul_le_mul_left 2 (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag n))
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · simp
    · simp
    · have hpos := leafSizeIn_cyclicDiag_pos χ hF
      have hle : F.leafSizeIn (cyclicDiag 2 0) ≤ F.leafSize :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 2))).trans
          (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag 2))
      omega

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the determinant**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing `(genericMatrix K n).det`
satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_det_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).det) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  let χ : Equiv.Perm (Fin n) →* K :=
    (Int.castRingHom K).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)
  rw [← weightedMatrixPoly_sign (K := K) n, weightedMatrixPoly] at hF
  exact kalorkoti_weightedMatrixPoly_leafSize_ge χ hF

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the permanent**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing
`(genericMatrix K n).permanent` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_perm_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).permanent) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  rw [← weightedMatrixPoly_one (K := K) n, weightedMatrixPoly] at hF
  exact kalorkoti_weightedMatrixPoly_leafSize_ge (1 : Equiv.Perm (Fin n) →* K) hF

end MatrixLowerBounds

end Cslib.Circuits.Arithmetic
