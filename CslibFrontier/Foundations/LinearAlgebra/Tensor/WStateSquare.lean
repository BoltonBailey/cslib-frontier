/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: `W ⊗ W` and the Coppersmith–Winograd tensor)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.CoppersmithWinograd
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.LevelBlock
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.WState
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The square of the `W` state and the Coppersmith–Winograd tensor `CW_2`

The results of this module are original: they formalize Lemma 5.1 of the unrefereed preprint
[Singh][Singh2026WRate], whose author is the author of this module, and are not taken from a
refereed source.

The tensor square `W ⊗ W = tprod (wState R) (wState R)` lives on `(Fin 2 × Fin 2)³`; index each
party's basis by two bits `ab` and give `e_ab` the Hamming weight `a + b` as its level
(`Cslib.Tensor.wLevel`). Its coefficients are `1` at nine index triples and `0` elsewhere
(`Cslib.Tensor.tprod_wState_eq_ite_mem`): `e₁₁ ⊗ e₀₀ ⊗ e₀₀` with its two permutations and
`e₀₀ ⊗ (e₀₁ ⊗ e₁₀ + e₁₀ ⊗ e₀₁)` with its two cyclic permutations. When `(1 : R) ≠ 0` (that is,
`R` is nontrivial) these nine triples are the support; over the zero ring the support is empty.

1. **Block structure over every semiring.** For every level triple `s`, the block of
   `W ⊗ W` at `s` is carried onto the block of `CW_2` at `s` by a *level-preserving bijection* of
   the basis of each party (`Cslib.Tensor.exists_reindex_levelBlock_tprod_wState`). For the
   single-term levels `(2, 0, 0)` and permutations this is `e₁₁ ↦ e₃`, `e₀₀ ↦ e₀`. For the levels
   `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)` the block of `W ⊗ W` is `e₀₀` times the swap form
   `e₀₁ ⊗ e₁₀ + e₁₀ ⊗ e₀₁`, and the block of `CW_2` is `e₀` times the identity form
   `e₁ ⊗ e₁ + e₂ ⊗ e₂`; exchanging `e₀₁` and `e₁₀` in one of the two level-`1` parties turns the
   first into the second. This is [Singh][Singh2026WRate], Lemma 5.1(1). The lemma gives one
   block at a time, with bijections that depend on the block: when `(1 : R) ≠ 0`, each of the
   three level-`(0, 1, 1)`-type blocks needs the two level-`1` parties it involves to be matched
   with opposite orientations, which no single choice for the three parties achieves. (Over the
   zero ring both tensors vanish and every bijection works.) In the laser
   method whole blocks are zeroed out first; when the surviving blocks use disjoint coordinates
   of each party, the separate maps given here for each of them can be assembled into one map on
   their sum. That assembly is not formalized here.
2. **Global isomorphism.** If `2 ≠ 0` in a field `K` and `i * i = -1`, the map `φ` with
   `φ(e₀₀) = ½ e₀`, `φ(e₀₁) = e₁ + i e₂`, `φ(e₁₀) = e₁ - i e₂`, `φ(e₁₁) = 4 e₃`
   (`Cslib.Tensor.wSquareToCW`), applied to every party, sends `W ⊗ W` to `CW_2`
   (`Cslib.Tensor.restrict_wSquareToCW_tprod_wState`), and its inverse
   `Cslib.Tensor.cwToWSquare` sends `CW_2` back to `W ⊗ W`
   (`Cslib.Tensor.restrict_cwToWSquare_cwTensor_two`). So each is a restriction of the other
   by invertible maps ([Singh][Singh2026WRate], Lemma 5.1(2)). In the `restrict` convention the
   encoders are the transposes `φᵀ` and the decoder is `φ` itself. Both hypotheses are needed for
   this `φ`: over `ZMod 2` with `i = 1` the coefficient at `(0, 0, 3)` is wrong, and over
   `ZMod 5` with `i = 1` the coefficient at `(0, 2, 2)` is wrong.

*Remark.* The hypothesis `i * i = -1` is used by this choice of `φ`. Whether `W ⊗ W` and `CW_2`
are isomorphic over fields without a square root of `-1`, such as `ℝ`, is not addressed here, and
no source for either answer is claimed.

## Main definitions

* `Cslib.Tensor.wLevel`: the Hamming weight `a + b` of the two-bit index `ab`.
* `Cslib.Tensor.wSquareToCW`, `Cslib.Tensor.cwToWSquare`: the change of basis `φ` and its
  inverse, as matrices between `Fin 2 × Fin 2` and `Fin 4`.

## Main results

* `Cslib.Tensor.tprod_wState_eq_ite_mem`: the nine nonzero-coefficient positions of `W ⊗ W`.
* `Cslib.Tensor.exists_reindex_levelBlock_tprod_wState`: block by block, `W ⊗ W` and `CW_2` agree
  up to level-preserving permutations of the bases, over every semiring.
* `Cslib.Tensor.restrict_wSquareToCW_tprod_wState`,
  `Cslib.Tensor.restrict_cwToWSquare_cwTensor_two`, `Cslib.Tensor.wSquareToCW_mul_cwToWSquare`,
  `Cslib.Tensor.cwToWSquare_mul_wSquareToCW`: `(φ ⊗ φ ⊗ φ)(W ⊗ W) = CW_2` with `φ` invertible,
  over a field with `2 ≠ 0` and `i * i = -1`.
* `Cslib.Tensor.isRestriction_cwTensor_two_tprod_wState`,
  `Cslib.Tensor.isRestriction_tprod_wState_cwTensor_two`: `W ⊗ W` and `CW_2` are restrictions of
  each other.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §7, eq. (10), p. 262
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Lemma 5.1 (unrefereed preprint)
-/

public section

namespace Cslib.Tensor

open Matrix

/-! ### The support and the block structure of `W ⊗ W` -/

/-- The level of the two-bit basis index `ab` of a party of `W ⊗ W`: its Hamming weight
`a + b`. -/
@[expose] def wLevel (x : Fin 2 × Fin 2) : ℕ := x.1.val + x.2.val

/-- The coefficients of `W ⊗ W`: `1` when both bit positions carry a term of `W`, else `0`. -/
theorem tprod_wState_apply (R : Type*) [MulZeroOneClass R] (x y z : Fin 2 × Fin 2) :
    tprod (wState R) (wState R) x y z =
      if x.1.val + y.1.val + z.1.val = 1 ∧ x.2.val + y.2.val + z.2.val = 1 then 1 else 0 := by
  simp only [tprod_apply, wState_apply, ite_zero_mul_ite_zero, mul_one]

/-- The coefficients of `W ⊗ W` are `1` at the nine triples `e₁₁ ⊗ e₀₀ ⊗ e₀₀`,
`e₀₀ ⊗ e₁₁ ⊗ e₀₀`, `e₀₀ ⊗ e₀₀ ⊗ e₁₁` and `e₀₀ ⊗ e₀₁ ⊗ e₁₀`, `e₀₀ ⊗ e₁₀ ⊗ e₀₁` with their cyclic
permutations, and `0` elsewhere. When `(1 : R) ≠ 0` (that is, `R` is nontrivial) these nine
triples are the support of `W ⊗ W`; over the zero ring the support is empty. -/
theorem tprod_wState_eq_ite_mem (R : Type*) [MulZeroOneClass R] (x y z : Fin 2 × Fin 2) :
    tprod (wState R) (wState R) x y z =
      if (x, y, z) ∈ ({((1, 1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)),
          ((0, 0), (0, 0), (1, 1)),
          ((0, 0), (0, 1), (1, 0)), ((0, 0), (1, 0), (0, 1)),
          ((1, 0), (0, 0), (0, 1)), ((0, 1), (0, 0), (1, 0)),
          ((0, 1), (1, 0), (0, 0)), ((1, 0), (0, 1), (0, 0))} :
          Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
      then 1 else 0 := by
  rw [tprod_wState_apply]
  exact if_congr (by revert x y z; decide) rfl rfl

/-- The level-preserving bijection `e₀₀ ↦ e₀`, `e₀₁ ↦ e₁`, `e₁₀ ↦ e₂`, `e₁₁ ↦ e₃`:
`finProdFinEquiv`, `(a, b) ↦ 2 a + b`. -/
private def wIdx : Fin 2 × Fin 2 ≃ Fin (2 + 2) := finProdFinEquiv

/-- The level-preserving bijection `e₀₀ ↦ e₀`, `e₀₁ ↦ e₂`, `e₁₀ ↦ e₁`, `e₁₁ ↦ e₃`: `wIdx` after
exchanging the two bits. -/
private def wIdxSwap : Fin 2 × Fin 2 ≃ Fin (2 + 2) := (Equiv.prodComm _ _).trans wIdx

private theorem cwLevel_wIdx (x : Fin 2 × Fin 2) : cwLevel (wIdx x) = wLevel x := by
  revert x; decide

private theorem cwLevel_wIdxSwap (x : Fin 2 × Fin 2) : cwLevel (wIdxSwap x) = wLevel x :=
  (cwLevel_wIdx x.swap).trans (Nat.add_comm _ _)

/-- Off the level `(1, 1, 0)`, exchanging `e₀₁` and `e₁₀` in the third party matches `W ⊗ W` with
`CW_2`. -/
private theorem reindex_tprod_wState_of_ne (R : Type*) [MulZeroOneClass R] (x y z : Fin (2 + 2))
    (h : (cwLevel x, cwLevel y, cwLevel z) ≠ (1, 1, 0)) :
    reindex wIdx wIdx wIdxSwap (tprod (wState R) (wState R)) x y z = cwTensor R 2 x y z := by
  rw [reindex_apply, tprod_wState_apply, cwTensor_apply]
  exact if_congr (by revert x y z; decide) rfl rfl

/-- At the level `(1, 1, 0)`, exchanging `e₀₁` and `e₁₀` in the second party matches `W ⊗ W`
with `CW_2`. -/
private theorem reindex_tprod_wState_of_eq (R : Type*) [MulZeroOneClass R] (x y z : Fin (2 + 2))
    (h : (cwLevel x, cwLevel y, cwLevel z) = (1, 1, 0)) :
    reindex wIdx wIdxSwap wIdx (tprod (wState R) (wState R)) x y z = cwTensor R 2 x y z := by
  rw [reindex_apply, tprod_wState_apply, cwTensor_apply]
  exact if_congr (by revert x y z; decide) rfl rfl

/-- **Block structure of `W ⊗ W`** ([Singh][Singh2026WRate], Lemma 5.1(1)), over every
`MulZeroOneClass`, in particular every semiring. For each level triple `s`, there are
bijections `e₁`, `e₂`, `e₃` from the two-bit basis of each party onto the basis of `CW_2`, each
carrying the Hamming weight `wLevel` to the level `cwLevel`, that map the block of `W ⊗ W` at
`s` onto the block of `CW_2` at `s`. So the single-term blocks of the two tensors match, and
each level-`(0, 1, 1)`-type block of `W ⊗ W`, `e₀₀` times the swap form on `⟨e₀₁, e₁₀⟩`, is a
permuted copy of `e₀` times the identity form `e₁ ⊗ e₁ + e₂ ⊗ e₂`. The bijections depend on
`s`: when `(1 : R) ≠ 0` no single choice serves all three level-`(0, 1, 1)`-type blocks (over the
zero ring both tensors vanish). -/
theorem exists_reindex_levelBlock_tprod_wState (R : Type*) [MulZeroOneClass R]
    (s : ℕ × ℕ × ℕ) :
    ∃ e₁ e₂ e₃ : Fin 2 × Fin 2 ≃ Fin (2 + 2),
      (∀ x, cwLevel (e₁ x) = wLevel x) ∧ (∀ x, cwLevel (e₂ x) = wLevel x) ∧
        (∀ x, cwLevel (e₃ x) = wLevel x) ∧
        reindex e₁ e₂ e₃ (levelBlock wLevel wLevel wLevel s (tprod (wState R) (wState R))) =
          levelBlock cwLevel cwLevel cwLevel s (cwTensor R 2) := by
  by_cases hs : s = (1, 1, 0)
  · refine ⟨wIdx, wIdxSwap, wIdx, cwLevel_wIdx, cwLevel_wIdxSwap, cwLevel_wIdx, ?_⟩
    funext x y z
    simp only [reindex_apply, levelBlock_apply]
    rw [← cwLevel_wIdx, ← cwLevel_wIdxSwap, ← cwLevel_wIdx, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    split_ifs with h
    · exact reindex_tprod_wState_of_eq R x y z (h.trans hs)
    · rfl
  · refine ⟨wIdx, wIdx, wIdxSwap, cwLevel_wIdx, cwLevel_wIdx, cwLevel_wIdxSwap, ?_⟩
    funext x y z
    simp only [reindex_apply, levelBlock_apply]
    rw [← cwLevel_wIdx, ← cwLevel_wIdx, ← cwLevel_wIdxSwap, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    split_ifs with h
    · exact reindex_tprod_wState_of_ne R x y z (h ▸ hs)
    · rfl

/-! ### The global isomorphism when `2 ≠ 0` and `√(-1)` exists -/

variable {K : Type*} [Field K]

/-- The change of basis `φ` of [Singh][Singh2026WRate], Lemma 5.1(2), as the matrix whose column
`ab` is `φ(e_ab)`: `φ(e₀₀) = ½ e₀`, `φ(e₀₁) = e₁ + i e₂`, `φ(e₁₀) = e₁ - i e₂`, `φ(e₁₁) = 4 e₃`. -/
@[expose] def wSquareToCW (i : K) : Matrix (Fin 4) (Fin 2 × Fin 2) K :=
  Matrix.of fun r x =>
    if x = (0, 0) then (if r = 0 then 2⁻¹ else 0)
    else if x = (1, 1) then (if r = 3 then 4 else 0)
    else if r = 1 then 1
    else if r = 2 then (if x = (0, 1) then i else -i)
    else 0

/-- The inverse of `wSquareToCW i` when `2 ≠ 0` and `i * i = -1`, as the matrix whose column `r`
is `φ⁻¹(e_r)`: `e₀ ↦ 2 e₀₀`, `e₁ ↦ ½ (e₀₁ + e₁₀)`, `e₂ ↦ -(i / 2) (e₀₁ - e₁₀)`,
`e₃ ↦ ¼ e₁₁`. -/
@[expose] def cwToWSquare (i : K) : Matrix (Fin 2 × Fin 2) (Fin 4) K :=
  Matrix.of fun x r =>
    if x = (0, 0) then (if r = 0 then 2 else 0)
    else if x = (1, 1) then (if r = 3 then 4⁻¹ else 0)
    else if r = 1 then 2⁻¹
    else if r = 2 then (if x = (0, 1) then -(i * 2⁻¹) else i * 2⁻¹)
    else 0

/-- `cwToWSquare i` is a right inverse of `wSquareToCW i` when `2 ≠ 0` and `i * i = -1`. -/
theorem wSquareToCW_mul_cwToWSquare {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    wSquareToCW i * cwToWSquare i = 1 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  ext r s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, wSquareToCW,
    cwToWSquare, Matrix.of_apply, Matrix.one_apply]
  fin_cases r <;> fin_cases s <;> grind

/-- `cwToWSquare i` is also a left inverse of `wSquareToCW i`: both are square up to the
reindexing `finProdFinEquiv`, so a one-sided inverse is two-sided. -/
theorem cwToWSquare_mul_wSquareToCW {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    cwToWSquare i * wSquareToCW i = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv finProdFinEquiv.symm).mp (wSquareToCW_mul_cwToWSquare h2 hi)

/-- **`(φ ⊗ φ ⊗ φ)(W ⊗ W) = CW_2`** ([Singh][Singh2026WRate], Lemma 5.1(2)) over a field with
`2 ≠ 0` and `i * i = -1`. In the `restrict` convention the two input legs are encoded by the
transpose of `φ = wSquareToCW i` and the output leg is decoded by `φ`, so every coefficient is
`CW_2 r s t = ∑ φ r x * φ s y * φ t z * (W ⊗ W) x y z`. -/
theorem restrict_wSquareToCW_tprod_wState {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    restrict (wSquareToCW i)ᵀ (wSquareToCW i)ᵀ (wSquareToCW i) (tprod (wState K) (wState K)) =
      cwTensor K 2 := by
  funext r s t
  simp only [restrict, Fintype.sum_prod_type, Fin.sum_univ_two, tprod_wState_apply,
    Matrix.transpose_apply]
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    simp only [wSquareToCW, cwTensor_apply, of_apply, Prod.mk.injEq, Fin.isValue, Fin.reduceEq,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.zero_mod,
      Nat.reduceAdd, Nat.reduceLeDiff, Nat.ofNat_pos, lt_self_iff_false, zero_le, Std.le_refl,
      OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
      one_ne_zero, zero_ne_one, and_false, and_self, and_true, or_false, or_self, or_true,
      ↓reduceIte, add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul, mul_neg, neg_mul,
      neg_neg, neg_zero, add_neg_cancel, neg_add_cancel] <;>
    grind

/-- The inverse change of basis sends `CW_2` back to `W ⊗ W`. -/
theorem restrict_cwToWSquare_cwTensor_two {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    restrict (cwToWSquare i)ᵀ (cwToWSquare i)ᵀ (cwToWSquare i) (cwTensor K 2) =
      tprod (wState K) (wState K) := by
  rw [← restrict_wSquareToCW_tprod_wState h2 hi, restrict_restrict, ← Matrix.transpose_mul,
    cwToWSquare_mul_wSquareToCW h2 hi, Matrix.transpose_one, restrict_one]

/-- `CW_2` is a restriction of `W ⊗ W` over a field with `2 ≠ 0` and `i * i = -1`. -/
theorem isRestriction_cwTensor_two_tprod_wState {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    IsRestriction (cwTensor K 2) (tprod (wState K) (wState K)) :=
  ⟨_, _, _, restrict_wSquareToCW_tprod_wState h2 hi⟩

/-- `W ⊗ W` is a restriction of `CW_2` over a field with `2 ≠ 0` and `i * i = -1`. -/
theorem isRestriction_tprod_wState_cwTensor_two {i : K} (h2 : (2 : K) ≠ 0) (hi : i * i = -1) :
    IsRestriction (tprod (wState K) (wState K)) (cwTensor K 2) :=
  ⟨_, _, _, restrict_cwToWSquare_cwTensor_two h2 hi⟩

/-! ### Instances -/

-- Over `ZMod 5`, `2 ≠ 0` and `2 * 2 = -1`, so `W ⊗ W` and `CW_2` are restrictions of each other.
private example :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsRestriction (cwTensor (ZMod 5) 2) (tprod (wState (ZMod 5)) (wState (ZMod 5))) ∧
      IsRestriction (tprod (wState (ZMod 5)) (wState (ZMod 5))) (cwTensor (ZMod 5) 2) := by
  intro _
  exact ⟨isRestriction_cwTensor_two_tprod_wState (i := (2 : ZMod 5)) (by decide) (by decide),
    isRestriction_tprod_wState_cwTensor_two (i := (2 : ZMod 5)) (by decide) (by decide)⟩

-- The block structure holds in characteristic `2`, where the hypothesis `2 ≠ 0` fails.
private example :
    ∃ e₁ e₂ e₃ : Fin 2 × Fin 2 ≃ Fin (2 + 2),
      (∀ x, cwLevel (e₁ x) = wLevel x) ∧ (∀ x, cwLevel (e₂ x) = wLevel x) ∧
        (∀ x, cwLevel (e₃ x) = wLevel x) ∧
        reindex e₁ e₂ e₃ (levelBlock wLevel wLevel wLevel (0, 1, 1)
            (tprod (wState (ZMod 2)) (wState (ZMod 2)))) =
          levelBlock cwLevel cwLevel cwLevel (0, 1, 1) (cwTensor (ZMod 2) 2) :=
  exists_reindex_levelBlock_tprod_wState (ZMod 2) (0, 1, 1)

-- The `(0, 1, 1)` block of `W ⊗ W` is not zero: it contains `e₀₀ ⊗ e₀₁ ⊗ e₁₀`.
private example :
    levelBlock wLevel wLevel wLevel (0, 1, 1) (tprod (wState ℕ) (wState ℕ)) (0, 0) (0, 1) (1, 0) =
      1 := by
  rw [levelBlock_apply]
  decide

-- Boundary: without `2 ≠ 0` the displayed `φ` fails, at `(0, 0, 3)` over `ZMod 2` with `i = 1`.
private example :
    restrict (wSquareToCW (1 : ZMod 2))ᵀ (wSquareToCW (1 : ZMod 2))ᵀ (wSquareToCW (1 : ZMod 2))
        (tprod (wState (ZMod 2)) (wState (ZMod 2))) 0 0 3 ≠ cwTensor (ZMod 2) 2 0 0 3 := by
  rw [cwTensor_apply]
  decide

-- Boundary: without `i * i = -1` the displayed `φ` fails, at `(0, 2, 2)` over `ZMod 5` with
-- `i = 1`.
private example :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    restrict (wSquareToCW (1 : ZMod 5))ᵀ (wSquareToCW (1 : ZMod 5))ᵀ (wSquareToCW (1 : ZMod 5))
        (tprod (wState (ZMod 5)) (wState (ZMod 5))) 0 2 2 ≠ cwTensor (ZMod 5) 2 0 2 2 := by
  intro _
  simp only [restrict, wSquareToCW, Fin.isValue, transpose_apply, of_apply, ↓reduceIte,
    Fin.reduceEq, zero_ne_one, ite_self, mul_ite, mul_zero, mul_one, mul_neg, tprod_apply,
    wState_apply, Fintype.sum_prod_type, Prod.mk.injEq, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, add_zero, and_true, and_false, Nat.mod_succ, Nat.add_eq_right,
    Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, zero_add, neg_zero, cwTensor_apply,
    Nat.reduceAdd, Nat.reduceMod, Order.lt_two_iff, zero_le, Std.le_refl, and_self,
    OfNat.ofNat_ne_zero, lt_self_iff_false, Nat.reduceEqDiff, OfNat.zero_ne_ofNat, or_self,
    or_false, ne_eq]
  rw [← neg_add, ← two_mul, mul_inv_cancel₀ (by decide)]
  decide

end Cslib.Tensor
