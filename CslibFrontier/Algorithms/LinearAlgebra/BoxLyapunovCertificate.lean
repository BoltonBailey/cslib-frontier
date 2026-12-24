/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RowMatrix
public import CslibFrontier.Algorithms.LinearAlgebra.SparseLDLCertificate
public import CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov
public import CslibFrontier.Foundations.Data.KernelForce
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Kernel-checked stability for a box of constant gains

An exact rational checker for the certificate conditions `ParametricLoop.IsLyapunov` of
`CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov`: a linear system with `n`
states is exponentially stable for **every** value of `m` constant gains in given intervals. The
certificate `Cslib.LinearAlgebra.BoxLyapunovCert` consists of a symmetric matrix `P`, a coefficient
`l` of either sign and a multiplier `τ ≥ 0` per gain, and `LDLᵀ` witnesses for two matrices: the
energy, of size `n`, and the decay, of size `n + m`. The `2 ^ m` vertices of the box are not
visited.

The two matrices are not part of the certificate. The checker computes them from the rows of the
system, `P`, `l`, `τ` and the ranges, as sums of products of linear forms: a quadratic form
`2 Σ (J ξ) (K ξ)` (`Cslib.LinearAlgebra.FormProduct`) is negative definite when
`-(Jᵀ K + Kᵀ J) ≻ 0`, and `FormProduct.checkNeg` computes this matrix in integers, as
`Cslib.LinearAlgebra.scaledLyapunovResidual` does for a single Lyapunov inequality.

## Rounded witnesses

`BoxLyapunovCert.energyRem` and `BoxLyapunovCert.decayRem` are remainders `R`: the witness is
checked as an exact factorization of `M - R`, and `R` as diagonally dominant with a nonnegative
diagonal (`Cslib.LinearAlgebra.ddGo`), hence positive semidefinite, as for
`Cslib.LinearAlgebra.EnvLDLCert`. An untrusted tool factors a slightly smaller matrix in floating
point, rounds the factors to short dyadic numbers and lists the exact remainder. With `R = []` the
factorization is exact.

## Kernel cost

The checks are matrix products of size `n + m` and two `LDLᵀ` checks. The kernel substitutes
unevaluated terms, so a matrix that is read many times is evaluated many times;
`Cslib.forceRat` and its companions pass numbers on as literals, and `checkNeg` uses
them between its steps.

## What a rejection means

A rejected certificate says nothing about the system: `P`, `l`, `τ` or a witness may be wrong, and a
box may have no certificate although every gain vector in it gives a stable system.

## Main definitions

* `Cslib.LinearAlgebra.FormProduct`, `Cslib.LinearAlgebra.FormProduct.checkNeg`: a step of the
  checker, public because the kernel has to unfold it.
* `Cslib.LinearAlgebra.GainRange`, `Cslib.LinearAlgebra.BoxLyapunovCert.boxRanges`,
  `Cslib.LinearAlgebra.RatLTI.parametricLoop`.
* `Cslib.LinearAlgebra.BoxLyapunovCert`, `Cslib.LinearAlgebra.BoxLyapunovCert.check`.

## Main results

* `Cslib.LinearAlgebra.BoxLyapunovCert.isLyapunov_of_check`: soundness. With
  `ParametricLoop.IsLyapunov.isUnit` and `ParametricLoop.IsLyapunov.exists_norm_le_exp` it gives
  well-posedness and uniform exponential decay on the box.
* `Cslib.LinearAlgebra.BoxLyapunovCert.exists_check`: completeness for given `P`, `l` and `τ`.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib (ParametricLoop)

namespace Cslib.LinearAlgebra

/-! ### Quadratic forms given by products of linear forms -/

/-- A product of two linear forms, given by the coefficients of its factors. -/
structure FormProduct where
  /-- The coefficients of the first factor. -/
  left : List ℚ
  /-- The coefficients of the second factor. -/
  right : List ℚ

/-- The value at `ξ` of the linear form with coefficients `r`, padded with zeros. -/
private noncomputable def formEval {N : ℕ} (r : List ℚ) (ξ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, ((r.getD j 0 : ℚ) : ℝ) * ξ j

namespace FormProduct

/-- The rows of `-(Jᵀ K + Kᵀ J)` for the matrices `J` and `K` of the first and the second factors,
computed in integers: the matrix of the quadratic form `-2 Σ (J ξ) (K ξ)` in `N` variables. -/
private def negRows (N : ℕ) (L : List FormProduct) : List (List ℚ) :=
  let J := L.map left
  let K := L.map right
  let s := denLcm J.flatten
  let t := denLcm K.flatten
  let Z : List (List ℤ) := rowsMul N L.length N
    (ListMatrix.transpose N (J.map (scaleRow s))) (K.map (scaleRow t))
  rowsMap₂ (fun x y => mkRat (-(x + y)) (s * t)) N N Z (ListMatrix.transpose N Z)

/-- Whether `c` and the remainder `R` certify that `Σ (J ξ) (K ξ)` is negative for `ξ ≠ 0`: `R` is
diagonally dominant and `c` factors `-(Jᵀ K + Kᵀ J) - R` with positive pivots. The intermediate rows
are evaluated once. -/
@[expose] def checkNeg (N : ℕ) (L : List FormProduct) (c : LDLCert) (R : List (List ℚ)) : Bool :=
  ddGo 0 (R.map (toSparseFrom 0)) &&
  forceList (forceList forceRat) (L.map left) fun J =>
  forceList (forceList forceRat) (L.map right) fun K =>
  forceNat (denLcm J.flatten) fun s => forceNat (denLcm K.flatten) fun t =>
  forceList (forceList forceInt) (J.map (scaleRow s)) fun J' =>
  forceList (forceList forceInt) (K.map (scaleRow t)) fun K' =>
  forceList (forceList forceInt) (rowsMul N L.length N (ListMatrix.transpose N J') K') fun Z =>
  forceList (forceList forceRat) (rowsMap₂ (· - ·) N N
    (rowsMap₂ (fun x y => mkRat (-(x + y)) (s * t)) N N Z (ListMatrix.transpose N Z)) R)
    (c.checkPosDef N)

/-- The check, without the evaluation order. -/
private theorem checkNeg_eq (N : ℕ) (L : List FormProduct) (c : LDLCert) (R : List (List ℚ)) :
    checkNeg N L c R = (ddGo 0 (R.map (toSparseFrom 0)) &&
      c.checkPosDef N (rowsMap₂ (· - ·) N N (negRows N L) R)) := by
  simp only [checkNeg, forceNat_eq, forceList_eq (forceList_eq forceRat_eq),
    forceList_eq (forceList_eq forceInt_eq)]
  rfl

variable {N : ℕ} {L : List FormProduct}

private theorem ofLists_negRows :
    ofLists N N (negRows N L) = -((ofLists L.length N (L.map left))ᵀ *
      ofLists L.length N (L.map right) + (ofLists L.length N (L.map right))ᵀ *
        ofLists L.length N (L.map left)) := by
  set J := L.map left
  set K := L.map right
  set s := denLcm J.flatten with hs
  set t := denLcm K.flatten with ht
  have hJ := map_ofLists_scaleRow (m := L.length) (n := N) (A := J) fun _ => den_dvd_denLcm
  have hK := map_ofLists_scaleRow (m := L.length) (n := N) (A := K) fun _ => den_dvd_denLcm
  rw [← hs] at hJ
  rw [← ht] at hK
  have hst : ((s : ℚ) * t) ≠ 0 := by
    have := denLcm_pos J.flatten
    have := denLcm_pos K.flatten
    positivity
  have hZ : (ofLists N N (rowsMul N L.length N (ListMatrix.transpose N (J.map (scaleRow s)))
      (K.map (scaleRow t)))).map ((↑) : ℤ → ℚ) =
      ((s : ℚ) * t) • ((ofLists L.length N J)ᵀ * ofLists L.length N K) := by
    rw [ofLists_rowsMul, ofLists_transpose, Matrix.map_mul_intCast, transpose_map, hJ, hK,
      transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j
  have h₁ := congrFun (congrFun hZ i) j
  have h₂ := congrFun (congrFun hZ j) i
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul] at h₁ h₂
  change ofLists N N (rowsMap₂ (fun x y => mkRat (-(x + y)) (s * t)) N N _ _) i j = _
  rw [ofLists_rowsMap₂, of_apply, ofLists_transpose, transpose_apply, Rat.mkRat_eq_div]
  push_cast
  rw [h₁, h₂]
  have h₃ : ((ofLists L.length N K)ᵀ * ofLists L.length N J) i j =
      ((ofLists L.length N J)ᵀ * ofLists L.length N K) j i := by
    rw [← transpose_apply (_ * _), transpose_mul, transpose_transpose]
  rw [Matrix.neg_apply, Matrix.add_apply, h₃]
  rw [← mul_add, neg_div, mul_div_cancel_left₀ _ hst]

private theorem mulVec_ofLists_apply {p : ℕ} (J : List (List ℚ)) (ξ : Fin N → ℝ) (i : Fin p) :
    ((ofLists p N J).map ((↑) : ℚ → ℝ) *ᵥ ξ) i = formEval (J.getD i []) ξ := by
  simp [mulVec, dotProduct, formEval, ofLists_apply, ofList_apply]

private theorem quad_negRows (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ (ofLists N N (negRows N L)).map ((↑) : ℚ → ℝ) *ᵥ ξ =
      -(2 * (L.map fun p => formEval p.left ξ * formEval p.right ξ).sum) := by
  have key : ∀ J K : Matrix (Fin L.length) (Fin N) ℝ,
      ξ ⬝ᵥ (Jᵀ * K) *ᵥ ξ = J *ᵥ ξ ⬝ᵥ K *ᵥ ξ := fun J K => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [ofLists_negRows, Matrix.map_neg _ Rat.cast_neg, Matrix.map_add _ Rat.cast_add,
    Matrix.map_mul_ratCast, Matrix.map_mul_ratCast, transpose_map, transpose_map, neg_mulVec,
    add_mulVec, dotProduct_neg, dotProduct_add, key, key, dotProduct_comm (_ *ᵥ ξ), ← two_mul]
  congr 2
  rw [dotProduct_comm, dotProduct, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < L.length := by simpa using h₁
  simp [mulVec_ofLists_apply, List.getD_eq_getElem?_getD]

/-- An accepted check proves the form negative off the origin. -/
private theorem sum_neg_of_checkNeg {c : LDLCert} {R : List (List ℚ)} (h : checkNeg N L c R = true)
    {ξ : Fin N → ℝ} (hξ : ξ ≠ 0) :
    (L.map fun p => formEval p.left ξ * formEval p.right ξ).sum < 0 := by
  rw [checkNeg_eq, Bool.and_eq_true] at h
  obtain ⟨hR, hc⟩ := h
  have hsub : ofLists N N (rowsMap₂ (· - ·) N N (negRows N L) R) =
      ofLists N N (negRows N L) - ofLists N N R := by
    rw [ofLists_rowsMap₂]; rfl
  have hM : (ofLists N N (negRows N L))ᵀ = ofLists N N (negRows N L) := by
    rw [ofLists_negRows]
    simp only [transpose_neg, transpose_add, transpose_mul, transpose_transpose, add_comm]
  have hsymm := (transpose_eq_self_iff (isShape_rowsMap₂ _ _ _ _ _)).1
    (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hc).1).1)
  rw [hsub, transpose_sub, hM, sub_right_inj] at hsymm
  have hpd := c.posDef_of_checkPosDef hc
  rw [hsub, Matrix.map_sub _ Rat.cast_sub] at hpd
  have hRp : ((ofLists N N R).map ((↑) : ℚ → ℝ)).PosSemidef := by
    have := posSemidef_of_ddGo (n := N) (by rw [ofSparse_toSparse, hsymm]) hR
    rwa [ofSparse_toSparse] at this
  have := (hpd.add_posSemidef hRp).dotProduct_mulVec_pos hξ
  rw [sub_add_cancel, star_trivial, quad_negRows] at this
  linarith

/-- If the form is negative off the origin, some witness is accepted with the remainder `[]`. -/
private theorem exists_checkNeg (h : ∀ ξ : Fin N → ℝ, ξ ≠ 0 →
    (L.map fun p => formEval p.left ξ * formEval p.right ξ).sum < 0) :
    ∃ c, checkNeg N L c [] = true := by
  have hsub : ofLists N N (rowsMap₂ (· - ·) N N (negRows N L) []) = ofLists N N (negRows N L) := by
    rw [ofLists_rowsMap₂]
    ext i j
    simp [ofLists_apply, ofList_apply]
  obtain ⟨c, hc⟩ := (LDLCert.exists_checkPosDef_iff (n := N)
    (rows := rowsMap₂ (· - ·) N N (negRows N L) [])).2 ⟨isShape_rowsMap₂ _ _ _ _ _, by
      rw [hsub]
      refine .of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ofLists_negRows]
        simp only [transpose_neg, transpose_add, transpose_mul, transpose_transpose, add_comm]
      · rw [star_trivial, quad_negRows]
        linarith [h ξ hξ]⟩
  exact ⟨c, by rw [checkNeg_eq, hc]; rfl⟩

variable {n m : ℕ}

/-- The coefficients of the linear form `f x + g w` in the variables `(x, w)`. -/
@[expose] def pairRow (f : Fin n → ℚ) (g : Fin m → ℚ) : List ℚ := List.ofFn f ++ List.ofFn g

/-- The coefficients of `c (u x + v w) + d w k` in the variables `(x, w)`. -/
@[expose] def channelRow (u : Fin n → ℚ) (v : Fin m → ℚ) (k : Fin m) (c d : ℚ) : List ℚ :=
  pairRow (fun j => c * u j) fun j => c * v j + if j = k then d else 0

end FormProduct

/-! ### Certificates for a box of gains -/

/-- A channel of a parametric loop with a constant but unknown gain between two rationals. -/
structure GainRange where
  /-- Whether the gain multiplies the derivative of the output instead of the output. -/
  rate : Bool
  /-- The least gain. -/
  lo : ℚ
  /-- The greatest gain. -/
  hi : ℚ

instance : Inhabited GainRange := ⟨⟨false, 0, 0⟩⟩

/-- **A certificate of stability for a box of constant gains**: the data `P`, `l`, `τ` of
`ParametricLoop.IsLyapunov` and witnesses for its two inequalities. -/
structure BoxLyapunovCert where
  /-- The rows of `P`. -/
  P : List (List ℚ)
  /-- The coefficients `l`, one per gain, of either sign; missing entries are `0`. -/
  storage : List ℚ
  /-- The multipliers `τ ≥ 0` of the ranges, one per gain; missing entries are `0`. -/
  mult : List ℚ
  /-- The `LDLᵀ` witness for the energy form. -/
  energy : LDLCert
  /-- The remainder of the energy witness, `[]` for an exact factorization. -/
  energyRem : List (List ℚ)
  /-- The `LDLᵀ` witness for the negated decay form, in the `n + m` variables `(x, w)`. -/
  decay : LDLCert
  /-- The remainder of the decay witness, `[]` for an exact factorization. -/
  decayRem : List (List ℚ)

instance : Inhabited BoxLyapunovCert := ⟨⟨[], [], [], ⟨[], []⟩, [], ⟨[], []⟩, []⟩⟩

namespace RatLTI

open FormProduct (pairRow channelRow)

variable {n m : ℕ} (G : RatLTI n m m) (R : List GainRange)

/-- The real parametric loop of the system `G`, whose `m` outputs are fed back to its `m` inputs
through constant gains; `R` gives the kinds of the channels. -/
@[expose] noncomputable def parametricLoop : ParametricLoop (Fin n) (Fin m) :=
  { G.toSystem with rate := fun k => (R.getD k default).rate }

/-- The products whose sum is `-1/2` times the energy form. -/
@[expose] def energyProducts (P : List (List ℚ)) (l : List ℚ) : List FormProduct :=
  (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin n => -(1 / 2) * rowsEntry P i j,
      List.ofFn fun j : Fin n => if j = i then 1 else 0⟩) ++
    List.ofFn fun k : Fin m =>
      let r := R.getD k default
      let μ := ParametricLoop.storageBound r.rate (rowsEntry G.D k k) (l.getD k 0) r.lo r.hi
      ⟨List.ofFn fun j : Fin n => -(μ / 2) * rowsEntry G.C k j,
        List.ofFn fun j : Fin n => rowsEntry G.C k j⟩

/-- The products whose sum is `1/2` times the decay form. -/
@[expose] def decayProducts (P : List (List ℚ)) (l τ : List ℚ) : List FormProduct :=
  let CA := rowsMul m n n G.C G.A
  let CB := rowsMul m n m G.C G.B
  (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin n => rowsEntry P i j,
      pairRow (fun j : Fin n => rowsEntry G.A i j) fun j : Fin m => rowsEntry G.B i j⟩) ++
    ((List.ofFn fun k : Fin m =>
      let r := R.getD k default
      let u : Fin n → ℚ := fun j => bif r.rate then rowsEntry CA k j else rowsEntry G.C k j
      let v : Fin m → ℚ := fun j => bif r.rate then rowsEntry CB k j else rowsEntry G.D k j
      ⟨channelRow u v k (τ.getD k 0 / 2 * r.lo) (-(τ.getD k 0 / 2)),
        channelRow u v k (-r.hi) 1⟩) ++
    List.ofFn fun k : Fin m =>
      ⟨pairRow (fun _ : Fin n => 0) fun j => if j = k then l.getD k 0 else 0,
        bif l.getD k 0 == 0 then [] else bif (R.getD k default).rate then
          List.ofFn fun j : Fin n => rowsEntry G.C k j
        else pairRow (fun j : Fin n => rowsEntry CA k j) fun j : Fin m => rowsEntry CB k j⟩)

end RatLTI

namespace BoxLyapunovCert

variable {n m : ℕ} (c : BoxLyapunovCert) (G : RatLTI n m m) (R : List GainRange)

/-- **The checker**: `P` is symmetric, the multipliers are nonnegative, a channel of the first kind
with `l ≠ 0` has only its own feedthrough `d`, with `lo * d < 1` and `hi * d < 1`, and the witnesses
are accepted for the two forms, which are recomputed. `R` should list one range per gain: a missing
one is read as the range `[0, 0]` of the first kind, and further ones are ignored. A range with
`lo > hi` contains no gain, and an accepted certificate then says nothing. -/
@[expose] def check : Bool :=
  ListMatrix.transpose n c.P == c.P &&
    ((List.finRange m).all fun k =>
      let r := R.getD k default
      decide (0 ≤ c.mult.getD k 0) && (c.storage.getD k 0 == 0 || r.rate ||
        ((List.finRange m).all fun j => decide (j = k) || rowsEntry G.D k j == 0) &&
          decide (r.lo * rowsEntry G.D k k < 1) && decide (r.hi * rowsEntry G.D k k < 1))) &&
    FormProduct.checkNeg n (G.energyProducts R c.P c.storage) c.energy c.energyRem &&
    FormProduct.checkNeg (n + m) (G.decayProducts R c.P c.storage c.mult) c.decay c.decayRem

end BoxLyapunovCert

namespace RatLTI

open FormProduct (pairRow channelRow)

variable {n m : ℕ} {G : RatLTI n m m} {R : List GainRange}

private theorem formEval_ofFn (f : Fin n → ℚ) (x : Fin n → ℝ) :
    formEval (List.ofFn f) x = ∑ j, (f j : ℝ) * x j := by
  simp [formEval, List.getD_eq_getElem?_getD]

private theorem formEval_pairRow (f : Fin n → ℚ) (g : Fin m → ℚ) (x : Fin n → ℝ)
    (w : Fin m → ℝ) :
    formEval (pairRow f g) (Fin.append x w) = ∑ j, (f j : ℝ) * x j + ∑ j, (g j : ℝ) * w j := by
  rw [formEval, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · simp [pairRow, List.getD_eq_getElem?_getD, List.getElem?_append]
  · simp [pairRow, List.getD_eq_getElem?_getD]

private theorem formEval_channelRow (u : Fin n → ℚ) (v : Fin m → ℚ) (k : Fin m) (c d : ℚ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    formEval (channelRow u v k c d) (Fin.append x w) =
      c * (∑ j, (u j : ℝ) * x j + ∑ j, (v j : ℝ) * w j) + d * w k := by
  have : ∀ j, ((if j = k then d else 0 : ℚ) : ℝ) * w j = if j = k then (d : ℝ) * w k else 0 :=
    fun j => by split_ifs with h <;> simp [h]
  rw [channelRow, formEval_pairRow]
  simp only [Rat.cast_add, Rat.cast_mul, add_mul, this, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem formEval_ofFn_append (f : Fin n → ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    formEval (List.ofFn f) (Fin.append x w) = ∑ j, (f j : ℝ) * x j := by
  rw [formEval, Fin.sum_univ_add]
  simp [List.getD_eq_getElem?_getD]

private theorem formEval_nil (ξ : Fin n → ℝ) : formEval [] ξ = 0 := by simp [formEval]

private theorem sum_rowsEntry {p q : ℕ} (M : List (List ℚ)) (i : Fin p) (x : Fin q → ℝ) :
    ∑ j : Fin q, (rowsEntry M i j : ℝ) * x j = ((ofLists p q M).map ((↑) : ℚ → ℝ) *ᵥ x) i := by
  simp [rowsEntry, mulVec, dotProduct, ofLists_apply, ofList_apply]

private theorem sum_rowsEntry_mul (M N : List (List ℚ)) {q : ℕ} (k : Fin m) (x : Fin q → ℝ) :
    ∑ j : Fin q, (rowsEntry (rowsMul m n q M N) k j : ℝ) * x j =
      ((ofLists m n M).map ((↑) : ℚ → ℝ) *ᵥ ((ofLists n q N).map ((↑) : ℚ → ℝ) *ᵥ x)) k := by
  rw [sum_rowsEntry, ofLists_rowsMul, Matrix.map_mul_ratCast, mulVec_mulVec]

/-- The value of the energy form is given by its products. -/
private theorem sum_energyProducts (P : List (List ℚ)) (l : List ℚ) (x : Fin n → ℝ) :
    (G.parametricLoop R).energyForm (fun k => ((R.getD k default).lo : ℝ))
        (fun k => ((R.getD k default).hi : ℝ)) ((ofLists n n P).map (↑))
        (fun k => ((l.getD k 0 : ℚ) : ℝ)) x =
      -(2 * ((G.energyProducts R P l).map fun p =>
        formEval p.left x * formEval p.right x).sum) := by
  have hμ : ∀ k : Fin m, ((ParametricLoop.storageBound (R.getD k default).rate (rowsEntry G.D k k)
      (l.getD k 0) (R.getD k default).lo (R.getD k default).hi : ℚ) : ℝ) =
      ParametricLoop.storageBound (R.getD k default).rate ((rowsEntry G.D k k : ℚ) : ℝ)
        ((l.getD k 0 : ℚ) : ℝ) ((R.getD k default).lo : ℝ) ((R.getD k default).hi : ℝ) :=
    fun k => by
    simp only [ParametricLoop.storageBound, ParametricLoop.storageGain]
    cases (R.getD k default).rate <;> push_cast <;> simp
  have hC : ∀ k : Fin m, ((G.parametricLoop R).C *ᵥ x) k =
      ∑ j : Fin n, (rowsEntry G.C k j : ℝ) * x j :=
    fun k => (sum_rowsEntry G.C k x).symm
  have hD : ∀ k : Fin m, (G.parametricLoop R).D k k = ((rowsEntry G.D k k : ℚ) : ℝ) := fun k => by
    simp [parametricLoop, toSystem, rowsEntry, ofLists_apply, ofList_apply]
  simp only [energyProducts, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_ofFn, ParametricLoop.energyForm, hC, hD]
  rw [mul_add, neg_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, dotProduct]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [← sum_rowsEntry]
    have : ∑ j, ((if j = k then 1 else 0 : ℚ) : ℝ) * x j = x k := by simp [apply_ite]
    simp only [this, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    push_cast
    ring
  · simp only [Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
    change ParametricLoop.storageBound (R.getD k default).rate _ _ _ _ * _ = _
    rw [← hμ]
    push_cast
    ring

/-- The value of the decay form is given by its products. -/
private theorem sum_decayProducts (P : List (List ℚ)) (l τ : List ℚ) (x : Fin n → ℝ)
    (w : Fin m → ℝ) :
    (G.parametricLoop R).decayForm (fun k => ((R.getD k default).lo : ℝ))
        (fun k => ((R.getD k default).hi : ℝ)) ((ofLists n n P).map (↑))
        (fun k => ((l.getD k 0 : ℚ) : ℝ)) (fun k => ((τ.getD k 0 : ℚ) : ℝ)) x w =
      2 * ((G.decayProducts R P l τ).map fun p =>
        formEval p.left (Fin.append x w) * formEval p.right (Fin.append x w)).sum := by
  set L := G.parametricLoop R with hL
  have hCr : ∀ k : Fin m, (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k =
      ∑ j : Fin n, (rowsEntry (rowsMul m n n G.C G.A) k j : ℝ) * x j +
        ∑ j : Fin m, (rowsEntry (rowsMul m n m G.C G.B) k j : ℝ) * w j := fun k => by
    rw [sum_rowsEntry_mul, sum_rowsEntry_mul, mulVec_add]; rfl
  have hz : ∀ k : Fin m, (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k =
      ∑ j : Fin n, ((bif (R.getD k default).rate then rowsEntry (rowsMul m n n G.C G.A) k j
          else rowsEntry G.C k j : ℚ) : ℝ) * x j +
        ∑ j : Fin m, ((bif (R.getD k default).rate then rowsEntry (rowsMul m n m G.C G.B) k j
          else rowsEntry G.D k j : ℚ) : ℝ) * w j := fun k => by
    have hr : L.rate k = (R.getD k default).rate := rfl
    rw [L.signal_apply, hr]
    cases (R.getD k default).rate with
    | true => exact hCr k
    | false =>
      simp only [Bool.cond_false, sum_rowsEntry]
      rfl
  simp only [decayProducts, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_ofFn_append, formEval_channelRow, ParametricLoop.decayForm]
  rw [mul_add, dotProduct]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [formEval_pairRow, sum_rowsEntry]
    rfl
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr : L.rate k = (R.getD k default).rate := rfl
  have hw : formEval (pairRow (fun _ : Fin n => 0) fun j => if j = k then l.getD k 0 else 0)
      (Fin.append x w) = ((l.getD k 0 : ℚ) : ℝ) * w k := by
    simp [formEval_pairRow, apply_ite]
  have hC : (L.C *ᵥ x) k = ∑ j : Fin n, (rowsEntry G.C k j : ℝ) * x j :=
    (sum_rowsEntry G.C k x).symm
  rw [hz k, hCr k, hC, hr, hw]
  by_cases hl : l.getD k 0 = 0
  · simp only [hl, beq_self_eq_true, Bool.cond_true, formEval_nil]
    push_cast
    ring
  simp only [beq_eq_false_iff_ne.2 hl, Bool.cond_false]
  cases (R.getD k default).rate <;>
    simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte,
      formEval_ofFn_append, formEval_pairRow] <;> push_cast <;> ring

end RatLTI

namespace BoxLyapunovCert

variable {n m : ℕ} {c : BoxLyapunovCert} {G : RatLTI n m m} {R : List GainRange}

private theorem append_ne_zero_iff {x : Fin n → ℝ} {w : Fin m → ℝ} :
    Fin.append x w ≠ 0 ↔ x ≠ 0 ∨ w ≠ 0 := by
  rw [← not_and_or, not_iff_not]
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
  · simpa using congrFun h (Fin.castAdd m i)
  · simpa using congrFun h (Fin.natAdd n i)
  · rintro ⟨rfl, rfl⟩
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

private theorem channels_iff {l τ : List ℚ} :
    ((List.finRange m).all fun k =>
      let r := R.getD k default
      decide (0 ≤ τ.getD k 0) && (l.getD k 0 == 0 || r.rate ||
        ((List.finRange m).all fun j => decide (j = k) || rowsEntry G.D k j == 0) &&
          decide (r.lo * rowsEntry G.D k k < 1) &&
            decide (r.hi * rowsEntry G.D k k < 1))) = true ↔
      (∀ k : Fin m, (0 : ℝ) ≤ (τ.getD k 0 : ℚ)) ∧ ∀ k : Fin m, ((l.getD k 0 : ℚ) : ℝ) ≠ 0 →
        (G.parametricLoop R).rate k = false →
        (∀ j, j ≠ k → (G.parametricLoop R).D k j = 0) ∧
          ((R.getD k default).lo : ℝ) * (G.parametricLoop R).D k k < 1 ∧
          ((R.getD k default).hi : ℝ) * (G.parametricLoop R).D k k < 1 := by
  have hD : ∀ k j : Fin m, (G.parametricLoop R).D k j = ((rowsEntry G.D k j : ℚ) : ℝ) :=
    fun k j => by
      simp [RatLTI.parametricLoop, RatLTI.toSystem, rowsEntry, ofLists_apply, ofList_apply]
  have hlt : ∀ q r : ℚ, (q : ℝ) * r < 1 ↔ q * r < 1 := fun q r => by exact_mod_cast Iff.rfl
  have hr : ∀ k : Fin m, (G.parametricLoop R).rate k = (R.getD k default).rate := fun _ => rfl
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, hD, hlt, hr, Rat.cast_nonneg, ne_eq,
    Rat.cast_eq_zero]
  rw [forall_and]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  cases (R.getD k default).rate <;> simp only [Bool.false_eq_true, or_false, or_true, true_or,
    reduceCtorEq, false_implies, implies_true, true_implies]
  grind

/-- **Soundness.** An accepted certificate satisfies the conditions `ParametricLoop.IsLyapunov` for
the real system on the box of the ranges `R`. -/
theorem isLyapunov_of_check (h : c.check G R = true) :
    (G.parametricLoop R).IsLyapunov (fun k => ((R.getD k default).lo : ℝ))
      (fun k => ((R.getD k default).hi : ℝ)) ((ofLists n n c.P).map (↑))
      (fun k => ((c.storage.getD k 0 : ℚ) : ℝ)) (fun k => ((c.mult.getD k 0 : ℚ) : ℝ)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hch⟩, hE⟩, hd⟩ := h
  obtain ⟨hτ, hdec⟩ := channels_iff.1 hch
  refine ⟨?_, hτ, hdec, fun x hx => ?_, fun x w hxw => ?_⟩
  · rw [← transpose_map, ← ofLists_transpose, hs]
  · rw [RatLTI.sum_energyProducts]
    linarith [FormProduct.sum_neg_of_checkNeg hE hx]
  · rw [RatLTI.sum_decayProducts]
    linarith [FormProduct.sum_neg_of_checkNeg hd (append_ne_zero_iff.2 hxw)]

/-- **Completeness for given `P`, `l` and `τ`.** If `P` lists `n` rows of `n` entries and the
conditions `ParametricLoop.IsLyapunov` hold over `ℝ`, some certificate with these data is
accepted, and its two factorizations are exact. -/
theorem exists_check {P : List (List ℚ)} {l τ : List ℚ} (hP : isShape n n P = true)
    (H : (G.parametricLoop R).IsLyapunov (fun k => ((R.getD k default).lo : ℝ))
      (fun k => ((R.getD k default).hi : ℝ)) ((ofLists n n P).map (↑))
      (fun k => ((l.getD k 0 : ℚ) : ℝ)) (fun k => ((τ.getD k 0 : ℚ) : ℝ))) :
    ∃ c : BoxLyapunovCert, c.check G R = true ∧ c.P = P ∧ c.storage = l ∧ c.mult = τ ∧
      c.energyRem = [] ∧ c.decayRem = [] := by
  obtain ⟨cE, hE⟩ := FormProduct.exists_checkNeg (N := n) (L := G.energyProducts R P l)
    fun x hx => by
      have := H.energy x hx
      rw [RatLTI.sum_energyProducts] at this
      linarith
  obtain ⟨cd, hd⟩ := FormProduct.exists_checkNeg (N := n + m) (L := G.decayProducts R P l τ)
    fun ξ hξ => by
      rw [← Fin.append_castAdd_natAdd (f := ξ)] at hξ ⊢
      have := H.decay _ _ (append_ne_zero_iff.1 hξ)
      rw [RatLTI.sum_decayProducts] at this
      linarith
  have hsymm : (ofLists n n P)ᵀ = ofLists n n P := by
    have := H.symm
    rw [← transpose_map] at this
    exact Matrix.map_injective Rat.cast_injective this
  refine ⟨⟨P, l, τ, cE, [], cd, []⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨beq_iff_eq.2 ((transpose_eq_self_iff hP).2 hsymm),
    channels_iff.2 ⟨H.nonneg, H.decoupled⟩⟩, hE⟩, hd⟩

/-- The ranges `[a k, b k]` of `m` channels with the given kinds. -/
@[expose] def boxRanges (rate : Fin m → Bool) (a b : ℕ → ℚ) : List GainRange :=
  List.ofFn fun k : Fin m => ⟨rate k, a k, b k⟩

/-- The range of channel `k`. -/
theorem boxRanges_getD (rate : Fin m → Bool) (a b : ℕ → ℚ) (k : Fin m) :
    (boxRanges rate a b).getD k default = ⟨rate k, a k, b k⟩ := by
  simp [boxRanges, List.getD_eq_getElem?_getD]

/-- The loop depends on the ranges only through the kinds of the channels. -/
theorem _root_.Cslib.LinearAlgebra.RatLTI.parametricLoop_boxRanges (G : RatLTI n m m)
    (rate : Fin m → Bool) (a b : ℕ → ℚ) :
    G.parametricLoop (boxRanges rate a b) = { G.toSystem with rate } := by
  simp only [RatLTI.parametricLoop, boxRanges_getD]

end BoxLyapunovCert

end Cslib.LinearAlgebra
