/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Probability.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper-Hessenberg Determinant Randomization & Hoeffding `ApproxSum` Collapse

This module formalizes the `𝔽₂` Connected Matrix Determinant (`CMD`) randomizing-polynomial
machinery ([ChenRen2020], full version ECCC TR20-010, Section 2.9, Definition 2.18, p. 21, and
Appendix B, pp. 49–53; [ChenLuLyuOliveira2021], ICALP 2021, LIPIcs vol. 198, Section 2.2,
Definition 5, p. 51:11, and full version ECCC TR21-040, Section 2.2, p. 12; following the
randomizing-polynomial framework of [IshaiKushilevitz2002]) and its finite-sample Hoeffding
collapse from an average-case determinant approximator to a pointwise `ApproxSum`:

* **Perfect fiber randomization (`IsHessenberg`, `detHessenberg`, `randAct`,
  `randAct_bijective_fiber`, `card_detHessenberg_eq`)**: unit upper-triangular `L ∈ U_k(𝔽₂)` and
  column-shift `R_v` (`v ∈ 𝔽₂^{k-1}`) act freely and transitively on each determinant fiber of
  `k × k` binary upper-Hessenberg unit-subdiagonal matrices (`k ≥ 1`), matching [ChenRen2020]
  (ECCC TR20-010, Appendix B.2, Lemma B.1 and proof of Theorem 2.19, pp. 51–53; following
  [IshaiKushilevitz2002]).
* **Layered counting-DAG embedding (`dagPathCount_eq_detHessenberg`, `sym_eq_detHessenberg`)**:
  `dagPathCount_eq_detHessenberg` proves the DAG path-count determinant identity over `𝔽₂`
  ([ChenRen2020], ECCC TR20-010, Appendix B.1, proof of Theorem 2.20, pp. 50–51, crediting
  [IshaiKushilevitz2002]). `sym_eq_detHessenberg` is an original self-contained instantiation of
  this identity on an explicit `(m + 1) * (m + 1)` layered Hamming-weight counting DAG whose
  upper-triangular entries are constants or single literals (`x i`, `!x i`), computing any
  symmetric Boolean function on `m` bits (including `MAJ_m` and `EMAJ_m`).
* **Hoeffding collapse (`exists_approxSum_of_det_advantage`)**: self-contained finite-sample
  adaptation of [ChenRen2020] (ECCC TR20-010, Section 3, Lemma 3.1, pp. 22–23; cited in
  [ChenLuLyuOliveira2021], ICALP 2021, Section 3, p. 51:14, and ECCC TR21-040, Section 5.3, p. 34)
  via `Cslib.Probability.PMF.exists_samples_avg_close` ([Hoeffding1963], Section 2, Theorem 2,
  eq. (2.6), p. 16). Whereas [ChenRen2020], Lemma 3.1 assumes a `DCMD` approximator and applies the
  `CMD → DCMD` randomized projection with random bit-flipping, `exists_approxSum_of_det_advantage`
  works directly from a `(1 / 2 + γ)`-approximator `C` for `detHessenberg k` (`CMD`) via
  `randAct_bijective_fiber`, yielding a pointwise `ε`-accurate affine `ApproxSum` of `T` randomized
  copies of `C` with `ℓ₁`-norm at most `1 / γ`.

## Main definitions

* `Cslib.Circuits.Boolean.IsHessenberg`, `Cslib.Circuits.Boolean.UpperIdx`,
  `Cslib.Circuits.Boolean.hessenbergOfUpper`, `Cslib.Circuits.Boolean.detHessenberg`
* `Cslib.Circuits.Boolean.RandPair`, `Cslib.Circuits.Boolean.randActMat`,
  `Cslib.Circuits.Boolean.randAct`
* `Cslib.Circuits.Boolean.symDagEdge`, `Cslib.Circuits.Boolean.symDagUpper`

## Main results

* `Cslib.Circuits.Boolean.card_detHessenberg_eq`,
  `Cslib.Circuits.Boolean.randAct_bijective_fiber`,
  `Cslib.Circuits.Boolean.card_randAct_eq_card_fiber`
* `Cslib.Circuits.Boolean.dagPathCount_eq_detHessenberg`,
  `Cslib.Circuits.Boolean.sym_eq_detHessenberg`
* `Cslib.Circuits.Boolean.exists_approxSum_of_det_advantage`

## References

* [L. Chen, H. Ren, *Strong Average-Case Lower Bounds from Non-trivial Derandomization*,
  STOC 2020; full version ECCC TR20-010][ChenRen2020], Section 2.9 (Definition 2.18), Section 3
  (Lemma 3.1), and Appendix B (Theorems 2.19–2.20, Lemma B.1)
* [L. Chen, Z. Lu, X. Lyu, I. C. Oliveira, *Majority vs. Approximate Linear Sum and Average-Case
  Complexity Below NC¹*, ICALP 2021 (LIPIcs vol. 198, pp. 51:1–51:20) / ECCC TR21-040]
  [ChenLuLyuOliveira2021], Section 2.2 (Definition 5) and Section 3
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Section 2, Theorem 2 (eq. (2.6), p. 16)
* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*, ICALP 2002 (LNCS 2380, pp. 244–256)][IshaiKushilevitz2002]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString Matrix

/-! ### Upper-Hessenberg unit-subdiagonal binary matrices and `U_k × 𝔽₂^{k-1}` action -/

/-- Upper-Hessenberg unit-subdiagonal predicate for `k × k` matrices over `ZMod 2`:
zeros strictly below the subdiagonal (`j + 1 < i`) and `1`s on the subdiagonal (`i = j + 1`). -/
@[expose] def IsHessenberg {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  (∀ i j : Fin k, j.val + 1 < i.val → A i j = 0) ∧
  (∀ i j : Fin k, i.val = j.val + 1 → A i j = 1)

/-- The `k * (k + 1) / 2` upper-triangular index positions `{(i, j) | i ≤ j}` of a `k × k`
Hessenberg matrix. -/
abbrev UpperIdx (k : ℕ) := { p : Fin k × Fin k // p.1.val ≤ p.2.val }

/-- Reconstruct a `k × k` upper-Hessenberg unit-subdiagonal binary matrix from its upper-triangular
bits `u : UpperIdx k → Bool`. -/
@[expose] def hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : i.val ≤ j.val then (if u ⟨(i, j), h⟩ then 1 else 0)
    else if i.val = j.val + 1 then 1
    else 0

/-- Extract the upper-triangular bits of a `k × k` matrix over `ZMod 2`. -/
@[expose] def upperOfMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    UpperIdx k → Bool :=
  fun ⟨(i, j), _⟩ => decide (A i j = 1)

theorem isHessenberg_hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    IsHessenberg (hessenbergOfUpper u) := by
  constructor <;> intro i j h <;> simp only [hessenbergOfUpper, Matrix.of_apply] <;>
    split_ifs <;> first | rfl | omega

theorem hessenbergOfUpper_upperOfMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : IsHessenberg A) :
    hessenbergOfUpper (upperOfMatrix A) = A := by
  ext i j
  simp only [hessenbergOfUpper, upperOfMatrix, Matrix.of_apply]
  rcases ZMod.eq_zero_or_one (A i j) with h | h <;> grind [IsHessenberg]

theorem upperOfMatrix_hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    upperOfMatrix (hessenbergOfUpper u) = u := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [upperOfMatrix, hessenbergOfUpper, Matrix.of_apply, hij, ↓reduceDIte]
  cases u ⟨(i, j), hij⟩ <;> decide

/-- Boolean determinant function on the `k * (k + 1) / 2` upper-triangular bits of a `k × k`
upper-Hessenberg unit-subdiagonal binary matrix. -/
@[expose] def detHessenberg {k : ℕ} (u : UpperIdx k → Bool) : Bool :=
  decide ((hessenbergOfUpper u).det = 1)

/-- Strict upper-triangular indices `{(i, j) | i < j}` parameterizing unit upper-triangular
matrices `L ∈ U_k(𝔽₂)`. -/
abbrev StrictUpperIdx (k : ℕ) := { p : Fin k × Fin k // p.1.val < p.2.val }

/-- Randomizer pair `(L, v)` in `U_k(𝔽₂) × 𝔽₂^{k-1}` acting on `k × k` Hessenberg matrices. -/
abbrev RandPair (k : ℕ) := (StrictUpperIdx k → Bool) × (Fin (k - 1) → Bool)

/-- Unit upper-triangular matrix `L` from strict upper bits `ℓ`. -/
@[expose] def unitUpperMat {k : ℕ} (ℓ : StrictUpperIdx k → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val < j.val then (if ℓ ⟨(i, j), h⟩ then 1 else 0)
    else 0

/-- Column-shift matrix `R_v = I + ∑_{j < k - 1} v_j E_{j, k - 1}` (upper triangular with `1`s on
the diagonal). -/
@[expose] def colShiftMat {k : ℕ} (v : Fin (k - 1) → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : j.val = k - 1 ∧ i.val < k - 1 then (if v ⟨i.val, h.2⟩ then 1 else 0)
    else 0

/-- Action of `(L, v) ∈ U_k(𝔽₂) × 𝔽₂^{k-1}` on a `k × k` matrix `A`: `L * A * R_v`. -/
@[expose] def randActMat {k : ℕ} (r : RandPair k) (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  unitUpperMat r.1 * A * colShiftMat r.2

/-- Upper-triangular bit action induced by `randActMat`. -/
@[expose] def randAct {k : ℕ} (r : RandPair k) (u : UpperIdx k → Bool) : UpperIdx k → Bool :=
  upperOfMatrix (randActMat r (hessenbergOfUpper u))

theorem det_randActMat {k : ℕ} (r : RandPair k) (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (randActMat r A).det = A.det := by
  have hdet {M : Matrix (Fin k) (Fin k) (ZMod 2)} (h : M.BlockTriangular id)
      (hd : ∀ i, M i i = 1) : M.det = 1 :=
    (Matrix.det_of_isUpperTriangular h).trans (Finset.prod_eq_one fun i _ => hd i)
  rw [randActMat, Matrix.det_mul, Matrix.det_mul,
    hdet (M := unitUpperMat r.1) (fun i j hij => by
      simp only [unitUpperMat, Matrix.of_apply, (ne_of_gt hij : i ≠ j),
        (not_lt.mpr hij.le : ¬ i.val < j.val), ↓reduceIte, ↓reduceDIte])
      (fun _ => by simp only [unitUpperMat, Matrix.of_apply, ↓reduceIte]),
    hdet (M := colShiftMat r.2) (fun i j hij => by
      simp only [colShiftMat, Matrix.of_apply, (ne_of_gt hij : i ≠ j),
        show ¬ (j.val = k - 1 ∧ i.val < k - 1) by grind, ↓reduceIte, ↓reduceDIte])
      (fun _ => by simp only [colShiftMat, Matrix.of_apply, ↓reduceIte]), one_mul, mul_one]

private theorem isHessenberg_unitUpper_mul {k : ℕ} (ℓ : StrictUpperIdx k → Bool)
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A) :
    IsHessenberg (unitUpperMat ℓ * A) := by
  refine ⟨fun i j hlt => ?_, fun i j heq => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [unitUpperMat, Matrix.of_apply]
    grind [IsHessenberg]
  · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [unitUpperMat, hA.2 i j heq]
    · intro m _ hne
      simp only [unitUpperMat, Matrix.of_apply]
      grind [IsHessenberg]

private lemma mul_colShiftMat_lt {k : ℕ} (B : Matrix (Fin k) (Fin k) (ZMod 2))
    (v : Fin (k - 1) → Bool) (i j : Fin k) (hj : j.val < k - 1) :
    (B * colShiftMat v) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [colShiftMat]
  · exact fun m _ hne => by simp [colShiftMat, hne, show ¬ (j.val = k - 1 ∧ m.val < k - 1) by omega]

theorem isHessenberg_randActMat {k : ℕ} (r : RandPair k)
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A) :
    IsHessenberg (randActMat r A) :=
  have hB := isHessenberg_unitUpper_mul r.1 hA
  ⟨fun i j hlt => (mul_colShiftMat_lt _ r.2 i j (by omega)).trans (hB.1 i j hlt),
   fun i j heq => (mul_colShiftMat_lt _ r.2 i j (by omega)).trans (hB.2 i j heq)⟩

theorem detHessenberg_randAct {k : ℕ} (r : RandPair k) (u : UpperIdx k → Bool) :
    detHessenberg (randAct r u) = detHessenberg u := by
  simp only [detHessenberg, randAct,
    hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat r (isHessenberg_hessenbergOfUpper u)),
    det_randActMat]

/-- The bottom-left `k × k` submatrix of any `(k + 1) × (k + 1)` Hessenberg matrix is unit
upper-triangular and therefore has determinant `1`. -/
private theorem det_hessenberg_submatrix {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (hA : IsHessenberg A) :
    (A.submatrix Fin.succ Fin.castSucc).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hij => hA.1 i.succ j.castSucc (by grind),
    Finset.prod_eq_one fun i _ => hA.2 i.succ i.castSucc rfl]

/-- **Freeness (injectivity) of the `U_k × 𝔽₂^{k-1}` action** on any Hessenberg matrix `u`. -/
private lemma randAct_injective {k : ℕ} (u : UpperIdx k → Bool) :
    Function.Injective (fun r : RandPair k => randAct r u) := by
  rintro ⟨ℓ₁, v₁⟩ ⟨ℓ₂, v₂⟩ h
  cases k with
  | zero => exact Prod.ext (funext fun ⟨⟨i, _⟩, _⟩ => i.elim0) (funext fun i => i.elim0)
  | succ k' =>
    have hA := isHessenberg_hessenbergOfUpper u
    have heq := (hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat _ hA)).symm.trans <|
      (congrArg hessenbergOfUpper h).trans
        (hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat _ hA))
    have hunit {M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) (ZMod 2)} (hM : IsHessenberg M) :
        IsUnit (M.submatrix Fin.succ Fin.castSucc) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (det_hessenberg_submatrix hM ▸ isUnit_one)
    obtain ⟨U, hU⟩ := hunit hA
    have hL : (unitUpperMat ℓ₁).submatrix id Fin.succ =
        (unitUpperMat ℓ₂).submatrix id Fin.succ := by
      simpa only [Matrix.mul_assoc, U.val_inv, Matrix.mul_one] using congrArg (· * U.inv) (by
        ext i j
        have hcol := congrFun (congrFun heq i) j.castSucc
        simp only [randActMat, mul_colShiftMat_lt _ _ i j.castSucc j.isLt, Matrix.mul_apply,
          Fin.sum_univ_succ] at hcol
        rw [show unitUpperMat ℓ₁ i 0 = unitUpperMat ℓ₂ i 0 by
          simp only [unitUpperMat, Matrix.of_apply, Fin.val_zero, Nat.not_lt_zero,
            ↓reduceDIte]] at hcol
        simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hU] using
          add_left_cancel hcol :
        (unitUpperMat ℓ₁).submatrix id Fin.succ * U.val =
          (unitUpperMat ℓ₂).submatrix id Fin.succ * U.val)
    obtain rfl : ℓ₁ = ℓ₂ := funext fun ⟨⟨i, j⟩, hij⟩ => by
      have hu := congrFun (congrFun hL i) (j.pred fun h => Nat.not_lt_zero _ (h ▸ hij))
      simp only [Matrix.submatrix_apply, id_eq, Fin.succ_pred, unitUpperMat, Matrix.of_apply] at hu
      grind [one_ne_zero]
    set B := unitUpperMat ℓ₁ * hessenbergOfUpper u
    obtain ⟨V, hV⟩ := hunit (isHessenberg_unitUpper_mul ℓ₁ hA)
    let vec (v : Fin k' → Bool) : Fin k' → ZMod 2 := fun m => if v m then 1 else 0
    have hvec : vec v₁ = vec v₂ := by
      simpa only [Matrix.mulVec_mulVec, V.inv_val, Matrix.one_mulVec] using
        congrArg (V.inv *ᵥ ·) (funext fun i => by
          have hcol : (B * colShiftMat v₁) i.succ (Fin.last k') =
              (B * colShiftMat v₂) i.succ (Fin.last k') :=
            congrFun (congrFun heq i.succ) (Fin.last k')
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, colShiftMat, Matrix.of_apply,
            ↓reduceIte, Fin.castSucc_ne_last, Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel,
            Fin.is_lt, and_self, ↓reduceDIte, Fin.eta] at hcol
          simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hV, vec] using
            add_right_cancel hcol : V.val *ᵥ vec v₁ = V.val *ᵥ vec v₂)
    refine Prod.ext rfl (funext fun m => ?_)
    have hm := congrFun hvec m
    grind [one_ne_zero]

private lemma two_mul_card_randPair {k : ℕ} (hk : 1 ≤ k) :
    2 * Fintype.card (RandPair k) = Fintype.card (UpperIdx k → Bool) := by
  have heq : UpperIdx k ≃ StrictUpperIdx k ⊕ Fin k :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ => if hlt : i.val < j.val then .inl ⟨(i, j), hlt⟩ else .inr i
      invFun := Sum.elim (fun ⟨p, h⟩ => ⟨p, h.le⟩) (fun i => ⟨(i, i), le_rfl⟩)
      left_inv := fun ⟨⟨i, j⟩, h⟩ => by by_cases hlt : i.val < j.val <;> grind
      right_inv := fun s => by rcases s with ⟨⟨i, j⟩, h⟩ | i <;> grind }
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_congr heq,
    Fintype.card_sum, Fintype.card_fin, ← pow_succ', ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- **Exact `CMD` determinant fiber cardinality** ([ChenRen2020], full version ECCC TR20-010,
Appendix B.2, proof of Theorem 2.19, pp. 52–53; following [IshaiKushilevitz2002]): for every
`k ≥ 1`, exactly half of all `2 ^ (k * (k + 1) / 2)` upper-Hessenberg unit-subdiagonal binary
matrices have determinant `0` and half have determinant `1`. -/
theorem card_detHessenberg_eq {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    #{v : UpperIdx k → Bool | detHessenberg v = b} = Fintype.card (RandPair k) := by
  have hge (b' : Bool) :
      Fintype.card (RandPair k) ≤ #{v : UpperIdx k → Bool | detHessenberg v = b'} := by
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : UpperIdx k → Bool, detHessenberg u₀ = b' := by
      cases b'
      · refine ⟨fun _ => false, ?_⟩
        rw [detHessenberg, Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => by
          simp only [hessenbergOfUpper, Matrix.of_apply, show i.val ≤ k - 1 by omega, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte]]
        decide
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
        refine ⟨fun p => decide (p.val.1.val = 0 ∧ p.val.2.val = k'), ?_⟩
        simp only [detHessenberg, decide_eq_true_eq]
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem (Fin.last k') (Finset.mem_univ _)]
        · rw [show (-1 : ZMod 2) = 1 by decide, one_pow,
            show hessenbergOfUpper _ 0 (Fin.last k') = 1 by simp [hessenbergOfUpper],
            one_mul, one_mul, Fin.succAbove_last]
          exact det_hessenberg_submatrix (isHessenberg_hessenbergOfUpper _)
        · exact fun j _ hj => by
            simp [hessenbergOfUpper, show j.val ≠ k' from fun h => hj (Fin.ext h)]
    exact (Finset.card_image_of_injective Finset.univ (randAct_injective u₀)).symm.trans_le <|
      Finset.card_le_card fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (detHessenberg_randAct r u₀).trans hu₀⟩
  have hsum : #{v : UpperIdx k → Bool | detHessenberg v = true} +
      #{v : UpperIdx k → Bool | detHessenberg v = false} = 2 * Fintype.card (RandPair k) := by
    simpa only [two_mul_card_randPair hk, Bool.not_eq_true, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun v : UpperIdx k → Bool => detHessenberg v = true)
  cases b <;> linarith [hge false, hge true]

/-- **Perfect uniformity of `CMD` determinant randomization** ([ChenRen2020], full version ECCC
TR20-010, Appendix B.2, Lemma B.1 and proof of Theorem 2.19, pp. 51–53; following
[IshaiKushilevitz2002]): for every `k ≥ 1` and every `u : UpperIdx k → Bool`, the map
`r ↦ randAct r u` is a bijection from `RandPair k` onto the determinant fiber
`{v | detHessenberg v = detHessenberg u}`. -/
theorem randAct_bijective_fiber {k : ℕ} (hk : 1 ≤ k) (u : UpperIdx k → Bool) :
    Function.Bijective
      (fun r : RandPair k => (⟨randAct r u, detHessenberg_randAct r u⟩ :
        {v : UpperIdx k → Bool // detHessenberg v = detHessenberg u})) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => randAct_injective u (congrArg Subtype.val h),
     (card_detHessenberg_eq hk (detHessenberg u)).symm.trans (Fintype.card_subtype _).symm⟩

/-- Under `randAct`, the acceptance count of any predictor `C` on `r ↦ randAct r u` equals its
acceptance count on the determinant fiber of `u`. -/
theorem card_randAct_eq_card_fiber {k : ℕ} (hk : 1 ≤ k)
    (C : (UpperIdx k → Bool) → Bool) (u : UpperIdx k → Bool) :
    #{r : RandPair k | C (randAct r u) = true} =
      #{v : UpperIdx k → Bool | detHessenberg v = detHessenberg u ∧ C v = true} := by
  let e := Equiv.ofBijective _ (randAct_bijective_fiber hk u)
  refine Finset.card_bij (fun r _ => randAct r u)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, detHessenberg_randAct r u,
      (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun v hv => let ⟨r, hr⟩ := e.surjective ⟨v, (Finset.mem_filter.mp hv).2.1⟩
      have hval : randAct r u = v := congrArg Subtype.val hr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hval ▸ (Finset.mem_filter.mp hv).2.2⟩, hval⟩)

/-! ### Layered DAG embedding of every symmetric Boolean function into `detHessenberg` -/

/-- **DAG path-count determinant identity over `𝔽₂`** ([ChenRen2020], full version ECCC TR20-010,
Appendix B.1, proof of Theorem 2.20, pp. 50–51, crediting [IshaiKushilevitz2002]): for any strictly
upper-triangular `(k + 1) × (k + 1)` DAG adjacency matrix `E` over `ZMod 2` and any path-count
vector `P` satisfying `(1 - E) *ᵥ P = Pi.single (Fin.last k) 1`, the source value `P 0` equals the
determinant of the `k × k` Hessenberg matrix `M r c = (1 - E) r.castSucc c.succ`. -/
theorem dagPathCount_eq_detHessenberg {k : ℕ}
    (E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2))
    (hE : ∀ i j : Fin (k + 1), j.val ≤ i.val → E i j = 0)
    (P : Fin (k + 1) → ZMod 2)
    (hP : (1 - E) *ᵥ P = Pi.single (Fin.last k) 1) :
    let u : UpperIdx k → Bool := fun ⟨(i, j), _⟩ => decide (E i.castSucc j.succ = 1)
    P 0 = (hessenbergOfUpper u).det := by
  intro u
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := 1 - E
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => by
        simp [A, (ne_of_gt hij : i ≠ j), hE i j (le_of_lt hij)],
      Finset.prod_eq_one fun i _ => by simp [A, hE i i le_rfl]]
  have hcramer : P 0 = A.cramer (Pi.single (Fin.last k) 1) 0 := by
    have h1 : A.cramer (A *ᵥ P) = A.det • P := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa only [hP, hA_det, Pi.smul_apply, one_smul] using (congrFun h1 0).symm
  rw [hcramer, Matrix.cramer_apply, Matrix.det_succ_column_zero,
    Finset.sum_eq_single_of_mem (Fin.last k) (Finset.mem_univ _)]
  · rw [show (-1 : ZMod 2) = 1 by decide, one_pow, Matrix.updateCol_self, Pi.single_eq_same,
      one_mul, one_mul]
    exact congrArg Matrix.det <| Matrix.ext fun r c => by
      simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero c),
        Fin.succAbove_last, A, Matrix.sub_apply, Matrix.one_apply, hessenbergOfUpper,
        Matrix.of_apply, u]
      rcases ZMod.eq_zero_or_one (E r.castSucc c.succ) with hv | hv <;> grind
  · exact fun i _ hi => by simp [Matrix.updateCol_self, Pi.single_eq_of_ne hi]

/-- Single-literal edge predicate of the layered counting DAG for a symmetric Boolean function
`symFn : Fin (m + 1) → Bool` on `x : BitString m` from node `r` to node `tgt`. -/
@[expose] def symDagEdge {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
    (r tgt : ℕ) : Bool :=
  let step := r / (m + 1)
  let cnt := r % (m + 1)
  if hstep : step < m then
    if tgt = (step + 1) * (m + 1) + cnt then !(x ⟨step, hstep⟩)
    else if cnt < m ∧ tgt = (step + 1) * (m + 1) + (cnt + 1) then x ⟨step, hstep⟩
    else false
  else if tgt = (m + 1) * (m + 1) then
    symFn ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩
  else false

/-- Layered counting-DAG upper-triangular bits on `k = (m + 1) * (m + 1)` dimensions computing any
symmetric Boolean function `symFn : Fin (m + 1) → Bool` on `x : BitString m` via `detHessenberg`.
Every bit of `symDagUpper symFn x` is either a constant (`false`/`true`) or a single literal
(`x i` or `!x i`). -/
@[expose] def symDagUpper {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    UpperIdx ((m + 1) * (m + 1)) → Bool :=
  fun ⟨⟨r, c⟩, _⟩ => symDagEdge symFn x r.val (c.val + 1)

/-- Adjacency matrix of the layered counting DAG on `(m + 1) * (m + 1) + 1` vertices over
`ZMod 2`. -/
private def symDagMatrix {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Matrix (Fin ((m + 1) * (m + 1) + 1)) (Fin ((m + 1) * (m + 1) + 1)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val < (m + 1) * (m + 1) ∧ symDagEdge symFn x i.val j.val then 1 else 0

/-- Suffix Hamming weight of `x : BitString m` from coordinate `s` onward. -/
private def symDagSuffWt {m : ℕ} (x : BitString m) (s : ℕ) : ℕ :=
  ∑ t : Fin m, if s ≤ t.val then (x t).toNat else 0

private lemma symDagSuffWt_step {m : ℕ} (x : BitString m) {s : ℕ} (hs : s < m) :
    symDagSuffWt x s = (x ⟨s, hs⟩).toNat + symDagSuffWt x (s + 1) := by
  rw [symDagSuffWt, symDagSuffWt, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨s, hs⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨s, hs⟩)]
  simp only [le_refl, show ¬ s + 1 ≤ s by omega, ↓reduceIte, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun t ht => by grind)

/-- Output value in `ZMod 2` of `symFn` at running Hamming weight `t` (`0` if `m < t`). -/
private def symDagVal {m : ℕ} (symFn : Fin (m + 1) → Bool) (t : ℕ) : ZMod 2 :=
  if h : t ≤ m then if symFn ⟨t, Nat.lt_succ_of_le h⟩ then 1 else 0 else 0

/-- Path-count vector on the layered counting DAG for `symFn` and `x`. -/
private def symDagPathCount {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Fin ((m + 1) * (m + 1) + 1) → ZMod 2 := fun i =>
  if i.val < (m + 1) * (m + 1) then
    symDagVal symFn (i.val % (m + 1) + symDagSuffWt x (i.val / (m + 1)))
  else 1

/-- `symDagMatrix` is strictly upper-triangular. -/
private theorem symDagMatrix_strictUpper {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
    (i j : Fin ((m + 1) * (m + 1) + 1)) (hji : j.val ≤ i.val) :
    symDagMatrix symFn x i j = 0 := by
  have := Nat.div_add_mod i.val (m + 1)
  have := Nat.mod_lt i.val (Nat.succ_pos m)
  have := Nat.add_one_mul (i.val / (m + 1)) (m + 1)
  simp only [symDagMatrix, Matrix.of_apply, symDagEdge]
  grind

/-- In layers `r / (m + 1) < m`, node `r` has a unique outgoing edge in the counting DAG—to
`(r / (m + 1) + 1) * (m + 1) + (r % (m + 1) + (x step).toNat)`—precisely when that running count
stays within `m`. -/
private theorem symDagEdge_eq_true_iff_of_div_lt {m : ℕ} (symFn : Fin (m + 1) → Bool)
    (x : BitString m) {r tgt : ℕ} (hstep : r / (m + 1) < m) :
    symDagEdge symFn x r tgt = true ↔
      r % (m + 1) + (x ⟨r / (m + 1), hstep⟩).toNat ≤ m ∧
      tgt = (r / (m + 1) + 1) * (m + 1) + (r % (m + 1) + (x ⟨r / (m + 1), hstep⟩).toNat) := by
  have := Nat.mod_lt r (Nat.succ_pos m)
  cases h : x ⟨r / (m + 1), hstep⟩ <;> grind [symDagEdge]

/-- **Layered counting-DAG embedding of symmetric Boolean functions into `detHessenberg`**: an
original self-contained `(m + 1) * (m + 1)` instantiation of `dagPathCount_eq_detHessenberg`
(illustrating the `⊕L`-hardness projection of [ChenRen2020], ECCC TR20-010, Appendix B.1,
Theorem 2.20, pp. 50–51) showing that every symmetric Boolean function on `m` bits (including
`MAJ_m` and `EMAJ_m`) equals `detHessenberg (symDagUpper symFn x)`. -/
theorem sym_eq_detHessenberg {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ =
      detHessenberg (symDagUpper symFn x) := by
  have hP : (1 - symDagMatrix symFn x) *ᵥ symDagPathCount symFn x =
      Pi.single (Fin.last ((m + 1) * (m + 1))) 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    by_cases hi : i.val < (m + 1) * (m + 1)
    · rw [Pi.single_eq_of_ne (Fin.ne_of_lt hi), sub_eq_zero]
      by_cases hstep : i.val / (m + 1) < m
      · set b := (x ⟨i.val / (m + 1), hstep⟩).toNat
        by_cases hcb : i.val % (m + 1) + b ≤ m
        · let j' : Fin ((m + 1) * (m + 1) + 1) :=
            ⟨(i.val / (m + 1) + 1) * (m + 1) + (i.val % (m + 1) + b), by nlinarith⟩
          have hdm : j'.val / (m + 1) = i.val / (m + 1) + 1 ∧
              j'.val % (m + 1) = i.val % (m + 1) + b :=
            (Nat.div_mod_unique (by omega : 0 < m + 1)).2 ⟨by dsimp only [j']; ring, by omega⟩
          rw [Finset.sum_eq_single_of_mem j' (Finset.mem_univ _)]
          · simp [symDagMatrix, hi,
              (symDagEdge_eq_true_iff_of_div_lt symFn x hstep (tgt := j'.val)).2 ⟨hcb, rfl⟩,
              symDagPathCount, show j'.val < (m + 1) * (m + 1) by dsimp only [j']; nlinarith,
              hdm.1, hdm.2, symDagSuffWt_step x hstep, add_assoc, b]
          · intro j _ hjne
            have := symDagEdge_eq_true_iff_of_div_lt symFn x hstep (tgt := j.val)
            simp only [symDagMatrix, Matrix.of_apply]
            grind
        · rw [Finset.sum_eq_zero fun j _ => by
            have := symDagEdge_eq_true_iff_of_div_lt symFn x hstep (tgt := j.val)
            simp only [symDagMatrix, Matrix.of_apply]
            grind]
          have := symDagSuffWt_step x hstep
          simp only [symDagPathCount, symDagVal]
          grind
      · rw [Finset.sum_eq_single_of_mem (Fin.last ((m + 1) * (m + 1))) (Finset.mem_univ _)]
        · simp [symDagMatrix, hi, symDagEdge, symDagPathCount, symDagVal,
            Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul hi)) (not_lt.1 hstep),
            show symDagSuffWt x m = 0 from
              Finset.sum_eq_zero fun t _ => by simp [Nat.not_le.2 t.isLt],
            Nat.lt_succ_iff.mp (Nat.mod_lt i.val (Nat.succ_pos m))]
        · intro j _ hjne
          simp only [symDagMatrix, Matrix.of_apply, symDagEdge]
          grind
    · obtain rfl : i = Fin.last ((m + 1) * (m + 1)) := Fin.ext (by grind)
      rw [Pi.single_eq_same, Finset.sum_eq_zero fun j _ => by
        rw [symDagMatrix_strictUpper _ _ _ _ (Nat.lt_succ_iff.mp j.isLt), zero_mul], sub_zero]
      simp [symDagPathCount]
  rw [detHessenberg,
    show symDagUpper symFn x =
        fun p => decide (symDagMatrix symFn x p.val.fst.castSucc p.val.snd.succ = 1) from
      funext fun ⟨⟨r, c⟩, _⟩ => by
        cases h : symDagEdge symFn x r.val (c.val + 1) <;>
          simp [symDagMatrix, symDagUpper, r.isLt, h],
    ← dagPathCount_eq_detHessenberg _ (symDagMatrix_strictUpper symFn x) _ hP,
    show symDagPathCount symFn x 0 =
        if symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ then 1 else 0 by
      simp [symDagPathCount, symDagVal, symDagSuffWt, ← weight_eq_sum_toNat, weight_le_length]]
  cases symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ <;> decide

/-! ### `(1/2 + γ)`-determinant-approximator to pointwise `ApproxSum` collapse -/

/-- **Unconditional `(1/2 + γ)`-determinant-approximator to pointwise `ε`-accurate `ApproxSum`
collapse** (self-contained finite-sample adaptation of [ChenRen2020], full version ECCC TR20-010,
Section 3, Lemma 3.1, pp. 22–23; also cited in [ChenLuLyuOliveira2021], ICALP 2021, Section 3,
p. 51:14, and ECCC TR21-040, Section 5.3, p. 34; using
`Cslib.Probability.PMF.exists_samples_avg_close` after [Hoeffding1963], Section 2, Theorem 2,
eq. (2.6)): if a Boolean function `C` on
`UpperIdx k → Bool` (`k ≥ 1`) agrees with `detHessenberg` on at least a `1 / 2 + γ` fraction
(`γ > 0`) of all `2 ^ (k * (k + 1) / 2)` matrices, then for every finite index type `X`, family
`M : X → (UpperIdx k → Bool)`, and `ε > 0`, `1 ≤ T` with
`2 * |X| * exp (-2 * T * (2 * γ * ε) ^ 2) < 1`, there exist `T` fixed randomizers
`rs : Fin T → RandPair k` and explicit scalars `c₀, c₁ : ℝ` with `|c₀| + T * |c₁| ≤ 1 / γ` such
that `G(x) = c₀ + ∑ t, c₁ * (C (randAct (rs t) (M x))).toNat` approximates `detHessenberg (M x)`
within `< ε` on every input `x : X`. Unlike [ChenRen2020], Lemma 3.1 (which assumes a `DCMD`
approximator and flips a random bit `r₀` under the `CMD → DCMD` projection), this version acts
directly on a `CMD` (`detHessenberg`) approximator via `randAct_bijective_fiber`. -/
theorem exists_approxSum_of_det_advantage {X : Type*} [Fintype X] {k : ℕ} (hk : 1 ≤ k)
    (C : (UpperIdx k → Bool) → Bool) {γ : ℝ} (hγ : 0 < γ)
    (hagree : (1 / 2 + γ) * (Fintype.card (UpperIdx k → Bool) : ℝ) ≤
      (#{u : UpperIdx k → Bool | C u = detHessenberg u} : ℝ))
    (M : X → (UpperIdx k → Bool))
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hunion : 2 * (Fintype.card X : ℝ) * Real.exp (-2 * (T : ℝ) * (2 * γ * ε) ^ 2) < 1) :
    ∃ (rs : Fin T → RandPair k) (c₀ c₁ : ℝ),
      |c₀| + (T : ℝ) * |c₁| ≤ 1 / γ ∧
      ∀ x : X,
        |c₀ + (∑ t : Fin T, c₁ * ((C (randAct (rs t) (M x))).toNat : ℝ)) -
          ((detHessenberg (M x)).toNat : ℝ)| < ε := by
  classical
  have hNR_pos : (0 : ℝ) < Fintype.card (RandPair k) := Nat.cast_pos.mpr Fintype.card_pos
  let p (b : Bool) : ℝ :=
    (#{u : UpperIdx k → Bool | detHessenberg u = b ∧ C u = true} : ℝ) / Fintype.card (RandPair k)
  have hgap : 2 * γ ≤ p true - p false := by
    have hcnt : #{u : UpperIdx k → Bool | C u = detHessenberg u} +
        #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} =
        #{u : UpperIdx k → Bool | detHessenberg u = true ∧ C u = true} +
          Fintype.card (RandPair k) := by
      rw [← card_detHessenberg_eq hk false]
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by cases detHessenberg u <;> cases C u <;> decide
    have htot := congrArg (Nat.cast (R := ℝ)) (two_mul_card_randPair hk)
    have hcntR := congrArg (Nat.cast (R := ℝ)) hcnt
    push_cast at htot hcntR
    rw [← htot] at hagree
    rw [← sub_div, le_div_iff₀ hNR_pos]
    linarith
  have hgap_pos : 0 < p true - p false := by linarith
  have hp0_le1 : p false ≤ 1 := (div_le_one hNR_pos).mpr <| by
    exact_mod_cast (Finset.card_le_card fun u hu => by grind).trans_eq
      (card_detHessenberg_eq hk false)
  obtain ⟨rs, hrs⟩ := Cslib.Probability.PMF.exists_samples_avg_close
    (fun x r => C (randAct r (M x))) hT (mul_pos hgap_pos hε).le <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
      nlinarith [show (2 * γ * ε) ^ 2 ≤ ((p true - p false) * ε) ^ 2 by gcongr,
        Nat.cast_nonneg (α := ℝ) T]) (by positivity)).trans_lt hunion
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨rs, -p false / (p true - p false), 1 / (T * (p true - p false)), ?_, fun x => ?_⟩
  · rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ p false), abs_of_pos hgap_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (T * (p true - p false)))]
    calc p false / (p true - p false) + T * (1 / (T * (p true - p false))) =
          (p false + 1) / (p true - p false) := by field_simp
      _ ≤ (1 + 1) / (2 * γ) := by gcongr
      _ = 1 / γ := by ring
  · rw [← Finset.mul_sum, show -p false / (p true - p false) +
        1 / (T * (p true - p false)) * ∑ t : Fin T, ((C (randAct (rs t) (M x))).toNat : ℝ) -
        ((detHessenberg (M x)).toNat : ℝ) =
        ((∑ t : Fin T, ((C (randAct (rs t) (M x))).toNat : ℝ)) / T - p (detHessenberg (M x))) /
          (p true - p false) by
      cases detHessenberg (M x) <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;>
        field_simp <;> ring,
      abs_div, abs_of_pos hgap_pos, div_lt_iff₀ hgap_pos]
    simpa only [p, ← card_randAct_eq_card_fiber hk C (M x), mul_comm ε] using hrs x

end Cslib.Circuits.Boolean
