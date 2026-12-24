/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Basic definitions and reflected-Gray closed forms for Murty's P-LCP family

Core definitions, backward-substitution reflected-Gray closed forms, and the exact affine Lemke
cone value formula along `q_2 + t • 1` for Murty's parametric unit upper-triangular LCP family
(Murty, 1978) over an arbitrary linearly ordered field `K`.

## Main definitions

* `Cslib.Algorithms.Lean.LCP.LCPInstance`, `Cslib.Algorithms.Lean.LCP.LCPSolution`,
  `Cslib.Algorithms.Lean.LCP.IsPMatrix`, `Cslib.Algorithms.Lean.LCP.murtyUpperMatrix`,
  `Cslib.Algorithms.Lean.LCP.murtyScaledRhs`, `Cslib.Algorithms.Lean.LCP.murtyLCP`,
  `Cslib.Algorithms.Lean.LCP.murtyUniqueSolution`, `Cslib.Algorithms.Lean.LCP.compW`,
  `Cslib.Algorithms.Lean.LCP.compZ`, `Cslib.Algorithms.Lean.LCP.upperBasicValOfVec`,
  `Cslib.Algorithms.Lean.LCP.upperBasicVal`,
  `Cslib.Algorithms.Lean.LCP.upperBasicSolution`, `Cslib.Algorithms.Lean.LCP.grayBasis`.

## Main results

* `Cslib.Algorithms.Lean.LCP.compW_sub_mulVec_compZ_upperBasicVal`,
  `Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray`,
  `Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray_neg_iff`,
  `Cslib.Algorithms.Lean.LCP.compW_compZ_murty_top`,
  `Cslib.Algorithms.Lean.LCP.lemkeConeVal_eq`.

## References

* [K. G. Murty, *Computational complexity of complementary pivot methods*][Murty1978]
* [C. E. Lemke, *Bimatrix equilibrium points and mathematical programming*][Lemke1965]
* [H. Samelson, R. M. Thrall, and O. Wesler,
  *A partition theorem for Euclidean n-space*][SamelsonThrallWesler1958]
* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
-/

public section

namespace Cslib.Algorithms.Lean.LCP

open Finset Matrix Cslib.Algorithms.Lean.Simplex

/-! ### 1. Linear Complementarity Problems and Murty's Parametric Family -/

/-- A linear complementarity problem `LCP(M, q)` in dimension `n` over a scalar type `K`:
find `w, z : Fin n → K` with `w - M *ᵥ z = q`, `w ≥ 0`, `z ≥ 0`, and `w_i * z_i = 0`. -/
structure LCPInstance (n : ℕ) (K : Type*) where
  /-- The `n × n` complementarity matrix `M`. -/
  mat : Matrix (Fin n) (Fin n) K
  /-- The right-hand side vector `q`. -/
  rhs : Fin n → K

/-- A solution `(w, z)` to `L : LCPInstance n K`. -/
structure LCPSolution {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] (L : LCPInstance n K) where
  /-- The slack vector `w`. -/
  w : Fin n → K
  /-- The decision vector `z`. -/
  z : Fin n → K
  /-- The linear complementarity equation `w - M *ᵥ z = q`. -/
  eq_rhs : w - L.mat *ᵥ z = L.rhs
  /-- Componentwise nonnegativity of `w`. -/
  nonneg_w : ∀ i, 0 ≤ w i
  /-- Componentwise nonnegativity of `z`. -/
  nonneg_z : ∀ i, 0 ≤ z i
  /-- Complementarity `w_i * z_i = 0` for every coordinate `i`. -/
  comp : ∀ i, w i * z i = 0

/-- Extensionality for LCP solutions: two solutions with the same `w` and `z` are equal. -/
@[ext]
theorem LCPSolution.ext {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] {L : LCPInstance n K}
    {s₁ s₂ : LCPSolution L} (hw : s₁.w = s₂.w) (hz : s₁.z = s₂.z) : s₁ = s₂ :=
  match s₁, s₂, hw, hz with
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl => rfl

/-- A matrix `M` is a **P-matrix** if every principal minor `det(M_{S,S})` is strictly positive. -/
@[expose] def IsPMatrix {n : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ S : Finset (Fin n), 0 < (M.submatrix (Subtype.val : S → Fin n) Subtype.val).det

/-- Murty's parametric unit upper-triangular matrix `M_α = (avisChvatalMatrix α n)ᵀ`, with `1` on
the diagonal, `2 * α ^ (j - i)` for `i < j`, and `0` for `j < i`. -/
@[expose] def murtyUpperMatrix {K : Type*} [Field K] (α : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  (Simplex.avisChvatalMatrix α n)ᵀ

/-- Murty's scaled right-hand side `q_α = -avisChvatalObj α n`, i.e.
`q_α(i) = -(α ^ (n - 1 - i))`. -/
@[expose] def murtyScaledRhs {K : Type*} [Field K] (α : K) (n : ℕ) : Fin n → K :=
  -Simplex.avisChvatalObj α n

/-- Murty's parametric P-matrix LCP instance `(murtyUpperMatrix α n, murtyScaledRhs α n)`. -/
@[expose] def murtyLCP {K : Type*} [Field K] (α : K) (n : ℕ) : LCPInstance n K :=
  ⟨murtyUpperMatrix α n, murtyScaledRhs α n⟩

private theorem murtyUpperMatrix_apply {K : Type*} [Field K] (α : K) (n : ℕ) (i j : Fin n) :
    murtyUpperMatrix α n i j =
      if (i : ℕ) < j then 2 * α ^ ((j : ℕ) - i) else if (i : ℕ) = j then 1 else 0 := rfl

/-- Diagonal entries of `murtyUpperMatrix α n` equal `1`. -/
theorem murtyUpperMatrix_diag {K : Type*} [Field K] (α : K) (n : ℕ) (i : Fin n) :
    murtyUpperMatrix α n i i = 1 := by
  simp only [murtyUpperMatrix_apply, lt_self_iff_false, ↓reduceIte]

/-- Entries strictly below the diagonal of `murtyUpperMatrix α n` equal `0`. -/
theorem murtyUpperMatrix_of_gt {K : Type*} [Field K] (α : K) (n : ℕ) {i j : Fin n}
    (h : j < i) : murtyUpperMatrix α n i j = 0 := by
  simp only [murtyUpperMatrix_apply, show ¬(i : ℕ) < j from not_lt.mpr h.le,
    show (i : ℕ) ≠ j from ne_of_gt h, ↓reduceIte]

/-- The explicit unique solution to `murtyLCP α n` for `0 ≤ α`: `z = e_{n-1}` and
`w_i = α ^ (n - 1 - i)` for `i < n - 1`, `w_{n-1} = 0`. -/
@[expose] def murtyUniqueSolution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) : LCPSolution (murtyLCP α n) where
  w i := if i.val = n - 1 then 0 else α ^ (n - 1 - i.val)
  z i := if i.val = n - 1 then 1 else 0
  eq_rhs := funext fun i => by
    have hi_lt := i.isLt
    set last : Fin n := ⟨n - 1, by omega⟩
    simp only [Pi.sub_apply, murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single last
      (fun j _ hj => by simp [show j.val ≠ n - 1 from fun h => hj (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ last) h)]
    by_cases hi : i.val = n - 1
    · rw [show i = last from Fin.ext hi]
      simp [last, murtyUpperMatrix_diag]
    · simp only [hi, last, ↓reduceIte, mul_one, murtyUpperMatrix_apply, show i.val < n - 1 by omega]
      ring
  nonneg_w i := by split_ifs <;> simp [pow_nonneg hα]
  nonneg_z i := by split_ifs <;> simp
  comp i := by split_ifs <;> simp

/-! ### 2. Complementary Bases and Backward Substitution -/

/-- The slack vector `w` determined by a complementary basis `B : Fin n → Bool` (`B i = true`
means `z_i` is basic, so `w_i = 0`; `B i = false` means `w_i` is basic, so `w_i = x_i`) and basic
values `x : Fin n → K`. -/
@[expose] def compW {n : ℕ} {K : Type*} [Zero K] (B : Fin n → Bool) (x : Fin n → K) : Fin n → K :=
  fun i => if B i then 0 else x i

/-- The decision vector `z` determined by a complementary basis `B : Fin n → Bool` (`B i = true`
means `z_i` is basic, so `z_i = x_i`; `B i = false` means `w_i` is basic, so `z_i = 0`) and basic
values `x : Fin n → K`. -/
@[expose] def compZ {n : ℕ} {K : Type*} [Zero K] (B : Fin n → Bool) (x : Fin n → K) : Fin n → K :=
  fun i => if B i then x i else 0

/-- Materialized backward-substitution vector `x : Vector K n` solving
`compW B x - M *ᵥ compZ B x = q` for a unit upper-triangular matrix `M` and materialized
complementary basis `bVec : Vector Bool n`, computed from `n - 1` down to `0` into a single
`Vector K n` so previously solved coordinates are read directly (no running-time bound is
proved). -/
@[expose] def upperBasicValOfVec {n : ℕ} {K : Type*} [Ring K] (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (bVec : Vector Bool n) : Vector K n :=
  Fin.foldl n (fun acc k =>
    let i : Fin n := ⟨n - 1 - k.val, by omega⟩
    let s : K :=
      Fin.foldl k.val (fun sum r =>
        let j : Fin n := ⟨n - 1 - r.val, by omega⟩
        if bVec[j] then sum + M i j * acc[j] else sum) 0
    let t := q i + s
    acc.set i.val (if bVec[i] then -t else t) i.isLt) (Vector.replicate n 0)

/-- The unique complementary basic value vector `x` solving `compW B x - M *ᵥ compZ B x = q` for a
unit upper-triangular matrix `M`, computed by materialized backward substitution from `n - 1` down
to `0` (`upperBasicValOfVec`). -/
@[expose, macro_inline] def upperBasicVal {n : ℕ} {K : Type*} [Ring K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) : Fin n → K :=
  have x : Vector K n := upperBasicValOfVec M q (Vector.ofFn B)
  fun i => x[i]

section BackwardSub

variable {n : ℕ} {K : Type*} [Ring K]

private theorem upperBasicValOfVec_inner_sum (M : Matrix (Fin n) (Fin n) K) (B : Fin n → Bool)
    (acc : Vector K n) (i : Fin n) {m : ℕ} (hm : m ≤ n) :
    Fin.foldl m (fun sum r =>
        if B ⟨n - 1 - r.val, by omega⟩ then
          sum + M i ⟨n - 1 - r.val, by omega⟩ * acc[n - 1 - r.val]
        else sum) (0 : K) =
      ∑ j : Fin n, if n - m ≤ j.val then M i j * (if B j then acc[j] else 0) else 0 := by
  induction m with
  | zero => simp [fun j : Fin n => not_le.mpr j.isLt]
  | succ m ih =>
    set j₀ : Fin n := ⟨n - 1 - m, by omega⟩
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hm), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (s := Finset.univ) _ (Finset.mem_univ j₀),
      ite_eq_right (show ¬(n - m ≤ j₀.val) by dsimp only [j₀]; omega), zero_add,
      ite_eq_left (show n - (m + 1) ≤ j₀.val by dsimp only [j₀]; omega),
      Finset.sum_congr rfl (fun j hj => by
        have hne : j.val ≠ n - 1 - m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        exact if_congr (by omega : n - m ≤ j.val ↔ n - (m + 1) ≤ j.val) rfl rfl)]
    cases hB : B j₀ <;> simp [hB, j₀, add_comm]

private theorem upperBasicVal_eq (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool)
    (i : Fin n) :
    let t := q i + ∑ j : Fin n,
      if i.val < j.val then M i j * (if B j then upperBasicVal M q B j else 0) else 0
    upperBasicVal M q B i = if B i then -t else t := by
  let bVec : Vector Bool n := Vector.ofFn B
  let step (acc : Vector K n) (r : Fin n) : Vector K n :=
    let idx : Fin n := ⟨n - 1 - r.val, by omega⟩
    let s : K := Fin.foldl r.val (fun sum u =>
      let j : Fin n := ⟨n - 1 - u.val, by omega⟩
      if bVec[j] then sum + M idx j * acc[j] else sum) 0
    let t := q idx + s
    acc.set idx.val (if bVec[idx] then -t else t) idx.isLt
  let pref (m : ℕ) (hm : m ≤ n) : Vector K n :=
    Fin.foldl m (fun acc r => step acc ⟨r.val, by omega⟩) (Vector.replicate n 0)
  have hstable : ∀ {k m : ℕ} (hk : k ≤ n) (hm : m ≤ n), k ≤ m → ∀ {idx : Fin n},
      n - 1 - idx.val < k → (pref m hm)[idx] = (pref k hk)[idx] := by
    intro k m hk hm hkm idx hidx
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      rw [show pref (m + 1) hm = step (pref m (by omega)) ⟨m, by omega⟩ from Fin.foldl_succ_last ..]
      simp only [step, Fin.getElem_fin, Vector.getElem_set]
      rw [ite_eq_right (by omega : n - 1 - m ≠ idx.val)]
      exact ih (by omega)
  change (pref n le_rfl)[i] = _
  set k := n - 1 - i.val
  have hi : (⟨n - 1 - k, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  rw [hstable (show k + 1 ≤ n by omega) le_rfl (by omega) (Nat.lt_succ_self k),
    show pref (k + 1) (by omega) = step (pref k (by omega)) ⟨k, by omega⟩ from
      Fin.foldl_succ_last ..]
  simp only [step, hi, Fin.getElem_fin, Vector.getElem_set, bVec, Vector.getElem_ofFn]
  rw [ite_eq_left (by omega : n - 1 - k = i.val),
    upperBasicValOfVec_inner_sum M B (pref k (by omega)) i (by omega)]
  have hsum :
      (∑ j : Fin n, if n - k ≤ j.val then M i j * (if B j then (pref k (by omega))[j] else 0)
        else 0) =
      ∑ j : Fin n, if i.val < j.val then M i j * (if B j then (pref n le_rfl)[j] else 0) else 0 :=
    Finset.sum_congr rfl fun j _ => by
      simp only [show (n - k ≤ j.val) ↔ i.val < j.val by omega]
      split_ifs <;>
        first | rfl | rw [hstable (by omega) le_rfl (by omega) (show n - 1 - j.val < k by omega)]
  rw [hsum]
  rfl

private theorem upper_sum_split {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (B : Fin n → Bool) (x : Fin n → K) (i : Fin n) :
    (∑ j : Fin n, M i j * (if B j then x j else 0)) =
      (if B i then x i else 0) +
      ∑ j : Fin n, if i.val < j.val then M i j * (if B j then x j else 0) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_mul]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl _), zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hij
  · simp [not_lt.mpr hji.le, hupper i j hji]
  · simp [show i.val < j.val from hij]

private theorem comp_row_eq_iff {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (q : Fin n → K) (B : Fin n → Bool) (x : Fin n → K) (i : Fin n) :
    (compW B x - M *ᵥ compZ B x) i = q i ↔
      x i =
        let t := q i + ∑ j : Fin n, if i.val < j.val then M i j * (if B j then x j else 0) else 0
        if B i then -t else t := by
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct]
  rw [upper_sum_split hdiag hupper B x i]
  cases B i <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, zero_sub]
  · exact ⟨fun h => eq_add_of_sub_eq h, fun h => sub_eq_of_eq_add h⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]
      abel
    · rw [h]
      abel

private theorem eq_upperBasicVal_of_comp_eq {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B : Fin n → Bool} {x : Fin n → K}
    (hx : compW B x - M *ᵥ compZ B x = q) :
    x = upperBasicVal M q B := by
  have hstep : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → x i = upperBasicVal M q B i :=
    fun d => Nat.strong_induction_on d fun d ih i hid => by
      have hsum :
          (∑ j : Fin n, if i.val < j.val then M i j * (if B j then x j else 0) else 0) =
          (∑ j : Fin n, if i.val < j.val then
            M i j * (if B j then upperBasicVal M q B j else 0) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          split_ifs <;> first | rfl | rw [ih (n - 1 - j.val) (by omega) j rfl]
      rw [(comp_row_eq_iff hdiag hupper q B x i).mp (congrFun hx i), upperBasicVal_eq M q B i, hsum]
  exact funext fun i => hstep (n - 1 - i.val) i rfl

end BackwardSub

/-- For a unit upper-triangular matrix `M`, `upperBasicVal M q B` satisfies the complementary
system `compW B x - M *ᵥ compZ B x = q`. -/
theorem compW_sub_mulVec_compZ_upperBasicVal {n : ℕ} {K : Type*} [Ring K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (q : Fin n → K) (B : Fin n → Bool) :
    compW B (upperBasicVal M q B) - M *ᵥ compZ B (upperBasicVal M q B) = q :=
  funext fun i => (comp_row_eq_iff hdiag hupper q B _ i).mpr (upperBasicVal_eq M q B i)

/-- Construct an `LCPSolution ⟨M, q⟩` from any complementary basis `B` of a unit upper-triangular
matrix `M` whose `upperBasicVal` is componentwise nonnegative. -/
@[expose] def upperBasicSolution {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (q : Fin n → K) (B : Fin n → Bool)
    (hfeas : ∀ i : Fin n, 0 ≤ upperBasicVal M q B i) : LCPSolution ⟨M, q⟩ where
  w := compW B (upperBasicVal M q B)
  z := compZ B (upperBasicVal M q B)
  eq_rhs := compW_sub_mulVec_compZ_upperBasicVal hdiag hupper q B
  nonneg_w i := by cases h : B i <;> simp [compW, h, hfeas i]
  nonneg_z i := by cases h : B i <;> simp [compZ, h, hfeas i]
  comp i := by cases h : B i <;> simp [compW, compZ, h]

/-! ### 3. Reflected-Gray Complementary Bases and Closed-Form Basic Values -/

/-- The reflected-Gray complementary basis `B(N)` on `Fin n`: coordinate `k` is basic in `z` iff
`KleeMinty.flipped N k = true`. -/
@[expose] def grayBasis (n N : ℕ) : Fin n → Bool :=
  fun k => Simplex.KleeMinty.flipped N k.val

/-- At `N = 0`, `grayBasis n 0` is the all-slack basis `fun _ => false`. -/
theorem grayBasis_zero (n : ℕ) : grayBasis n 0 = fun _ => false :=
  funext fun i => by simp [grayBasis, Simplex.KleeMinty.flipped]

private theorem murty_comp_row_of_telescope {K : Type*} [Field K] {n N : ℕ} (α : K)
    (c : Fin n → K) (U : Fin n → ℕ → K) (q : Fin n → K)
    (hstep : ∀ r j : Fin n, r.val < j.val →
      murtyUpperMatrix α n r j *
        (if grayBasis n N j then (-Simplex.KleeMinty.bitSign N j.val) * c j else 0) =
        U r j.val - U r (j.val + 1))
    (hUn : ∀ r, U r n = 0)
    (hrow : ∀ r, (-Simplex.KleeMinty.bitSign N (r.val + 1)) * c r - U r (r.val + 1) = q r) :
    let x : Fin n → K := fun j => (-Simplex.KleeMinty.bitSign N j.val) * c j
    compW (grayBasis n N) x - murtyUpperMatrix α n *ᵥ compZ (grayBasis n N) x = q := by
  intro x
  funext r
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct]
  rw [upper_sum_split (murtyUpperMatrix_diag α n) (fun _ _ h => murtyUpperMatrix_of_gt α n h)
    (grayBasis n N) x r]
  have hsum : (∑ j : Fin n, if r.val < j.val then
        murtyUpperMatrix α n r j * (if grayBasis n N j then x j else 0) else 0) =
      U r (r.val + 1) := by
    have hfilt : (Finset.range n).filter (fun j => r.val < j) = Finset.Ico (r.val + 1) n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hcongr :
        (∑ j : Fin n, if r.val < j.val then
          murtyUpperMatrix α n r j * (if grayBasis n N j then x j else 0) else 0) =
        ∑ j : Fin n, if r.val < j.val then U r j.val - U r (j.val + 1) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hrj : r.val < j.val
        · simp only [hrj, ↓reduceIte, x]
          exact hstep r j hrj
        · simp only [hrj, ↓reduceIte]
    rw [hcongr,
      Fin.sum_univ_eq_sum_range (fun j => if r.val < j then U r j - U r (j + 1) else 0) n,
      ← Finset.sum_filter, hfilt, Finset.sum_Ico_eq_sum_range]
    simpa only [add_zero, show r.val + 1 + (n - (r.val + 1)) = n by omega, add_assoc, hUn r,
      sub_zero] using Finset.sum_range_sub' (fun k => U r (r.val + 1 + k)) (n - (r.val + 1))
  have hdiag : (if grayBasis n N r then (0 : K) else x r) -
      (if grayBasis n N r then x r else 0) = (-Simplex.KleeMinty.bitSign N (r.val + 1)) * c r := by
    have hf := Simplex.KleeMinty.bitSign_succ (K := K) N r.val
    cases hfl : grayBasis n N r <;>
      simp only [grayBasis] at hfl <;>
      simp only [x, hfl, Bool.false_eq_true, ↓reduceIte] at hf ⊢ <;>
      rw [hf] <;> ring
  rw [hsum, sub_add_eq_sub_sub, hdiag, hrow r]

/-- **Reflected-Gray closed-form basic value (`murtyBasicVal_gray`):** at complementary basis
`grayBasis n N` (`N < 2 ^ n`), the basic value at coordinate `i` of `murtyLCP α n` is identically
`(-Simplex.KleeMinty.bitSign N i) * α ^ (n - 1 - i)`. -/
theorem murtyBasicVal_gray {K : Type*} [Field K] (α : K) {n N : ℕ} (hN : N < 2 ^ n) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i =
      (-Simplex.KleeMinty.bitSign N i.val) * α ^ (n - 1 - i.val) := by
  let b : ℕ → K := fun k => if N.testBit k then 1 else 0
  have hx := murty_comp_row_of_telescope (N := N) α (fun j => α ^ (n - 1 - j.val))
    (fun r k => 2 * α ^ (n - 1 - r.val) * b k) (murtyScaledRhs α n)
    (fun r j hrj => by
      have hpow : α ^ (j.val - r.val) * α ^ (n - 1 - j.val) = α ^ (n - 1 - r.val) := by
        rw [← pow_add, show j.val - r.val + (n - 1 - j.val) = n - 1 - r.val by omega]
      simp only [murtyUpperMatrix_apply, hrj, ↓reduceIte, grayBasis, Simplex.KleeMinty.flipped,
        Simplex.KleeMinty.bitSign, b]
      rcases Bool.eq_false_or_eq_true (N.testBit j.val) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (N.testBit (j.val + 1)) with h2 | h2 <;>
        simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self, one_mul, neg_mul, sub_zero,
          zero_sub, mul_neg, neg_neg]
      · linear_combination (2 : K) * hpow
      · linear_combination -(2 : K) * hpow)
    (fun r => by simp [b, Nat.testBit_lt_two_pow hN])
    (fun r => by
      simp only [murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj]
      cases h : N.testBit (r.val + 1) <;>
        simp only [Simplex.KleeMinty.bitSign, b, h, Bool.false_eq_true, ↓reduceIte] <;> ring)
  exact (congrFun (eq_upperBasicVal_of_comp_eq (murtyUpperMatrix_diag α n)
    (fun _ _ h => murtyUpperMatrix_of_gt α n h) hx) i).symm

/-- For `α > 0` and `N < 2 ^ n`, coordinate `i` of `murtyLCP α n` is negative at `grayBasis n N`
if and only if bit `i` of `N` is `false`. -/
theorem murtyBasicVal_gray_neg_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i < 0 ↔
      N.testBit i.val = false := by
  rw [murtyBasicVal_gray α hN i]
  have hpow : (0 : K) < α ^ (n - 1 - i.val) := pow_pos hα _
  cases hbit : N.testBit i.val <;> simp [Simplex.KleeMinty.bitSign, hbit, hpow, hpow.le]

/-- At `α > 0`, `grayBasis n N` (`N < 2 ^ n`) is feasible for `murtyLCP α n` iff `N = 2 ^ n - 1`. -/
theorem murtyBasicVal_nonneg_iff_top {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n) :
    (∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
      (grayBasis n N) i) ↔ N = 2 ^ n - 1 := by
  refine ⟨fun h => ?_, fun h i => not_lt.mp fun hlt => ?_⟩
  · by_contra hne
    obtain ⟨j, hj_lt, hj0, _⟩ := Nat.exists_lowest_zero (by omega : N < 2 ^ n - 1)
    exact not_lt.mpr (h ⟨j, hj_lt⟩) ((murtyBasicVal_gray_neg_iff hα hN ⟨j, hj_lt⟩).mpr hj0)
  · have hbit := (murtyBasicVal_gray_neg_iff hα hN i).mp hlt
    simp [h, Nat.testBit_two_pow_sub_one, i.isLt] at hbit

/-- For `0 ≤ α`, evaluating `(compW B x, compZ B x)` at the top reflected-Gray basis
`B = grayBasis n (2 ^ n - 1)` and `x = upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) B`
recovers `murtyUniqueSolution hα n`. -/
theorem compW_compZ_murty_top {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) :
    compW (grayBasis n (2 ^ n - 1))
        (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n (2 ^ n - 1))) =
      (murtyUniqueSolution hα n).w ∧
    compZ (grayBasis n (2 ^ n - 1))
        (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n (2 ^ n - 1))) =
      (murtyUniqueSolution hα n).z := by
  have hval (i : Fin n) :
      upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n (2 ^ n - 1)) i =
        α ^ (n - 1 - i.val) := by
    rw [murtyBasicVal_gray α (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos) i]
    simp [Simplex.KleeMinty.bitSign, Nat.testBit_two_pow_sub_one, i.isLt]
  have hbasis (i : Fin n) : grayBasis n (2 ^ n - 1) i = decide (i.val = n - 1) := by
    have hlt := i.isLt
    simp only [grayBasis, Simplex.KleeMinty.flipped, Nat.testBit_two_pow_sub_one, hlt,
      decide_true, Bool.true_xor]
    by_cases hi : i.val = n - 1
    · simp [hi, show ¬(n - 1 + 1 < n) by omega]
    · simp [hi, show i.val + 1 < n by omega]
  constructor <;> funext i <;> by_cases hi : i.val = n - 1 <;>
    simp [compW, compZ, murtyUniqueSolution, hval, hbasis, hi]

/-! ### 4. Exact Lemke Cone Formula Along the Covering Ray -/

private theorem murtyBasicVal_ones_gray {K : Type*} [Field K] {n N : ℕ} (hN : N < 2 ^ n) :
    let y : Fin n → K := fun j =>
      (-Simplex.KleeMinty.bitSign N j.val) * (-((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K))
    compW (grayBasis n N) y - murtyUpperMatrix (2 : K) n *ᵥ compZ (grayBasis n N) y =
      fun _ => (1 : K) :=
  murty_comp_row_of_telescope (N := N) (2 : K)
    (fun j => -((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K))
    (fun r k => (2 : K) ^ (k - r.val) *
      (if N.testBit k then -((N / 2 ^ k + 1 : ℕ) : K) else ((N / 2 ^ k : ℕ) : K)))
    (fun _ => 1)
    (fun r j hrj => by
      have hpow : (2 : K) ^ (j.val + 1 - r.val) = 2 * (2 : K) ^ (j.val - r.val) := by
        rw [show j.val + 1 - r.val = (j.val - r.val) + 1 by omega, pow_succ']
      have hd : N / 2 ^ j.val = 2 * (N / 2 ^ (j.val + 1)) + (N.testBit j.val).toNat := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.toNat_testBit, Nat.div_add_mod]
      simp only [murtyUpperMatrix_apply, hrj, ↓reduceIte, grayBasis, Simplex.KleeMinty.flipped,
        Simplex.KleeMinty.bitSign]
      rcases Bool.eq_false_or_eq_true (N.testBit j.val) with hbj | hbj <;>
        rcases Bool.eq_false_or_eq_true (N.testBit (j.val + 1)) with hbj1 | hbj1 <;>
        simp only [hbj, hbj1, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, ↓reduceIte, mul_zero,
          add_zero] at hd ⊢ <;>
        rw [hd, hpow] <;>
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;> ring)
    (fun r => by simp [Nat.testBit_lt_two_pow hN, Nat.div_eq_of_lt hN])
    (fun r => by
      simp only [Nat.add_sub_cancel_left, pow_one]
      cases hb : N.testBit (r.val + 1) <;>
        simp only [Simplex.KleeMinty.bitSign, hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;> ring)

private theorem compW_sub_mulVec_compZ_add_smul {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (B : Fin n → Bool) (x y : Fin n → K) (t : K) :
    compW B (fun j => x j + t * y j) - M *ᵥ compZ B (fun j => x j + t * y j) =
      (compW B x - M *ᵥ compZ B x) + t • (compW B y - M *ᵥ compZ B y) := by
  have hW : compW B (fun j => x j + t * y j) = compW B x + t • compW B y :=
    funext fun i => by cases h : B i <;> simp [compW, h]
  have hZ : compZ B (fun j => x j + t * y j) = compZ B x + t • compZ B y :=
    funext fun i => by cases h : B i <;> simp [compZ, h]
  rw [hW, hZ, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
  abel

/-- **Exact Lemke cone-interval formula (`lemkeConeVal_eq`):** for `α = 2` and covering vector
`d = 1`, the complementary basic value of `w - M_2 z = q_2 + t • 1` at `grayBasis n N`
(`N < 2 ^ n`) is identically
`(-Simplex.KleeMinty.bitSign N i) * (2 ^ (n - 1 - i) - (2 * (N / 2 ^ (i + 1)) + 1) * t)`. -/
theorem lemkeConeVal_eq {K : Type*} [Field K]
    {n N : ℕ} (hN : N < 2 ^ n) (t : K) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix (2 : K) n) (fun j => murtyScaledRhs (2 : K) n j + t)
      (grayBasis n N) i =
      (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t) := by
  let xq : Fin n → K := fun j => (-Simplex.KleeMinty.bitSign N j.val) * (2 : K) ^ (n - 1 - j.val)
  let y : Fin n → K := fun j =>
    (-Simplex.KleeMinty.bitSign N j.val) * (-((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K))
  have hq : compW (grayBasis n N) xq - murtyUpperMatrix (2 : K) n *ᵥ compZ (grayBasis n N) xq =
      murtyScaledRhs (2 : K) n := by
    rw [show xq = upperBasicVal (murtyUpperMatrix (2 : K) n) (murtyScaledRhs (2 : K) n)
      (grayBasis n N) from funext fun j => (murtyBasicVal_gray (2 : K) hN j).symm]
    exact compW_sub_mulVec_compZ_upperBasicVal (murtyUpperMatrix_diag (2 : K) n)
      (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h) _ _
  have hlin : compW (grayBasis n N) (fun j => xq j + t * y j) -
      murtyUpperMatrix (2 : K) n *ᵥ compZ (grayBasis n N) (fun j => xq j + t * y j) =
      fun j => murtyScaledRhs (2 : K) n j + t := by
    rw [compW_sub_mulVec_compZ_add_smul, hq, murtyBasicVal_ones_gray hN]
    exact funext fun j => by simp [smul_eq_mul]
  rw [← congrFun (eq_upperBasicVal_of_comp_eq (murtyUpperMatrix_diag (2 : K) n)
    (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h) hlin) i]
  simp only [xq, y]
  ring

end Cslib.Algorithms.Lean.LCP
