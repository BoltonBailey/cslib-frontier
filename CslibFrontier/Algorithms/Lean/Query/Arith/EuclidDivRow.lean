/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Arith.BulkOps
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import Mathlib.Tactic.Ring

/-!
# Field queries for one row of the extended Euclidean algorithm

`Cslib.Query.euclidDivRow` processes the quotient positions in descending order. Each
coefficient updates both the dividend and a companion polynomial, so the program needs
no separate multiplication by the quotient. It uses only `[Zero F]` for padding.
Field arithmetic goes through `FieldQuery`. The count excludes indexing and control flow.

This is an original implementation of one division in the key equation solver of
[Roth2006], §6.6, Figure 6.2, Step 2, pp. 195–196. The two outputs are the next remainder
and the next coefficient of the syndrome in the Bézout identity.

## Main results

* `Cslib.Query.eval_euclidDivRow` identifies the two outputs over any field.
* `Cslib.Query.cost_euclidDivRow` counts the queries for any oracle.
-/

public section

namespace Cslib.Query

open FieldQuery Polynomial

variable {F : Type}

/-- The updated pair of polynomials, given by their coefficients in ascending order. -/
structure EuclidDivRow (F : Type) where
  /-- Remainder after the division. -/
  remainder : ℕ → F
  /-- Companion polynomial after the same row operation. -/
  companion : ℕ → F

private def subShift [Zero F] (n k : ℕ) (c : F) (a b : ℕ → F) :
    FreeM (FieldQuery F) (ℕ → F) := do
  let w ← List.Vector.mOfFn fun i : Fin n => do
    let x ← doMul c (if k ≤ i.val then b (i.val - k) else 0)
    doSub (a i.val) x
  return fun i => if h : i < n then w.get ⟨i, h⟩ else 0

/-- Divide `a` by `b` of degree `m` using `d` quotient positions. Apply each subtraction
simultaneously to `u` using `v` in place of `b`. Both outputs retain the first `n` coefficients,
padded by zero thereafter. -/
def euclidDivRow [Zero F] (n d m : ℕ) (a b u v : ℕ → F) :
    FreeM (FieldQuery F) (EuclidDivRow F) :=
  match d with
  | 0 => pure ⟨fun i => if i < n then a i else 0, fun i => if i < n then u i else 0⟩
  | k + 1 => do
    let inv ← doInv (b m)
    let c ← doMul (a (m + k)) inv
    let a' ← subShift n k c a b
    let u' ← subShift n k c u v
    euclidDivRow n k m a' b u' v

/-- Each quotient position takes one inversion, one multiplication and two passes of
`n` multiplications and `n` subtractions. -/
theorem cost_euclidDivRow [Zero F] (oracle : {ι : Type} → FieldQuery F ι → ι)
    (n d m : ℕ) (a b u v : ℕ → F) :
    (euclidDivRow n d m a b u v).cost oracle (fun _ => (1 : ℕ)) = d * (4 * n + 2) := by
  induction d generalizing a u with
  | zero => simp [euclidDivRow]
  | succ k ih =>
    simp only [euclidDivRow, FreeM.cost_bind, doInv, doMul, FreeM.cost_lift, ih, subShift,
      FreeM.cost_mOfFn, doSub, FreeM.cost_pure, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring

variable [Field F]

private theorem eval_subShift {n : ℕ} (k : ℕ) (c : F) (a b : F[X]) {f : ℕ → F}
    (hf : ∀ i < n, f i = a.coeff i) (i : ℕ) (hi : i < n) :
    (subShift n k c f b.coeff).eval honest i = (a - C c * X ^ k * b).coeff i := by
  simp [subShift, doMul, doSub, honest, hi, hf i hi, mul_assoc, coeff_X_pow_mul']

private theorem cancel_degree_lt {a b : F[X]} {k : ℕ} (hb : b ≠ 0)
    (ha : a.degree < ↑(b.natDegree + (k + 1))) :
    (a - C (a.coeff (b.natDegree + k) * b.leadingCoeff⁻¹) * X ^ k * b).degree <
      ↑(b.natDegree + k) := by
  rw [degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
  rcases eq_or_lt_of_le hi with rfl | h
  · rw [Nat.add_sub_cancel, coeff_natDegree, mul_assoc,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hb), mul_one, sub_self]
  · rw [ha i (by omega), coeff_eq_zero_of_natDegree_lt (p := b) (by omega), mul_zero, sub_self]

private theorem pad_eq_coeff {n : ℕ} {a : F[X]} {f : ℕ → F} (ha : a.degree < ↑n)
    (hf : ∀ i < n, f i = a.coeff i) :
    (fun i => if i < n then f i else 0) = a.coeff := by
  funext i
  split
  · exact hf i ‹_›
  · exact ((degree_lt_iff_coeff_zero a n).mp ha i (by omega)).symm

private theorem eval_div_aux {n d : ℕ} (a b u v : F[X]) (hb : b ≠ 0)
    (ha : a.degree < ↑(b.natDegree + d)) (hn : b.natDegree + d ≤ n)
    (hu : (u - a / b * v).degree < ↑n)
    {f g : ℕ → F} (hf : ∀ i < n, f i = a.coeff i) (hg : ∀ i < n, g i = u.coeff i) :
    (euclidDivRow n d b.natDegree f b.coeff g v.coeff).eval honest =
      ⟨(a % b).coeff, (u - a / b * v).coeff⟩ := by
  induction d generalizing a u f g with
  | zero =>
    have h : a.degree < b.degree := by rwa [degree_eq_natDegree hb]
    rw [(Polynomial.div_eq_zero_iff hb).mpr h, zero_mul, sub_zero] at hu ⊢
    rw [(mod_eq_self_iff hb).mpr h, euclidDivRow, FreeM.eval_pure,
      pad_eq_coeff (ha.trans_le (Nat.cast_le.mpr hn)) hf, pad_eq_coeff hu hg]
  | succ k ih =>
    let c := a.coeff (b.natDegree + k) * b.leadingCoeff⁻¹
    let q := C c * X ^ k
    have hdiv : a / b = (a - q * b) / b + q := by
      simpa only [Polynomial.add_div, mul_div_cancel_right₀ q hb] using
        congrArg (· / b) (sub_add_cancel a (q * b)).symm
    have hcomp : u - a / b * v = (u - q * v) - (a - q * b) / b * v := by
      rw [hdiv, add_mul, add_comm, sub_add_eq_sub_sub]
    have hmod : a % b = (a - q * b) % b :=
      mod_eq_of_dvd_sub (by simpa only [sub_sub_cancel] using dvd_mul_left b q)
    rw [hcomp] at hu ⊢
    rw [hmod]
    simp only [euclidDivRow, FreeM.eval_bind, doInv, doMul, FreeM.eval_lift, honest,
      coeff_natDegree, hf (b.natDegree + k) (by omega)]
    exact ih _ _ (cancel_degree_lt hb ha) (by omega) hu
      (eval_subShift k c a b hf) (eval_subShift k c u v hg)

/-- Honest evaluation yields the Euclidean remainder and the result of subtracting the
same quotient times `v` from `u`. The quotient positions must cover the dividend and fit
the buffer. Only the final companion has to fit. -/
theorem eval_euclidDivRow {n d : ℕ} (a b u v : F[X]) (hb : b ≠ 0)
    (ha : a.degree < ↑(b.natDegree + d)) (hn : b.natDegree + d ≤ n)
    (hu : (u - a / b * v).degree < ↑n) :
    (euclidDivRow n d b.natDegree a.coeff b.coeff u.coeff v.coeff).eval honest =
      ⟨(a % b).coeff, (u - a / b * v).coeff⟩ :=
  eval_div_aux a b u v hb ha hn hu (fun _ _ => rfl) (fun _ _ => rfl)

end Cslib.Query
