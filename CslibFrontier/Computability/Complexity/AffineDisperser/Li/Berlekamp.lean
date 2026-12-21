/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.List.GetD

/-!
# Deterministic Berlekamp polynomial factoring over `𝔽₂`

This module implements explicit coefficient-list arithmetic over `𝔽₂[X]`, Boolean Gaussian
elimination (`kernelVecBits`), and deterministic Berlekamp factorization
(`berlekampIrreducibleFactor`) matching the specifications of `Cslib.polyOfBits`
and `Cslib.LinearAlgebra.kernelVec`.

## Main definitions

* `Cslib.AffineDisperser.Li.polyTrim`, `polyAdd`, `polyMul`, `polyDivMod`, `polyGcd`,
  `polyComposePow`: explicit bit-list operations for `𝔽₂[X]`.
* `Cslib.AffineDisperser.Li.kernelStepBits`, `kernelBasisBits`, `kernelVecBits`:
  explicit `𝔽₂` Gaussian elimination returning a canonical nonzero kernel vector when one exists.
* `Cslib.AffineDisperser.Li.berlekampMatrix`, `berlekampStep`, `berlekampIrreducibleFactor`:
  deterministic Berlekamp factoring algorithm over `𝔽₂`.

## Main results

* `Cslib.AffineDisperser.Li.polyOfBits_polyAdd`, `polyOfBits_polyMul`,
  `polyOfBits_polyDivMod_spec`, `polyOfBits_polyGcd_dvd_left`,
  `polyOfBits_polyGcd_dvd_right`, `dvd_polyOfBits_polyGcd`, `polyOfBits_polyComposePow`:
  correctness of bit-list polynomial arithmetic.
* `Cslib.AffineDisperser.Li.bitsToZModVec_kernelVecBits_eq`,
  `Cslib.AffineDisperser.Li.mulVec_kernelVecBits`,
  `Cslib.AffineDisperser.Li.kernelVecBits_any_of_exists`: equivalence between `kernelVecBits` and
  `Cslib.LinearAlgebra.kernelVec`.
* `Cslib.AffineDisperser.Li.polyOfBits_berlekampIrreducibleFactor_dvd` and
  `Cslib.AffineDisperser.Li.irreducible_polyOfBits_berlekampIrreducibleFactor`: for every
  squarefree binary polynomial `g` of positive degree, `berlekampIrreducibleFactor g` produces an
  irreducible factor dividing `g`.

## References

* [E. R. Berlekamp, *Factoring Polynomials Over Finite Fields*, Bell System Tech. J. 46 (1967)]
* [V. Shoup, *New algorithms for finding irreducible polynomials over finite fields*][Shoup1990]
-/

public section

namespace Cslib.AffineDisperser.Li

open Cslib.BitString Cslib.LinearAlgebra Matrix Polynomial
open scoped Matrix

/-! ### Coefficient extraction and trimmed polynomial lists -/

/-- `polyOfBits` agrees with `Polynomial.ofCoeffList` under `bitEquiv.symm : Bool → ZMod 2`. -/
theorem polyOfBits_eq_ofCoeffList (l : List Bool) :
    polyOfBits l = ofCoeffList (l.map bitEquiv.symm) :=
  rfl

@[simp]
private theorem bitEquiv_symm_comp_bitEquiv : ⇑bitEquiv.symm ∘ ⇑bitEquiv = id :=
  funext bitEquiv.symm_apply_apply

@[simp]
private theorem bitEquiv_comp_bitEquiv_symm : ⇑bitEquiv ∘ ⇑bitEquiv.symm = id :=
  funext bitEquiv.apply_symm_apply

@[simp]
private theorem polyOfBits_map_bitEquiv (l : List (ZMod 2)) :
    polyOfBits (l.map bitEquiv) = ofCoeffList l := by
  simp [polyOfBits_eq_ofCoeffList]

/-- Strip trailing `false` entries from a bit-coefficient list. -/
@[expose] def polyTrim (p : List Bool) : List Bool :=
  p.foldr (fun b acc => if b || !acc.isEmpty then b :: acc else []) []

/-- `polyTrim` coincides with `Polynomial.CoeffList.trim` transported along `bitEquiv`. -/
theorem polyTrim_eq_coeffList (p : List Bool) :
    polyTrim p = (CoeffList.trim (p.map bitEquiv.symm)).map bitEquiv := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change (if b || !(polyTrim p).isEmpty then b :: polyTrim p else []) = _
    cases b <;> cases h : (CoeffList.trim (p.map bitEquiv.symm)).isEmpty <;>
      simp [CoeffList.trim_cons, ih, h, bitEquiv_symm_false, bitEquiv_symm_true,
        Bool.zero_eq_false, Bool.one_eq_true]

@[simp]
private theorem map_bitEquiv_symm_polyTrim (p : List Bool) :
    (polyTrim p).map bitEquiv.symm = CoeffList.trim (p.map bitEquiv.symm) := by
  simp [polyTrim_eq_coeffList]

/-- Trimming preserves a list ending in `true`. -/
theorem polyTrim_append_true (l : List Bool) : polyTrim (l ++ [true]) = l ++ [true] := by
  simp [polyTrim_eq_coeffList, CoeffList.trim_append_singleton, Bool.one_eq_true]

/-- Appending a trailing `false` does not change `polyTrim`. -/
@[simp]
theorem polyTrim_append_false (l : List Bool) : polyTrim (l ++ [false]) = polyTrim l := by
  simp [polyTrim_eq_coeffList]

/-- Every trimmed coefficient list is either empty or ends in `true`. -/
theorem polyTrim_eq_nil_or_append_true (p : List Bool) :
    polyTrim p = [] ∨ ∃ l, polyTrim p = l ++ [true] := by
  rcases eq_or_ne (CoeffList.trim (p.map bitEquiv.symm)) [] with hnil | hne
  · exact Or.inl (by simp [polyTrim_eq_coeffList, hnil])
  · obtain ⟨l, a, ha, heq⟩ := (CoeffList.isTrimmed_trim _).exists_append_singleton hne
    obtain rfl := (ZMod.eq_zero_or_one a).resolve_left ha
    exact Or.inr ⟨l.map bitEquiv, by simp [polyTrim_eq_coeffList, heq, Bool.one_eq_true]⟩

/-- `polyTrim` is idempotent. -/
@[simp]
theorem polyTrim_polyTrim (p : List Bool) : polyTrim (polyTrim p) = polyTrim p := by
  simp [polyTrim_eq_coeffList]

/-- Trimming never increases list length. -/
theorem length_polyTrim_le (p : List Bool) : (polyTrim p).length ≤ p.length := by
  simpa [polyTrim_eq_coeffList] using CoeffList.length_trim_le (p.map bitEquiv.symm)

/-- Trimming preserves polynomial semantics. -/
@[simp]
theorem polyOfBits_polyTrim (p : List Bool) : polyOfBits (polyTrim p) = polyOfBits p := by
  simp [polyTrim_eq_coeffList, polyOfBits_eq_ofCoeffList]

/-- `polyTrim p = []` if and only if `polyOfBits p = 0`. -/
@[simp]
theorem polyTrim_eq_nil_iff (p : List Bool) : polyTrim p = [] ↔ polyOfBits p = 0 := by
  simp [polyTrim_eq_coeffList, polyOfBits_eq_ofCoeffList]

/-- Two `polyTrim`-fixed bit lists with the same `polyOfBits` are equal. -/
theorem eq_of_polyTrim_eq_of_polyOfBits_eq {p q : List Bool}
    (hp : polyTrim p = p) (hq : polyTrim q = q) (h : polyOfBits p = polyOfBits q) : p = q := by
  rw [← hp, ← hq, polyTrim_eq_coeffList, polyTrim_eq_coeffList,
    CoeffList.trim_eq_of_ofCoeffList_eq h]

/-- A nonempty trimmed list has degree `p.length - 1`. -/
theorem natDegree_polyOfBits_of_polyTrim {p : List Bool} (hp : polyTrim p = p) (hne : p ≠ []) :
    (polyOfBits p).natDegree = p.length - 1 :=
  ((CoeffList.trim_eq_self_iff.mp
    (by rw [← map_bitEquiv_symm_polyTrim, hp])).natDegree_ofCoeffList
    (by simpa using hne)).trans (by simp)

/-- `polyOfBits p ≠ 0` if and only if `polyTrim p ≠ []`. -/
theorem polyOfBits_ne_zero_iff_polyTrim {p : List Bool} : polyOfBits p ≠ 0 ↔ polyTrim p ≠ [] :=
  not_congr (polyTrim_eq_nil_iff p).symm

/-! ### Polynomial addition, multiplication, division, GCD, and `X^q`-composition -/

/-- Addition of binary polynomials over `𝔽₂`, returning a trimmed coefficient list. -/
@[expose] def polyAdd (p q : List Bool) : List Bool :=
  polyTrim ((List.range (max p.length q.length)).map fun i =>
    xor (p.getD i false) (q.getD i false))

/-- `polyAdd p q` is always trimmed. -/
@[simp]
theorem polyTrim_polyAdd (p q : List Bool) : polyTrim (polyAdd p q) = polyAdd p q :=
  polyTrim_polyTrim _

/-- `polyAdd` coincides with `Polynomial.CoeffList.add` transported along `bitEquiv`. -/
theorem polyAdd_eq_coeffList (p q : List Bool) :
    polyAdd p q = (CoeffList.add (p.map bitEquiv.symm) (q.map bitEquiv.symm)).map bitEquiv := by
  refine eq_of_polyTrim_eq_of_polyOfBits_eq (polyTrim_polyAdd p q)
    (by simp [polyTrim_eq_coeffList]) ?_
  ext i
  simp only [polyAdd, polyOfBits_polyTrim, polyOfBits_map_bitEquiv, CoeffList.ofCoeffList_add,
    ← polyOfBits_eq_ofCoeffList, coeff_add, coeff_polyOfBits]
  by_cases hi : i < max p.length q.length
  · rw [List.getD_map_range _ false hi, ← Bool.add_eq_xor, map_add]
  · simp [show p.length ≤ i by omega, show q.length ≤ i by omega]

/-- Length bound on `polyAdd p q`. -/
theorem length_polyAdd_le (p q : List Bool) : (polyAdd p q).length ≤ max p.length q.length := by
  simpa [polyAdd_eq_coeffList] using
    CoeffList.length_add_le (p.map bitEquiv.symm) (q.map bitEquiv.symm)

/-- `polyAdd` computes addition in `𝔽₂[X]`. -/
@[simp]
theorem polyOfBits_polyAdd (p q : List Bool) :
    polyOfBits (polyAdd p q) = polyOfBits p + polyOfBits q := by
  simp [polyAdd_eq_coeffList, polyOfBits_eq_ofCoeffList]

/-- Multiplication of binary polynomials over `𝔽₂`, returning a trimmed coefficient list. -/
@[expose] def polyMul (p q : List Bool) : List Bool :=
  if p.isEmpty || q.isEmpty then []
  else
    polyTrim ((List.range (p.length + q.length)).map fun k =>
      (List.range (k + 1)).foldl
        (fun acc i => xor acc (p.getD i false && q.getD (k - i) false)) false)

/-- `polyMul p q` is always trimmed. -/
@[simp]
theorem polyTrim_polyMul (p q : List Bool) : polyTrim (polyMul p q) = polyMul p q := by
  unfold polyMul
  split_ifs <;> simp

/-- `polyMul` coincides with `Polynomial.CoeffList.mul` transported along `bitEquiv`. -/
theorem polyMul_eq_coeffList (p q : List Bool) :
    polyMul p q = (CoeffList.mul (p.map bitEquiv.symm) (q.map bitEquiv.symm)).map bitEquiv := by
  unfold polyMul
  split_ifs with h
  · rcases (by simpa using h : p = [] ∨ q = []) with rfl | rfl <;> simp [CoeffList.mul]
  · refine eq_of_polyTrim_eq_of_polyOfBits_eq (polyTrim_polyTrim _)
      (by simp [polyTrim_eq_coeffList]) ?_
    ext k
    rw [polyOfBits_polyTrim, polyOfBits_map_bitEquiv, coeff_polyOfBits, coeff_ofCoeffList]
    by_cases hk : k < p.length + q.length
    · rw [List.getD_map_range _ false hk,
        ← List.foldl_map (g := xor) (f := fun i => p.getD i false && q.getD (k - i) false),
        bitEquiv_symm_foldl_xor, List.map_map, Function.comp_def, List.sum_map_range_eq_sum_range,
        ← coeff_ofCoeffList, CoeffList.ofCoeffList_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
          (ofCoeffList (p.map bitEquiv.symm)).coeff i *
            (ofCoeffList (q.map bitEquiv.symm)).coeff j]
      simp only [← polyOfBits_eq_ofCoeffList, coeff_polyOfBits, ← Bool.mul_eq_and, map_mul]
    · rw [List.getD_eq_default _ _ (by grind),
        List.getD_eq_default _ _
          (by grind [CoeffList.length_mul_le (p.map bitEquiv.symm) (q.map bitEquiv.symm)]),
        bitEquiv_symm_false]

/-- Length bound on `polyMul p q`. -/
theorem length_polyMul_le (p q : List Bool) : (polyMul p q).length ≤ p.length + q.length - 1 := by
  simpa [polyMul_eq_coeffList] using
    CoeffList.length_mul_le (p.map bitEquiv.symm) (q.map bitEquiv.symm)

/-- `polyMul` computes multiplication in `𝔽₂[X]`. -/
@[simp]
theorem polyOfBits_polyMul (p q : List Bool) :
    polyOfBits (polyMul p q) = polyOfBits p * polyOfBits q := by
  simp [polyMul_eq_coeffList, polyOfBits_eq_ofCoeffList]

/-- One step of binary polynomial long division modulo `b`. -/
@[expose] def polyDivModStep (b : List Bool) (st : List Bool × List Bool) :
    List Bool × List Bool :=
  let r := polyTrim st.2
  if r.length < b.length || b.isEmpty then (polyTrim st.1, r)
  else
    let d := r.length - b.length
    (polyAdd st.1 (List.replicate d false ++ [true]), polyAdd r (List.replicate d false ++ b))

/-- Euclidean division `(quotient, remainder)` of `a` by `b` in `𝔽₂[X]`. -/
@[expose] def polyDivMod (a b : List Bool) : List Bool × List Bool :=
  let bt := polyTrim b
  (polyDivModStep bt)^[a.length] ([], polyTrim a)

/-- Remainder of `a` modulo `b` in `𝔽₂[X]`, as a trimmed list. -/
@[expose] def polyMod (a b : List Bool) : List Bool :=
  (polyDivMod a b).2

/-- Quotient of `a` divided by `b` in `𝔽₂[X]`, as a trimmed list. -/
@[expose] def polyQuot (a b : List Bool) : List Bool :=
  (polyDivMod a b).1

/-- `polyDivMod` coincides with `Polynomial.CoeffList.divMod` transported along `bitEquiv`. -/
theorem polyDivMod_eq_coeffList (a b : List Bool) :
    polyDivMod a b =
      let res := CoeffList.divMod (a.map bitEquiv.symm) (b.map bitEquiv.symm)
      (res.1.map bitEquiv, res.2.map bitEquiv) := by
  let bt' := CoeffList.trim (b.map bitEquiv.symm)
  have hlc {l : List (ZMod 2)} (hl : CoeffList.trim l ≠ []) : (CoeffList.trim l).getLastD 0 = 1 :=
    (ZMod.eq_zero_or_one _).resolve_left <| (CoeffList.isTrimmed_trim l).leadingCoeff_ofCoeffList ▸
      leadingCoeff_ne_zero.mpr ((CoeffList.isTrimmed_trim l).ofCoeffList_ne_zero hl)
  have hsemi : Function.Semiconj
      (fun st : List (ZMod 2) × List (ZMod 2) => (st.1.map bitEquiv, st.2.map bitEquiv))
      (CoeffList.divModStep bt') (polyDivModStep (bt'.map bitEquiv)) := fun st => by
    simp only [polyDivModStep, CoeffList.divModStep, polyTrim_eq_coeffList, List.map_map,
      bitEquiv_symm_comp_bitEquiv, List.map_id, List.length_map, List.isEmpty_map]
    split_ifs with hc
    · rfl
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
        List.isEmpty_eq_false_iff] at hc
      rw [hlc (by grind), hlc hc.2, div_one]
      exact Prod.ext
        (eq_of_polyTrim_eq_of_polyOfBits_eq (by simp [polyTrim_eq_coeffList]) (polyTrim_polyAdd _ _)
          (by simp [polyOfBits_append, bitEquiv_symm_true, ofCoeffList_cons]))
        (eq_of_polyTrim_eq_of_polyOfBits_eq (by simp [polyTrim_eq_coeffList]) (polyTrim_polyAdd _ _)
          (by simp [polyOfBits_append, CharTwo.sub_eq_add]))
  simpa [polyDivMod, CoeffList.divMod, polyTrim_eq_coeffList, bt'] using
    (hsemi.iterate_right a.length ([], CoeffList.trim (a.map bitEquiv.symm))).symm

private theorem polyQuot_eq_coeffList (a b : List Bool) :
    polyQuot a b = (CoeffList.div (a.map bitEquiv.symm) (b.map bitEquiv.symm)).map bitEquiv :=
  congrArg Prod.fst (polyDivMod_eq_coeffList a b)

private theorem polyMod_eq_coeffList (a b : List Bool) :
    polyMod a b = (CoeffList.mod (a.map bitEquiv.symm) (b.map bitEquiv.symm)).map bitEquiv :=
  congrArg Prod.snd (polyDivMod_eq_coeffList a b)

/-- `(polyMod a b).length ≤ a.length`. -/
theorem length_polyMod_le (a b : List Bool) : (polyMod a b).length ≤ a.length := by
  simpa [polyMod_eq_coeffList] using
    CoeffList.length_mod_le (a.map bitEquiv.symm) (b.map bitEquiv.symm)

/-- Euclidean division specification for `polyQuot` and `polyMod` when `polyOfBits b ≠ 0`. -/
theorem polyOfBits_polyDivMod_spec {a b : List Bool} (hb : polyOfBits b ≠ 0) :
    polyOfBits (polyQuot a b) * polyOfBits b + polyOfBits (polyMod a b) = polyOfBits a ∧
      (polyMod a b).length < (polyTrim b).length ∧
      polyTrim (polyQuot a b) = polyQuot a b ∧
      polyTrim (polyMod a b) = polyMod a b :=
  ⟨by simpa [polyQuot_eq_coeffList, polyMod_eq_coeffList, polyOfBits_eq_ofCoeffList]
      using CoeffList.ofCoeffList_div_mul_add_mod (a.map bitEquiv.symm) (b.map bitEquiv.symm),
    by simpa [polyMod_eq_coeffList, polyTrim_eq_coeffList] using
      CoeffList.length_mod_lt (a := a.map bitEquiv.symm) hb,
    by simp [polyQuot_eq_coeffList, polyTrim_eq_coeffList],
    by simp [polyMod_eq_coeffList, polyTrim_eq_coeffList]⟩

/-- `polyOfBits b ∣ polyOfBits a` if and only if `polyMod a b = []`. -/
theorem polyOfBits_polyMod_dvd_iff {a b : List Bool} :
    polyOfBits b ∣ polyOfBits a ↔ polyMod a b = [] := by
  simp [polyMod_eq_coeffList, polyOfBits_eq_ofCoeffList]

/-- One step of the binary Euclidean algorithm for `polyGcd`. -/
@[expose] def polyGcdStep (st : List Bool × List Bool) : List Bool × List Bool :=
  if st.2.isEmpty then st else (st.2, polyMod st.1 st.2)

/-- Greatest common divisor of two binary polynomials over `𝔽₂`, as a trimmed list. -/
@[expose] def polyGcd (a b : List Bool) : List Bool :=
  ((polyGcdStep)^[a.length + b.length + 1] (polyTrim a, polyTrim b)).1

/-- `polyGcd` coincides with `Polynomial.CoeffList.gcd` transported along `bitEquiv`. -/
theorem polyGcd_eq_coeffList (a b : List Bool) :
    polyGcd a b = (CoeffList.gcd (a.map bitEquiv.symm) (b.map bitEquiv.symm)).map bitEquiv := by
  have hsemi : Function.Semiconj
      (fun st : List (ZMod 2) × List (ZMod 2) => (st.1.map bitEquiv, st.2.map bitEquiv))
      CoeffList.gcdStep polyGcdStep := fun st => by
    simp only [polyGcdStep, CoeffList.gcdStep, List.isEmpty_map]
    split_ifs <;> simp [polyMod_eq_coeffList]
  simpa [polyGcd, CoeffList.gcd, polyTrim_eq_coeffList] using
    congrArg Prod.fst (hsemi.iterate_right (a.length + b.length + 1)
      (CoeffList.trim (a.map bitEquiv.symm), CoeffList.trim (b.map bitEquiv.symm))).symm

/-- `polyGcd a b` is always trimmed. -/
@[simp]
theorem polyTrim_polyGcd (a b : List Bool) : polyTrim (polyGcd a b) = polyGcd a b := by
  simp [polyTrim_eq_coeffList, polyGcd_eq_coeffList]

/-- `(polyGcd a b).length ≤ max a.length b.length`. -/
theorem length_polyGcd_le (a b : List Bool) : (polyGcd a b).length ≤ max a.length b.length := by
  simpa [polyGcd_eq_coeffList] using
    CoeffList.length_gcd_le (a.map bitEquiv.symm) (b.map bitEquiv.symm)

/-- `polyOfBits (polyGcd a b)` divides `polyOfBits a`. -/
theorem polyOfBits_polyGcd_dvd_left (a b : List Bool) :
    polyOfBits (polyGcd a b) ∣ polyOfBits a := by
  simpa [polyGcd_eq_coeffList, polyOfBits_eq_ofCoeffList] using
    CoeffList.ofCoeffList_gcd_dvd_left (a.map bitEquiv.symm) (b.map bitEquiv.symm)

/-- `polyOfBits (polyGcd a b)` divides `polyOfBits b`. -/
theorem polyOfBits_polyGcd_dvd_right (a b : List Bool) :
    polyOfBits (polyGcd a b) ∣ polyOfBits b := by
  simpa [polyGcd_eq_coeffList, polyOfBits_eq_ofCoeffList] using
    CoeffList.ofCoeffList_gcd_dvd_right (a.map bitEquiv.symm) (b.map bitEquiv.symm)

/-- Common divisors of `polyOfBits a` and `polyOfBits b` divide `polyOfBits (polyGcd a b)`. -/
theorem dvd_polyOfBits_polyGcd {a b : List Bool} {u : (ZMod 2)[X]}
    (ha : u ∣ polyOfBits a) (hb : u ∣ polyOfBits b) :
    u ∣ polyOfBits (polyGcd a b) := by
  simpa [polyGcd_eq_coeffList] using CoeffList.dvd_ofCoeffList_gcd ha hb

/-- `polyOfBits (polyGcd a b) ≠ 0` whenever either argument is nonzero. -/
theorem polyOfBits_polyGcd_ne_zero {a b : List Bool} (h : polyOfBits a ≠ 0 ∨ polyOfBits b ≠ 0) :
    polyOfBits (polyGcd a b) ≠ 0 := by
  simpa [polyGcd_eq_coeffList] using CoeffList.ofCoeffList_gcd_ne_zero h

/-- Compose a binary polynomial `f` with `X ^ q` (`f(X^q)`), as a trimmed bit list. -/
@[expose] def polyComposePow (q : ℕ) (f : List Bool) : List Bool :=
  if q = 0 then polyTrim [f.foldl xor false]
  else
    polyTrim ((List.range (q * f.length)).map fun j =>
      if j % q == 0 then f.getD (j / q) false else false)

/-- `polyComposePow q f` is always trimmed. -/
@[simp]
theorem polyTrim_polyComposePow (q : ℕ) (f : List Bool) :
    polyTrim (polyComposePow q f) = polyComposePow q f := by
  unfold polyComposePow
  split_ifs <;> exact polyTrim_polyTrim _

/-- `polyOfBits_polyComposePow` computes polynomial composition with `X ^ q` in `𝔽₂[X]`. -/
theorem polyOfBits_polyComposePow {q : ℕ} (hq : 0 < q) (f : List Bool) :
    polyOfBits (polyComposePow q f) = (polyOfBits f).comp (X ^ q) := by
  rw [polyComposePow, ite_eq_right hq.ne', polyOfBits_polyTrim, ← expand_eq_comp_X_pow]
  ext k
  rw [coeff_polyOfBits, coeff_expand hq, coeff_polyOfBits]
  by_cases hk : k < q * f.length
  · rw [List.getD_map_range _ false hk]
    split_ifs <;> simp_all [Nat.dvd_iff_mod_eq_zero]
  · rw [List.getD_eq_default _ _ (by grind), bitEquiv_symm_false]
    split_ifs <;>
      first | rfl |
        rw [List.getD_eq_default f _ ((Nat.le_div_iff_mul_le hq).mpr (by grind)),
          bitEquiv_symm_false]

/-! ### Boolean Gaussian elimination (`kernelVecBits`) matching `kernelVec` -/

/-- Row-list to `Matrix (Fin r) (Fin n) (ZMod 2)` interpretation. -/
@[expose] def rowsToZModMatrix (r n : ℕ) (M : List (List Bool)) :
    Matrix (Fin r) (Fin n) (ZMod 2) :=
  fun i => bitsToZMod n (M.getD i.val [])

/-- One elimination step on the candidate basis `N` using row `a`. -/
@[expose] def kernelStepBits (a : List Bool) (N : List (List Bool)) : List (List Bool) :=
  let vals := N.map (listDot a)
  let p := vals.idxOf true
  if p < N.length then
    let piv := N.getD p []
    N.map fun v => if listDot a v then v.zipWith xor piv else v
  else N

/-- Basis after processing all rows of `M` starting from `listSingles n`. -/
@[expose] def kernelBasisBits (n : ℕ) (M : List (List Bool)) : List (List Bool) :=
  M.foldl (fun N a => kernelStepBits a N) (listSingles n)

/-- Canonical nonzero kernel vector of `M` over `𝔽₂`, or all `false` if trivial. -/
@[expose] def kernelVecBits (n : ℕ) (M : List (List Bool)) : List Bool :=
  ((kernelBasisBits n M).find? fun v => v.any id).getD (List.replicate n false)

/-- `kernelStepBits` preserves row count and row length `n`. -/
theorem length_kernelStepBits {n : ℕ} {a : List Bool} {N : List (List Bool)}
    (hN_len : N.length = n) (hN_mem : ∀ v ∈ N, v.length = n) :
    (kernelStepBits a N).length = n ∧ ∀ v ∈ kernelStepBits a N, v.length = n := by
  dsimp only [kernelStepBits]
  split_ifs with h
  · exact ⟨by simpa using hN_len, fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      split_ifs
      · rw [List.length_zipWith, hN_mem v hv, List.getD_eq_getElem _ _ h,
          hN_mem _ (List.getElem_mem h), min_self]
      · exact hN_mem v hv⟩
  · exact ⟨hN_len, hN_mem⟩

/-- Prefix folding of `kernelStepBits` preserves row count and row length `n`. -/
theorem length_kernelBasisBits_take {n : ℕ} (M : List (List Bool)) (k : ℕ) :
    ((M.take k).foldl (fun N a => kernelStepBits a N) (listSingles n)).length = n ∧
      ∀ v ∈ (M.take k).foldl (fun N a => kernelStepBits a N) (listSingles n), v.length = n := by
  generalize M.take k = L
  induction L using List.reverseRecOn with
  | nil => simp [listSingles, listSingle]
  | append_singleton L a ih =>
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
      length_kernelStepBits ih.1 ih.2

/-- `kernelBasisBits n M` has `n` rows, each of length `n`. -/
theorem length_kernelBasisBits (n : ℕ) (M : List (List Bool)) :
    (kernelBasisBits n M).length = n ∧ ∀ v ∈ kernelBasisBits n M, v.length = n := by
  simpa [kernelBasisBits] using length_kernelBasisBits_take (n := n) M M.length

/-- `kernelVecBits n M` has length `n`. -/
theorem length_kernelVecBits (n : ℕ) (M : List (List Bool)) :
    (kernelVecBits n M).length = n := by
  unfold kernelVecBits
  cases hfind : (kernelBasisBits n M).find? fun v => v.any id with
  | none => simp
  | some v => exact (length_kernelBasisBits n M).2 v (List.mem_of_find?_eq_some hfind)

/-- `bitsToZMod n v` vanishes iff no entry of `v` is `true`. -/
theorem bitsToZModVec_eq_zero_iff {n : ℕ} {v : List Bool} (hv : v.length = n) :
    bitsToZMod n v = 0 ↔ v.any id = false := by
  subst hv
  simp [funext_iff, bitsToZMod, List.any_eq_false, List.mem_iff_getElem, Fin.forall_iff,
    Bool.zero_eq_false]

private theorem kernelStepBits_eq_kernelStep {n : ℕ} {a : List Bool} {N : List (List Bool)}
    (ha : a.length = n) (hN_len : N.length = n) (hN_mem : ∀ v ∈ N, v.length = n) (i : Fin n) :
    bitsToZMod n ((kernelStepBits a N).getD i.val []) =
      kernelStep (bitsToZMod n a) (fun j => bitsToZMod n (N.getD j.val [])) i := by
  let aZ := bitsToZMod n a
  let NZ : Fin n → Fin n → ZMod 2 := fun j => bitsToZMod n (N.getD j.val [])
  have hval (j : Fin n) : rowValues aZ NZ j = bitEquiv.symm (listDot a (N.getD j.val [])) := by
    subst ha
    simp [aZ, NZ, rowValues, dotProduct, listDot_eq_sum_getD, bitsToZMod]
  dsimp only [kernelStepBits]
  by_cases hp_lt : (N.map (listDot a)).idxOf true < N.length
  · set p := (N.map (listDot a)).idxOf true
    have hp1 : rowValues aZ NZ ⟨p, by omega⟩ = 1 := by
      rw [hval, List.getD_eq_getElem _ _ hp_lt,
        ← List.getElem_map (f := listDot a) (h := (List.length_map (f := listDot a)).symm ▸ hp_lt),
        List.getElem_idxOf ((List.length_map (f := listDot a)).symm ▸ hp_lt), bitEquiv_symm_true]
    have hpiv_eq : pivotVec aZ NZ = NZ ⟨p, by omega⟩ := by
      rw [pivotVec, firstFlags_eq_single_of_min_ne_zero (j := ⟨p, by omega⟩)
        (hp1.symm ▸ one_ne_zero) fun k hk => by
          rw [hval, List.getD_eq_getElem _ _ (by omega : k.val < N.length),
            show listDot a N[k.val] = false by
              simpa using List.not_of_lt_findIdx (p := (· == true)) (xs := N.map (listDot a)) hk,
            bitEquiv_symm_false]]
      simp [Pi.single_apply]
    rw [ite_eq_left hp_lt, List.getD_eq_getElem _ _ (by simp [hN_len]), List.getElem_map,
      kernelStep, show aZ ⬝ᵥ pivotVec aZ NZ = 1 from hpiv_eq ▸ hp1, div_one, hpiv_eq, hval i,
      List.getD_eq_getElem N [] (by omega : i.val < N.length)]
    cases listDot a N[i.val]
    · simp [NZ]
    · funext k
      have hi : i.val < N.length := by omega
      simp only [NZ, ↓reduceIte, List.getD_eq_getElem N [] hp_lt]
      simp [bitsToZMod, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem (lt_of_lt_of_eq k.isLt (hN_mem _ (List.getElem_mem hi)).symm),
        List.getElem?_eq_getElem (lt_of_lt_of_eq k.isLt (hN_mem _ (List.getElem_mem hp_lt)).symm),
        ← Bool.add_eq_xor, CharTwo.sub_eq_add]
  · have hrow0 : rowValues aZ NZ = 0 := funext fun j => by
      rw [hval, show listDot a (N.getD j.val []) = false from Bool.eq_false_of_not_eq_true fun h =>
        hp_lt <| (List.length_map (f := listDot a)) ▸
          List.idxOf_lt_length_iff.mpr (List.mem_map.mpr ⟨_, List.getD_mem [] (by omega), h⟩),
        bitEquiv_symm_false, Pi.zero_apply]
    rw [ite_eq_right hp_lt, kernelStep, hrow0, Pi.zero_apply, zero_div, zero_smul, sub_zero]

private theorem kernelBasisBits_take_eq {r n : ℕ} (M : List (List Bool)) (hM_len : M.length = r)
    (hM_mem : ∀ a ∈ M, a.length = n) (k : ℕ) (hk : k ≤ r) (i : Fin n) :
    bitsToZMod n
        (((M.take k).foldl (fun N a => kernelStepBits a N) (listSingles n)).getD i.val []) =
      kernelBasisUpTo (rowsToZModMatrix r n M) k i := by
  induction k generalizing i with
  | zero =>
    funext j
    simp only [List.take_zero, List.foldl_nil, kernelBasisUpTo, listSingles,
      List.getD_map_range (listSingle n) [] i.isLt, listSingle_eq_ofFn_single, bitsToZMod,
      List.getD_ofFn, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil, kernelBasisUpTo, dite_eq_left (by omega : k < r),
      kernelStepBits_eq_kernelStep (hM_mem _ (List.getElem_mem _))
        (length_kernelBasisBits_take M k).1 (length_kernelBasisBits_take M k).2 i,
      funext fun j => ih (by omega) j,
      show bitsToZMod n M[k] = rowsToZModMatrix r n M ⟨k, by omega⟩ by
        rw [rowsToZModMatrix, List.getD_eq_getElem M [] (by omega : k < M.length)]]

/-- `kernelBasisBits` agrees with `LinearAlgebra.kernelBasis` under `bitsToZMod`. -/
theorem bitsToZModVec_kernelBasisBits {r n : ℕ} (M : List (List Bool)) (hM_len : M.length = r)
    (hM_mem : ∀ a ∈ M, a.length = n) (i : Fin n) :
    bitsToZMod n ((kernelBasisBits n M).getD i.val []) =
      kernelBasis (rowsToZModMatrix r n M) i := by
  simpa only [kernelBasisBits, kernelBasis, List.take_of_length_le hM_len.le] using
    kernelBasisBits_take_eq M hM_len hM_mem r le_rfl i

/-- `kernelVecBits` agrees with `LinearAlgebra.kernelVec` under `bitsToZMod`. -/
theorem bitsToZModVec_kernelVecBits_eq {r n : ℕ} (M : List (List Bool)) (hM_len : M.length = r)
    (hM_mem : ∀ a ∈ M, a.length = n) :
    bitsToZMod n (kernelVecBits n M) = kernelVec (rowsToZModMatrix r n M) := by
  have hkb := bitsToZModVec_kernelBasisBits M hM_len hM_mem
  have hzero (i : Fin n) : kernelBasis (rowsToZModMatrix r n M) i = 0 ↔
      ((kernelBasisBits n M).getD i.val []).any id = false :=
    hkb i ▸ bitsToZModVec_eq_zero_iff ((length_kernelBasisBits n M).2 _
      (List.getD_mem [] ((length_kernelBasisBits n M).1.symm ▸ i.isLt)))
  unfold kernelVecBits kernelVec
  cases hfind : (kernelBasisBits n M).find? (fun v => v.any id) with
  | none =>
    rw [firstFlags_of_eq_zero (funext fun i : Fin n => by
      simp [(hzero i).mpr (Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind _
        (List.getD_mem [] ((length_kernelBasisBits n M).1.symm ▸ i.isLt))))])]
    simp [bitsToZMod_replicate_false]
  | some v =>
    obtain ⟨hp_pred, p, hp_lt, hp_get, hp_min⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hp_getD : (kernelBasisBits n M).getD p [] = v :=
      (List.getD_eq_getElem _ _ hp_lt).trans hp_get
    rw [firstFlags_eq_single_of_min_ne_zero (j := ⟨p, (length_kernelBasisBits n M).1 ▸ hp_lt⟩)
      (by simp only [hzero, hp_getD, hp_pred, Bool.true_eq_false, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true]) fun i hi => by
        simp only [hzero, List.getD_eq_getElem _ _
            (lt_of_lt_of_eq i.isLt (length_kernelBasisBits n M).1.symm),
          Bool.not_eq_eq_eq_not.mp (hp_min i.val hi), Bool.not_true, ↓reduceIte]]
    simp only [Option.getD_some, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← hkb ⟨p, (length_kernelBasisBits n M).1 ▸ hp_lt⟩, hp_getD]

/-- `kernelVecBits n M` lies in the right kernel of `rowsToZModMatrix r n M`. -/
theorem mulVec_kernelVecBits {r n : ℕ} (M : List (List Bool)) (hM_len : M.length = r)
    (hM_mem : ∀ a ∈ M, a.length = n) :
    rowsToZModMatrix r n M *ᵥ bitsToZMod n (kernelVecBits n M) = 0 :=
  bitsToZModVec_kernelVecBits_eq M hM_len hM_mem ▸ mulVec_kernelVec _

/-- If `rowsToZModMatrix r n M` has a nonzero kernel vector, `kernelVecBits n M` has a `true`
bit. -/
theorem kernelVecBits_any_of_exists {r n : ℕ} (M : List (List Bool)) (hM_len : M.length = r)
    (hM_mem : ∀ a ∈ M, a.length = n)
    (hex : ∃ v : Fin n → ZMod 2, v ≠ 0 ∧ rowsToZModMatrix r n M *ᵥ v = 0) :
    (kernelVecBits n M).any id = true :=
  Bool.eq_true_of_not_eq_false <| mt (bitsToZModVec_eq_zero_iff (length_kernelVecBits n M)).mpr <|
    bitsToZModVec_kernelVecBits_eq M hM_len hM_mem ▸ kernelVec_ne_zero _ hex

/-! ### Deterministic Berlekamp factoring over `𝔽₂` -/

/-- Frobenius matrix `Q - I` restricted to polynomials `∑_{k=0}^{d-2} c_k X^{k+1}` of degree `< d`
with zero constant coefficient (`d = g.length - 1`). Has `d` rows and `d - 1` columns. -/
@[expose] def berlekampMatrix (g : List Bool) : List (List Bool) :=
  let d := g.length - 1
  let tab := powerTable g
  (List.range d).map fun i =>
    (List.range (d - 1)).map fun k =>
      let j := k + 1
      xor ((tab.getD (2 * j) []).getD i false) (decide (i == j))

/-- One deterministic Berlekamp splitting step on `g`. -/
@[expose] def berlekampStep (g : List Bool) : List Bool :=
  let gt := polyTrim g
  if gt.length ≤ 2 then gt
  else
    let v := kernelVecBits (gt.length - 2) (berlekampMatrix gt)
    if v.any id then polyGcd gt (false :: v)
    else gt

/-- Deterministic Berlekamp irreducible factor extractor over `𝔽₂`. -/
@[expose] def berlekampIrreducibleFactor (g : List Bool) : List Bool :=
  (berlekampStep)^[g.length] (polyTrim g)

private theorem berlekampMatrix_mulVec_eq_zero_iff {l : List Bool}
    (v : Fin (l.length - 1) → ZMod 2) :
    rowsToZModMatrix l.length (l.length - 1) (berlekampMatrix (l ++ [true])) *ᵥ v = 0 ↔
      polyOfBits (l ++ [true]) ∣
        (∑ k : Fin (l.length - 1), C (v k) * X ^ (k.val + 1)) ^ 2 -
          ∑ k : Fin (l.length - 1), C (v k) * X ^ (k.val + 1) := by
  set gt := l ++ [true]
  let b := BinaryField.modulusBasis l
  set M := rowsToZModMatrix l.length (l.length - 1) (berlekampMatrix gt)
  set p := ∑ k : Fin (l.length - 1), C (v k) * X ^ (k.val + 1)
  have hcol (k : Fin (l.length - 1)) :
      AdjoinRoot.mk (polyOfBits gt) (X ^ (2 * (k.val + 1)) - X ^ (k.val + 1)) =
        ∑ i : Fin l.length, M i k • b i := by
    rw [map_sub, map_pow, map_pow, AdjoinRoot.mk_X,
      pow_eq_sum_powerTable l (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (by omega),
      ← Fin.sum_univ_eq_sum_range,
      show AdjoinRoot.root (polyOfBits gt) ^ (k.val + 1) =
        ∑ i : Fin l.length, (if i = ⟨k.val + 1, by omega⟩ then (1 : ZMod 2) else 0) • b i by
          simp [b, BinaryField.modulusBasis_apply, gt], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← BinaryField.modulusBasis_apply l i, ← sub_smul]
    simp only [M, rowsToZModMatrix, bitsToZMod, berlekampMatrix,
      show gt.length - 1 = l.length by simp [gt], List.getD_map_range _ [] i.isLt,
      List.getD_map_range _ false k.isLt, ← Bool.add_eq_xor, map_add, CharTwo.sub_eq_add]
    by_cases hik : i.val = k.val + 1 <;> simp [hik, Fin.ext_iff, gt, b]
  rw [← AdjoinRoot.mk_eq_zero, show AdjoinRoot.mk (polyOfBits gt) (p ^ 2 - p) =
      ∑ i : Fin l.length, (M *ᵥ v) i • b i by
      rw [show p ^ 2 - p =
          ∑ k : Fin (l.length - 1), C (v k) * (X ^ (2 * (k.val + 1)) - X ^ (k.val + 1)) by
        simp only [p, CharTwo.sub_eq_add, CharTwo.sum_sq, ← Finset.sum_add_distrib, mul_pow,
          ← C_pow, ZMod.pow_card, ← pow_mul, mul_add, mul_comm _ 2]]
      sum_ring [map_sum, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hcol,
        mulVec, dotProduct, Algebra.smul_def, gt]]
  exact ⟨fun h0 => by simp [h0],
    fun h0 => funext (Fintype.linearIndependent_iff.mp b.linearIndependent _ h0)⟩

private theorem exists_berlekamp_ker_of_not_irreducible {l : List Bool} (hl : 2 ≤ l.length)
    (hsq : Squarefree (polyOfBits (l ++ [true])))
    (hnirr : ¬ Irreducible (polyOfBits (l ++ [true]))) :
    ∃ v : Fin (l.length - 1) → ZMod 2,
      v ≠ 0 ∧
        rowsToZModMatrix l.length (l.length - 1) (berlekampMatrix (l ++ [true])) *ᵥ v = 0 := by
  set g := polyOfBits (l ++ [true])
  have hg_ne : g ≠ 0 := polyOfBits_ne_zero_of_mem (by simp)
  obtain ⟨p, q, hpq, hnp, hnq⟩ : ∃ p q, g = p * q ∧ ¬ IsUnit p ∧ ¬ IsUnit q := by
    simpa [irreducible_iff,
      not_isUnit_of_natDegree_pos g (natDegree_polyOfBits_append_true l ▸ by omega)] using hnirr
  obtain ⟨a, b, hab⟩ : IsCoprime p q := EuclideanDomain.gcd_isUnit_iff.mp <|
    hsq _ (hpq ▸ mul_dvd_mul (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q))
  set u := (a * p) % g
  have hmod : u = a * p - g * (a * p / g) := EuclideanDomain.mod_eq_sub_mul_div ..
  have hpu : p ∣ u := hmod ▸ dvd_sub (dvd_mul_left p a) (dvd_mul_of_dvd_left ⟨q, hpq⟩ _)
  have hq1u : q ∣ 1 - u :=
    (show 1 - u = b * q + g * (a * p / g) by linear_combination -hab - hmod) ▸
      dvd_add (dvd_mul_left q b) (dvd_mul_of_dvd_left ⟨p, hpq.trans (mul_comm p q)⟩ _)
  have hu0 : u ≠ 0 := fun h => hnq (isUnit_iff_dvd_one.mpr (by simpa [h] using hq1u))
  have hu_deg : u.natDegree < l.length := by
    simpa [g, u, degree_eq_natDegree hg_ne, natDegree_polyOfBits_append_true,
      degree_eq_natDegree hu0] using Polynomial.degree_mod_lt (a * p) hg_ne
  set h := u - C (u.coeff 0)
  have hh_ne : h ≠ 0 := fun hh => (ZMod.eq_zero_or_one (u.coeff 0)).elim
    (fun hc => hu0 (by simpa [h, hc, sub_eq_zero] using hh))
    (fun hc => hnp <| isUnit_iff_dvd_one.mpr <|
      (by simpa [h, hc, sub_eq_zero] using hh : u = 1) ▸ hpu)
  have hh_sum : h = ∑ k : Fin (l.length - 1), C (h.coeff (k.val + 1)) * X ^ (k.val + 1) := by
    conv_lhs => rw [as_sum_range' h ((l.length - 1) + 1) ((natDegree_sub_le u _).trans_lt
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ l.length)] using hu_deg))]
    simp only [Finset.sum_range_succ', show h.coeff 0 = 0 by simp [h], monomial_zero_right,
      add_zero, ← Fin.sum_univ_eq_sum_range, C_mul_X_pow_eq_monomial]
  have hgh : g ∣ h ^ 2 - h := hpq ▸ (show h ^ 2 - h = u * (u - 1) by
      simp only [h, CharTwo.sub_eq_add, CharTwo.add_sq, ← C_pow, ZMod.pow_card]
      linear_combination CharTwo.add_self_eq_zero (C (u.coeff 0))).symm ▸
    mul_dvd_mul hpu (by simpa only [neg_sub] using dvd_neg.mpr hq1u)
  exact ⟨fun k => h.coeff (k.val + 1),
    fun hv0 => hh_ne <| hh_sum.trans (Finset.sum_eq_zero fun k _ => by simp [congrFun hv0 k]),
    (berlekampMatrix_mulVec_eq_zero_iff _).mpr (hh_sum ▸ hgh)⟩

private theorem polyTrim_berlekampStep (g : List Bool) :
    polyTrim (berlekampStep g) = berlekampStep g := by
  dsimp only [berlekampStep]
  split_ifs <;> simp

/-- Core splitting property: when `kernelVecBits` finds a nontrivial Berlekamp vector `vbits` for
`g = l ++ [true]`, `polyGcd g (false :: vbits)` is a proper positive-degree divisor of `g` and
`g` is reducible. -/
private theorem berlekampStep_split_spec {l vbits : List Bool} (hl2 : 2 ≤ l.length)
    (hv_len : vbits.length = l.length - 1) (hv : vbits.any id = true)
    (hmul : rowsToZModMatrix l.length (l.length - 1) (berlekampMatrix (l ++ [true])) *ᵥ
      bitsToZMod (l.length - 1) vbits = 0) :
    let g := l ++ [true]
    let f := polyGcd g (false :: vbits)
    0 < (polyOfBits f).natDegree ∧ polyOfBits f ∣ polyOfBits g ∧
      ¬ Irreducible (polyOfBits g) ∧ f.length < g.length := by
  intro g f
  let hp := polyOfBits (false :: vbits)
  have hne_f : polyOfBits f ≠ 0 :=
    polyOfBits_polyGcd_ne_zero (Or.inl (polyOfBits_ne_zero_of_mem (by simp [g])))
  have hhp_ne : hp ≠ 0 :=
    polyOfBits_ne_zero_of_mem (List.mem_cons_of_mem _ (by simpa [List.any_eq_true] using hv))
  have hhp_deg : hp.natDegree < l.length := (natDegree_ofCoeffList_le _).trans_lt (by grind)
  have hh_sum :
      hp = ∑ k : Fin (l.length - 1), C (bitsToZMod (l.length - 1) vbits k) * X ^ (k.val + 1) := by
    rw [as_sum_range' hp ((l.length - 1) + 1) (by omega), Finset.sum_range_succ']
    simp [← Fin.sum_univ_eq_sum_range, C_mul_X_pow_eq_monomial, hp, coeff_polyOfBits,
      bitEquiv_symm_false, bitsToZMod]
  have hnot_dvd {q : (ZMod 2)[X]} (hq : q ≠ 0) (hql : q.natDegree < l.length) :
      ¬ polyOfBits g ∣ q := fun hd =>
    (Polynomial.natDegree_le_of_dvd hd hq).not_gt ((natDegree_polyOfBits_append_true l) ▸ hql)
  have hprod : polyOfBits g ∣ hp * (hp - 1) :=
    (show hp * (hp - 1) = hp ^ 2 - hp by ring) ▸ hh_sum ▸
      (berlekampMatrix_mulVec_eq_zero_iff _).mp hmul
  have hnot_hp1 : ¬ polyOfBits g ∣ hp - 1 := hnot_dvd
    (fun h1 => by simpa [hp, coeff_polyOfBits] using congrArg (·.coeff 0) (sub_eq_zero.mp h1))
    ((natDegree_sub_le hp 1).trans_lt (by simpa using hhp_deg))
  have hf_nil : f ≠ [] := fun h => hne_f (h ▸ polyOfBits_nil)
  refine ⟨Nat.pos_of_ne_zero fun h => hnot_hp1 <| (EuclideanDomain.gcd_isUnit_iff.mp <|
      isUnit_of_dvd_unit (dvd_polyOfBits_polyGcd
          (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
        (by rwa [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hne_f,
          Nat.cast_eq_zero])).dvd_of_dvd_mul_left hprod,
    polyOfBits_polyGcd_dvd_left _ _,
    fun hirr => ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).dvd_or_dvd hprod).elim
      (hnot_dvd hhp_ne hhp_deg) hnot_hp1, ?_⟩
  have := natDegree_polyOfBits_of_polyTrim (polyTrim_polyGcd g (false :: vbits)) hf_nil
  have := (Polynomial.natDegree_le_of_dvd
    (polyOfBits_polyGcd_dvd_right g (false :: vbits)) hhp_ne).trans_lt hhp_deg
  grind [List.length_pos_of_ne_nil hf_nil]

private theorem berlekampStep_invariant (g : List Bool)
    (hgt : polyTrim g = g) (hsq : Squarefree (polyOfBits g)) (hdeg : 0 < (polyOfBits g).natDegree) :
    let g' := berlekampStep g
    0 < (polyOfBits g').natDegree ∧ polyOfBits g' ∣ polyOfBits g ∧
      (Irreducible (polyOfBits g) → g' = g) ∧
      (¬ Irreducible (polyOfBits g) → g'.length < g.length) := by
  obtain ⟨l, rfl⟩ : ∃ l, g = l ++ [true] := (polyTrim_eq_nil_or_append_true g).elim
    (fun h => absurd (hgt ▸ h) fun h0 => by simp [h0] at hdeg) fun ⟨l, h⟩ => ⟨l, hgt ▸ h⟩
  dsimp only [berlekampStep]
  rw [hgt]
  by_cases hlen2 : (l ++ [true]).length ≤ 2
  · rw [ite_eq_left hlen2]
    exact ⟨hdeg, dvd_rfl, fun _ => rfl, fun h => absurd (Polynomial.irreducible_of_degree_eq_one <|
      (degree_eq_natDegree (polyOfBits_ne_zero_of_mem (by simp))).trans <| by
        simp [natDegree_polyOfBits_append_true l,
          show l.length = 1 by grind [natDegree_polyOfBits_append_true l]]) h⟩
  · have hl2 : 2 ≤ l.length := by grind
    have hM_len : (berlekampMatrix (l ++ [true])).length = l.length := by simp [berlekampMatrix]
    have hM_mem : ∀ row ∈ berlekampMatrix (l ++ [true]), row.length = l.length - 1 := by
      simp [berlekampMatrix]
    rw [ite_eq_right hlen2, show (l ++ [true]).length - 2 = l.length - 1 by simp]
    by_cases hv : (kernelVecBits (l.length - 1) (berlekampMatrix (l ++ [true]))).any id = true
    · rw [ite_eq_left hv]
      obtain ⟨hfdeg, hfdvd, hnirr, hflt⟩ := berlekampStep_split_spec hl2
        (length_kernelVecBits _ _) hv (mulVec_kernelVecBits _ hM_len hM_mem)
      exact ⟨hfdeg, hfdvd, fun h => absurd h hnirr, fun _ => hflt⟩
    · rw [ite_eq_right hv]
      exact ⟨hdeg, dvd_rfl, fun _ => rfl, fun hnirr =>
        absurd (kernelVecBits_any_of_exists _ hM_len hM_mem
          (exists_berlekamp_ker_of_not_irreducible hl2 hsq hnirr)) hv⟩

/-- For any squarefree binary polynomial `g` of positive degree, `berlekampIrreducibleFactor g`
produces a trimmed bit list whose polynomial divides `polyOfBits g`. -/
theorem polyTrim_berlekampIrreducibleFactor (g : List Bool) :
    polyTrim (berlekampIrreducibleFactor g) = berlekampIrreducibleFactor g := by
  unfold berlekampIrreducibleFactor
  cases g.length with
  | zero => exact polyTrim_polyTrim g
  | succ k => rw [Function.iterate_succ_apply', polyTrim_berlekampStep]

/-- `berlekampIrreducibleFactor g` produces a divisor of `polyOfBits g`. -/
theorem polyOfBits_berlekampIrreducibleFactor_dvd {g : List Bool}
    (hsq : Squarefree (polyOfBits g)) (hdeg : 0 < (polyOfBits g).natDegree) :
    polyOfBits (berlekampIrreducibleFactor g) ∣ polyOfBits g ∧
      Irreducible (polyOfBits (berlekampIrreducibleFactor g)) ∧
      0 < (polyOfBits (berlekampIrreducibleFactor g)).natDegree := by
  have hgt (k : ℕ) : let f := (berlekampStep)^[k] (polyTrim g)
      polyTrim f = f ∧ 0 < (polyOfBits f).natDegree ∧ polyOfBits f ∣ polyOfBits g ∧
        (¬ Irreducible (polyOfBits f) → f.length + k ≤ (polyTrim g).length) := by
    induction k with
    | zero => simp [hdeg]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ht, hdegk, hdvd, hdec⟩ := ih
      obtain ⟨hdeg', hdvd', hstay, hshrink⟩ :=
        berlekampStep_invariant _ ht (hsq.squarefree_of_dvd hdvd) hdegk
      refine ⟨polyTrim_berlekampStep _, hdeg', hdvd'.trans hdvd, fun hnirr' => ?_⟩
      grind [hdec (mt (fun hirr => (hstay hirr).symm ▸ hirr) hnirr'),
        hshrink (mt (fun hirr => (hstay hirr).symm ▸ hirr) hnirr')]
  obtain ⟨-, hdeg', hdvd, hdec⟩ := hgt g.length
  exact ⟨hdvd, by_contra fun hnirr => by
    have := List.length_pos_of_ne_nil
      fun hnil : (berlekampStep)^[g.length] (polyTrim g) = [] => by simp [hnil] at hdeg'
    grind [hdec hnirr, length_polyTrim_le g], hdeg'⟩

/-- For squarefree `g` of positive degree, `berlekampIrreducibleFactor g` is irreducible. -/
theorem irreducible_polyOfBits_berlekampIrreducibleFactor {g : List Bool}
    (hsq : Squarefree (polyOfBits g)) (hdeg : 0 < (polyOfBits g).natDegree) :
    Irreducible (polyOfBits (berlekampIrreducibleFactor g)) :=
  (polyOfBits_berlekampIrreducibleFactor_dvd hsq hdeg).2.1

end Cslib.AffineDisperser.Li
