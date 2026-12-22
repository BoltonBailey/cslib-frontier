/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time deciders for serialized layered non-commutative ABP PIT

This file provides the serialized encodings, decision procedures, correctness proofs, and
`ComputableInPolyTime` certificates for **Raz–Shpilka PIT and equivalence of layered
non-commutative ABPs** over each fixed prime field `ZMod p` (`[Fact p.Prime]`), backing the
`Cslib.Complexity.P` membership headlines in `RazShpilkaPIT.lean`:

* **Shared `ZMod p` and `basisReduce` poly-time infrastructure**: bit-length bounds for
  `encZMod p`, `encZModMat p`, `encBasisVec p`, and `encBasisState p`, together with polynomial-time
  certification of `reduceOneRow` and `basisReduce`.
* **Serialized layered ABPs (`NoncommABPData`, `NoncommABPPairData`)**: unary structural
  encodings (`encUnary`) for `numVars`, `degree`, and `widths`, paired with binary `ZMod p`
  encodings (`encZMod p`) for transition matrix entries.
* **Languages and polynomial-time deciders**: `NoncommABPPIT p` / `razShpilkaDataIsZero` and
  `NoncommABPEquiv p` / `razShpilkaDataEquiv` (assembled into `Cslib.Complexity.P` membership
  theorems in `RazShpilkaPIT.lean`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encBasisVec`, `encZModMat`, `encZModMatList`, `encZModMatLayers`,
  `encBasisState`: framed binary/unary encodings for basis reduction and `ZMod p` matrices.
* `Cslib.Circuits.Arithmetic.NoncommABPData`, `encNoncommABPDataWith`, `encNoncommABPData`,
  `NoncommABPData.WellFormed`, `NoncommABPData.toNoncommABPWith`, `NoncommABPData.toNoncommABP`,
  `NoncommABPData.ofNoncommABP`: coefficient-parametric serialized layered ABPs and encodings.
* `Cslib.Circuits.Arithmetic.NoncommABPPairData`, `encNoncommABPPairDataWith`,
  `encNoncommABPPairData`, `razShpilkaDataEquivOf`: coefficient-parametric serialized layered ABP
  pairs and block-subtraction equivalence reduction.
* `Cslib.Circuits.Arithmetic.razShpilkaDataIsZero`, `NoncommABPPIT`,
  `razShpilkaDataEquiv`, `NoncommABPEquiv`: deciders and languages for `ZMod p` layered PIT and
  equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.NoncommABPData.checkWellFormed_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.NoncommABPData.checkWellFormed_polyTime`,
  `Cslib.Circuits.Arithmetic.razShpilkaDataEquivOf_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaDataEquivOf_polyTime`: shared well-formedness and
  block-subtraction equivalence reduction over arbitrary commutative rings and encodings.
* `Cslib.Circuits.Arithmetic.razShpilkaDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaDataIsZero_polyTime`: correctness and polynomial-time
  computability for `ZMod p` layered PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaDataEquiv_polyTime`: correctness and polynomial-time
  computability for `ZMod p` layered equivalence.

## Implementation notes

* `NoncommABPData.WellFormed` is a `Prop`-valued `structure` with named boundary and shape fields.
* `p` is a fixed parameter (`[Fact p.Prime]`), so finite-domain `ZMod p` arithmetic operations are
  certified in polynomial time via `ComputableInPolyTime.of_finite` and bounded uniformly by
  `zmodMaxLen p`.
* Shared `ZMod p` polytime helpers and encoding length lemmas in this module are reused directly by
  `RazShpilkaPIT.GeneralPolyTime` and `RazShpilkaPIT.Formula`.

## References

* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Turing.MultiTapeTM

/-! ### Encodings for basis reduction and layered `ZMod p` ABPs -/

/-- Encoding of a normalized basis element `BasisVec (ZMod p)` as its packed fields. -/
enc_structure encBasisVec (p : ℕ) : BasisVec (ZMod p) where
  pivCol : encUnary,
  rowIdx : encUnary,
  normRow : (encList (encZMod p)),
  invCoord : (encList (encZMod p))

/-- Encoding of a matrix over `ZMod p` as a list of row lists. -/
abbrev encZModMat (p : ℕ) : List (List (ZMod p)) ↪ List Bool :=
  encList (encList (encZMod p))

/-- Encoding of a list of matrices over `ZMod p`. -/
abbrev encZModMatList (p : ℕ) : List (List (List (ZMod p))) ↪ List Bool :=
  encList (encZModMat p)

/-- Encoding of a layer-indexed list of matrix tables over `ZMod p`. -/
abbrev encZModMatLayers (p : ℕ) : List (List (List (List (ZMod p)))) ↪ List Bool :=
  encList (encZModMatList p)

/-- Encoding of incremental basis-reduction state `BasisState (ZMod p)`. -/
enc_structure encBasisState (p : ℕ) : BasisState (ZMod p) where
  basis : (encList (encBasisVec p)),
  rowCoords : (encZModMat p)

/-- Serializable representation of a layered non-commutative ABP over a coefficient type `R`. -/
structure NoncommABPData (R : Type*) where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Homogeneous degree `d`. -/
  degree : ℕ
  /-- Layer widths `[w₀, ..., w_d]`. -/
  widths : List ℕ
  /-- Layer-major transition matrices `weights[k][x][i][j]`. -/
  weights : List (List (List (List R)))
  deriving Repr

/-- Encoding of serialized layered ABP `NoncommABPData R` with unary structural fields (`numVars`,
`degree`, `widths`) and coefficient encoding `encR`. -/
enc_structure encNoncommABPDataWith (R : Type) (encR : R ↪ List Bool) : NoncommABPData R where
  numVars : encUnary,
  degree : encUnary,
  widths : (encList encUnary),
  weights : (encList (encList (encList (encList encR))))

/-- Encoding of serialized layered ABP `NoncommABPData (ZMod p)` (structural `ℕ` fields `numVars`,
`degree`, `widths` in unary via `encUnary`; `ZMod p` matrix entries in binary via `encZMod p`). -/
abbrev encNoncommABPData (p : ℕ) : NoncommABPData (ZMod p) ↪ List Bool :=
  encNoncommABPDataWith (ZMod p) (encZMod p)

/-- Serializable pair of layered non-commutative ABPs sharing `(numVars, degree)` over `R`. -/
structure NoncommABPPairData (R : Type*) where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Shared homogeneous degree `d`. -/
  degree : ℕ
  /-- Left ABP layer widths. -/
  lhsWidths : List ℕ
  /-- Left ABP transition matrices. -/
  lhsWeights : List (List (List (List R)))
  /-- Right ABP layer widths. -/
  rhsWidths : List ℕ
  /-- Right ABP transition matrices. -/
  rhsWeights : List (List (List (List R)))
  deriving Repr

/-- Encoding of serialized layered ABP pair `NoncommABPPairData R` with unary structural fields
and coefficient encoding `encR`. -/
enc_structure encNoncommABPPairDataWith (R : Type) (encR : R ↪ List Bool) :
    NoncommABPPairData R where
  numVars : encUnary,
  degree : encUnary,
  lhsWidths : (encList encUnary),
  lhsWeights : (encList (encList (encList (encList encR)))),
  rhsWidths : (encList encUnary),
  rhsWeights : (encList (encList (encList (encList encR))))

/-- Encoding of serialized layered ABP pair `NoncommABPPairData (ZMod p)` (structural `ℕ` fields
in unary via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
abbrev encNoncommABPPairData (p : ℕ) : NoncommABPPairData (ZMod p) ↪ List Bool :=
  encNoncommABPPairDataWith (ZMod p) (encZMod p)

/-! ### Shared `ZMod p` polynomial-time arithmetic and length bounds -/

section ZModPolyTime

variable {p : ℕ} [Fact p.Prime] {α : Type} {encIn : α ↪ List Bool}

/-- Pointwise addition in a fixed prime field `ZMod p` is computable in polynomial time. -/
theorem zmod_add_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x + g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 + q.2)).comp (hf.prod hg)

/-- Pointwise subtraction in a fixed prime field `ZMod p` is computable in polynomial time. -/
theorem zmod_sub_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x - g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 - q.2)).comp (hf.prod hg)

/-- Pointwise multiplication in a fixed prime field `ZMod p` is computable in polynomial time. -/
theorem zmod_mul_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x * g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 * q.2)).comp (hf.prod hg)

/-- Pointwise negation in a fixed prime field `ZMod p` is computable in polynomial time. -/
theorem zmod_neg_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => -f x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => -z)).comp hf

/-- Pointwise inversion in a fixed prime field `ZMod p` is computable in polynomial time. -/
theorem zmod_inv_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => (f x)⁻¹) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => z⁻¹)).comp hf

end ZModPolyTime

-- Post-`polytimeSimpFallback` specializations required by `fun_prop` on Raz–Shpilka goals:
-- 1. `polytimeSimpFallback` rewrites `List.getD` via `@[simp] List.getD_eq_getElem?_getD` to
--    `(l x)[i x]?.getD d`, which bypasses `@[fun_prop] listGetDWithInput` and otherwise forces
--    exponential Aesop search through `optionGetDWithInput` across nested `getD` conditionals.
-- 2. `polytimeSimpFallback` rewrites `(!stk.isEmpty) = true` to `stk = []` (`List.decidableEqNil`)
--    in RPN evaluation where the element type has no `DecidableEq` instance.

/-- Polynomial-time lookup `(l x)[i x]?.getD d` matching post-`simp` normal forms of `List.getD`. -/
theorem polytime_getElem?_getD {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hi : ComputableInPolyTime i encIn encUnary) (d : β) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD d) encIn encB := by
  simpa only [← List.getD_eq_getElem?_getD] using ComputableInPolyTime.listGetDWithInput hl hi d

/-- Polynomial-time emptiness test `decide (l x = [])` without requiring `[DecidableEq β]`. -/
theorem polytime_list_decide_eq_nil {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β}
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => decide (l x = [])) encIn encBool := by
  convert (ComputableInPolyTime.listIsEmpty' encB).comp' hl using 1
  funext x
  cases l x <;> rfl

attribute [local fun_prop] zmod_add_polyTime zmod_sub_polyTime zmod_mul_polyTime
  zmod_neg_polyTime zmod_inv_polyTime polytime_getElem?_getD polytime_list_decide_eq_nil

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encBasisVec_mk_polyTime encBasisState_mk_polyTime encNoncommABPDataWith_mk_polyTime

section PolyTimeInternal

variable {p : ℕ} [Fact p.Prime]

/-- Maximum bit-length of `encZMod p` over all elements of `ZMod p`. -/
@[expose] def zmodMaxLen (p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ : Finset (ZMod p)).sup (fun w => (encZMod p w).length)

/-- Per-element encoding-length multiplier for lists over `ZMod p`. -/
@[expose] def zmodListUnitBound (p : ℕ) [Fact p.Prime] : ℕ :=
  2 * zmodMaxLen p + 1

/-- Every element of `ZMod p` encodes within `zmodMaxLen p` bits. -/
theorem length_encZMod_le (z : ZMod p) :
    (encZMod p z).length ≤ zmodMaxLen p := by
  dsimp only [zmodMaxLen]
  exact Finset.le_sup (f := fun w : ZMod p => (encZMod p w).length) (Finset.mem_univ z)

/-- Folding addition of a polynomial-time `ZMod p`-valued term over `List.range (m x)` is
computable in polynomial time. -/
theorem zmod_foldl_add_range_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {f : α → ℕ → ZMod p}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hf : ComputableInPolyTime (fun q : α × ℕ => f q.1 q.2)
      (encProd encIn encUnary) (encZMod p)) :
    ComputableInPolyTime (fun x => (List.range (m x)).foldl (fun acc k => acc + f x k) 0)
      encIn (encZMod p) := by
  have harg : ComputableInPolyTime (fun q : (α × ZMod p) × ℕ => (q.1.1, q.2))
      (encProd (encProd encIn (encZMod p)) encUnary) (encProd encIn encUnary) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun q : (α × ZMod p) × ℕ => q.1.2 + f q.1.1 q.2)
      (encProd (encProd encIn (encZMod p)) encUnary) (encZMod p) :=
    zmod_add_polyTime (by polytime) (hf.comp harg)
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encIn) (encA := encUnary) (encB := encZMod p)
    (encL := encList encUnary)
    (par := id) (list := fun x => List.range (m x)) (init := fun _ => (0 : ZMod p))
    (step := fun x acc k => acc + f x k)
    (by polytime) (by polytime) (by polytime) hstep
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (PolyBounded.const (zmodMaxLen p)) (fun _ _ acc _ _ => length_encZMod_le acc)).1

/-- A list `l : List (ZMod p)` encodes within `l.length * zmodListUnitBound p` bits. -/
private theorem length_encList_zmod_le (l : List (ZMod p)) :
    ((encList (encZMod p)) l).length ≤ l.length * zmodListUnitBound p :=
  length_encList_le (encZMod p) l (fun z _ => length_encZMod_le z)

/-- A list of `ZMod p` rows of length `≤ m` encodes within `ll.length * (2 * (m * unit) + 1)`
bits. -/
theorem length_encList_list_zmod_le (ll : List (List (ZMod p))) {m : ℕ}
    (hm : ∀ l ∈ ll, l.length ≤ m) :
    ((encList (encList (encZMod p))) ll).length ≤
      ll.length * (2 * (m * zmodListUnitBound p) + 1) := by
  refine length_encList_le (encList (encZMod p)) ll fun l hl => ?_
  exact (length_encList_zmod_le l).trans (Nat.mul_le_mul_right _ (hm l hl))

private theorem length_encList_unary_le (l : List ℕ) {m : ℕ} (hm : ∀ k ∈ l, k ≤ m) :
    ((encList encUnary) l).length ≤ l.length * (2 * m + 1) := by
  refine length_encList_le encUnary l fun k hk => ?_
  simpa [encUnary_apply] using hm k hk

private theorem length_encBasisVec_le (b : BasisVec (ZMod p)) {m k normLen invLen : ℕ}
    (hpiv : b.pivCol ≤ m) (hrow : b.rowIdx ≤ k)
    (hnorm : b.normRow.length ≤ normLen) (hinv : b.invCoord.length ≤ invLen) :
    (encBasisVec p b).length ≤
      2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p)) := by
  rw [encBasisVec_apply, encBasisVecFields]
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  have h1 := (length_encList_zmod_le b.normRow).trans (Nat.mul_le_mul_right _ hnorm)
  have h2 := (length_encList_zmod_le b.invCoord).trans (Nat.mul_le_mul_right _ hinv)
  omega

private theorem length_encBasisState_le (st : BasisState (ZMod p))
    {m k normLen invLen rMax : ℕ}
    (hb : ∀ b ∈ st.basis, b.pivCol ≤ m ∧ b.rowIdx ≤ k ∧
      b.normRow.length ≤ normLen ∧ b.invCoord.length ≤ invLen)
    (hrc : ∀ c ∈ st.rowCoords, c.length ≤ rMax) :
    (encBasisState p st).length ≤
      2 * (st.basis.length * (2 * (2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p))) + 1)) + 1 +
      st.rowCoords.length * (2 * (rMax * zmodListUnitBound p) + 1) := by
  rw [encBasisState_apply, encBasisStateFields, length_encProd, encZModMat]
  have hB : ((encList (encBasisVec p)) st.basis).length ≤
      st.basis.length * (2 * (2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p))) + 1) := by
    refine length_encList_le (encBasisVec p) st.basis fun b hbmem => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb b hbmem
    exact length_encBasisVec_le b h1 h2 h3 h4
  have hR := length_encList_list_zmod_le st.rowCoords hrc
  dsimp only
  omega

private def reduceOneRowStep (m r : ℕ) (acc : List (ZMod p) × List (ZMod p))
    (b : BasisVec (ZMod p)) : List (ZMod p) × List (ZMod p) :=
  let α := acc.1.getD b.pivCol 0
  (vecSubScale m acc.1 α b.normRow, vecAddScale r acc.2 α b.invCoord)

private theorem reduceOneRowStep_polyTime :
    ComputableInPolyTime
      (fun ⟨⟨⟨m, r⟩, acc⟩, b⟩ => reduceOneRowStep (p := p) m r acc b)
      (encProd (encProd (encProd encUnary encUnary)
        (encProd (encList (encZMod p)) (encList (encZMod p)))) (encBasisVec p))
      (encProd (encList (encZMod p)) (encList (encZMod p))) := by
  polytime [reduceOneRowStep, vecSubScale, vecAddScale, vecSubScaleWith, vecAddScaleWith]

private theorem reduceOneRow_spec :
    ComputableInPolyTime
      (fun ⟨⟨m, basis⟩, v⟩ => reduceOneRow (K := ZMod p) m basis v)
      (encProd (encProd encUnary (encList (encBasisVec p))) (encList (encZMod p)))
      (encProd (encList (encZMod p)) (encList (encZMod p))) ∧
    ∀ (m : ℕ) (basis : List (BasisVec (ZMod p))) (v : List (ZMod p)),
      (reduceOneRow m basis v).1.length = m ∧
      (reduceOneRow m basis v).2.length = basis.length := by
  let encIn := encProd (encProd encUnary (encList (encBasisVec p))) (encList (encZMod p))
  let inv : (ℕ × List (BasisVec (ZMod p))) × List (ZMod p) →
      List (BasisVec (ZMod p)) → List (ZMod p) × List (ZMod p) → Prop :=
    fun ⟨⟨m, basis⟩, _⟩ _ acc => acc.1.length = m ∧ acc.2.length = basis.length
  let sizeFn : (ℕ × List (BasisVec (ZMod p))) × List (ZMod p) → ℕ :=
    fun q =>
      let L := (encIn q).length
      2 * (L * zmodListUnitBound p) + 1 + L * zmodListUnitBound p
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary encUnary)
    (encA := encBasisVec p) (encB := encProd (encList (encZMod p)) (encList (encZMod p)))
    (encL := encList (encBasisVec p))
    (par := fun ⟨⟨m, basis⟩, _⟩ => (m, basis.length)) (list := fun ⟨⟨_, basis⟩, _⟩ => basis)
    (init := fun ⟨⟨m, basis⟩, v⟩ =>
      ((List.range m).map (fun col => v.getD col 0), List.replicate basis.length (0 : ZMod p)))
    (step := fun ⟨m, r⟩ acc b => reduceOneRowStep m r acc b)
    (by polytime) (by polytime) (by polytime) reduceOneRowStep_polyTime inv
    (fun ⟨⟨_, _⟩, _⟩ => by simp [inv])
    (fun ⟨⟨_, _⟩, _⟩ _ _ _ _ _ => ⟨vecSubScale_length .., vecAddScale_length ..⟩)
    (size := sizeFn) (by growth_poly)
    (fun ⟨⟨m, basis⟩, v⟩ _ acc _ ⟨h1, h2⟩ => by
      have hm_le : m ≤ (encIn ((m, basis), v)).length := by enc_len [encIn]
      have hlen_le : basis.length ≤ (encIn ((m, basis), v)).length := by
        have hl := length_le_length_encList (encBasisVec p) basis
        enc_len [encIn]
      have ha1 :=
        (length_encList_zmod_le acc.1).trans (Nat.mul_le_mul_right _ (h1.le.trans hm_le))
      have ha2 :=
        (length_encList_zmod_le acc.2).trans (Nat.mul_le_mul_right _ (h2.le.trans hlen_le))
      rw [length_encProd]
      dsimp only [sizeFn]
      omega)
  exact ⟨hres.1, fun m basis v => hres.2 ((m, basis), v)⟩

@[local fun_prop]
private theorem reduceOneRow_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {basis : α → List (BasisVec (ZMod p))} {v : α → List (ZMod p)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hb : ComputableInPolyTime basis encIn (encList (encBasisVec p)))
    (hv : ComputableInPolyTime v encIn (encList (encZMod p))) :
    ComputableInPolyTime (fun x => reduceOneRow (m x) (basis x) (v x))
      encIn (encProd (encList (encZMod p)) (encList (encZMod p))) :=
  reduceOneRow_spec.1.comp ((hm.prod hb).prod hv)

private theorem reduceOneRow_lengths (m : ℕ) (basis : List (BasisVec (ZMod p)))
    (v : List (ZMod p)) :
    (reduceOneRow m basis v).1.length = m ∧
    (reduceOneRow m basis v).2.length = basis.length :=
  reduceOneRow_spec.2 m basis v

private theorem basisReduceStep_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × BasisState (ZMod p)) × (List (ZMod p) × ℕ) =>
        basisReduceStep (K := ZMod p) q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encBasisState p))
        (encProd (encList (encZMod p)) encUnary))
      (encBasisState p) := by
  dsimp only [basisReduceStep, basisReduceStepWith]
  have hred : reduceOneRowWith (fieldBasisOps (ZMod p)) = reduceOneRow := rfl
  simp only [hred]
  dsimp only [fieldBasisOps]
  exact ComputableInPolyTime.optionElimWithInput (encB := encUnary)
    (by polytime) (by polytime) (by polytime)

private structure BasisReduceSizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p)) : Prop where
  basis_length_le : st.basis.length ≤ consumed.length
  basis_bounds : ∀ b ∈ st.basis, b.pivCol ≤ q.1 ∧ b.rowIdx ≤ q.2.length ∧
    b.normRow.length = q.1 ∧ b.invCoord.length ≤ consumed.length
  rowCoords_length : st.rowCoords.length = consumed.length
  rowCoord_length_le : ∀ c ∈ st.rowCoords, c.length ≤ consumed.length

private theorem basisReduceStep_preserves_sizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p)) (vp : List (ZMod p) × ℕ)
    (hpref : consumed ++ [vp] <+: q.2.zipIdx) (hinv : BasisReduceSizeInv q consumed st) :
    BasisReduceSizeInv q (consumed ++ [vp]) (basisReduceStep q.1 st vp) := by
  have hj_lt : vp.2 < q.2.length := List.snd_lt_of_mem_zipIdx (hpref.subset (by simp))
  have hres_len := reduceOneRow_lengths q.1 st.basis vp.1
  have hb_old : ∀ b ∈ st.basis, b.pivCol ≤ q.1 ∧ b.rowIdx ≤ q.2.length ∧
      b.normRow.length = q.1 ∧ b.invCoord.length ≤ (consumed ++ [vp]).length := fun b hbm => by
    obtain ⟨h1, h2, h3, h4⟩ := hinv.basis_bounds b hbm
    exact ⟨h1, h2, h3, h4.trans (by simp)⟩
  have hrc_old : ∀ c ∈ st.rowCoords, c.length ≤ (consumed ++ [vp]).length := fun c hcm =>
    (hinv.rowCoord_length_le c hcm).trans (by simp)
  have hlen := hinv.basis_length_le
  dsimp only [basisReduceStep, basisReduceStepWith]
  have hred : reduceOneRowWith (fieldBasisOps (ZMod p)) = reduceOneRow := rfl
  simp only [hred]
  dsimp only [fieldBasisOps]
  cases hf : (List.range q.1).find?
      (fun col => decide ((reduceOneRow q.1 st.basis vp.1).1.getD col 0 ≠ 0)) with
  | none =>
    dsimp only [Option.elim]
    refine ⟨hlen.trans (by simp), hb_old, by simp [hinv.rowCoords_length], fun c hcm => ?_⟩
    rcases List.mem_append.mp hcm with hcm | hcm
    · exact hrc_old c hcm
    · rw [List.mem_singleton.mp hcm, hres_len.2]
      simp only [List.length_append, List.length_singleton]
      omega
  | some pcol =>
    have hpcol_lt : pcol < q.1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    dsimp only [Option.elim]
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun b hbm => ?_,
      by simp [hinv.rowCoords_length], fun c hcm => ?_⟩
    · rcases List.mem_append.mp hbm with hbm | hbm
      · exact hb_old b hbm
      · rw [List.mem_singleton.mp hbm]
        refine ⟨Nat.le_of_lt hpcol_lt, Nat.le_of_lt hj_lt, by simpa using hres_len.1, ?_⟩
        simp only [List.length_append, List.length_map, List.length_singleton, hres_len.2]
        omega
    · rcases List.mem_append.mp hcm with hcm | hcm
      · exact hrc_old c hcm
      · rw [List.mem_singleton.mp hcm]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega

private abbrev encBasisReduceInput (p : ℕ) : (ℕ × List (List (ZMod p))) ↪ List Bool :=
  encProd encUnary (encZModMat p)

private theorem length_encBasisState_of_sizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p))
    (hpref : consumed <+: q.2.zipIdx) (hinv : BasisReduceSizeInv q consumed st) :
    (encBasisState p st).length ≤
      (16 * zmodListUnitBound p + 32) * ((encBasisReduceInput p q).length + 1) ^ 2 := by
  set L := (encBasisReduceInput p q).length
  have hcons_le : consumed.length ≤ q.2.length := by simpa using hpref.length_le
  have hm_le : q.1 ≤ L := by enc_len [L, encBasisReduceInput]
  have hrows_le : q.2.length ≤ L := by
    have h1 := length_le_length_encList (encList (encZMod p)) q.2
    enc_len [L, encBasisReduceInput, encZModMat]
  have hst_basis : st.basis.length ≤ L := hinv.basis_length_le.trans (hcons_le.trans hrows_le)
  have hst_rc : st.rowCoords.length ≤ L := hinv.rowCoords_length ▸ hcons_le.trans hrows_le
  have hb' : ∀ b ∈ st.basis, b.pivCol ≤ L ∧ b.rowIdx ≤ L ∧
      b.normRow.length ≤ L ∧ b.invCoord.length ≤ L := fun b hbm => by
    obtain ⟨h1, h2, h3, h4⟩ := hinv.basis_bounds b hbm
    exact ⟨h1.trans hm_le, h2.trans hrows_le, h3 ▸ hm_le, h4.trans (hcons_le.trans hrows_le)⟩
  have hrc' : ∀ r ∈ st.rowCoords, r.length ≤ L := fun r hrm =>
    (hinv.rowCoord_length_le r hrm).trans (hcons_le.trans hrows_le)
  -- Combine elementwise length bounds into a quadratic bound in `L + 1`
  set U := zmodListUnitBound p
  have hlen_st := length_encBasisState_le st hb' hrc'
  change (encBasisState p st).length ≤
    2 * (st.basis.length * (2 * (2 * L + 1 + (2 * L + 1 +
      (2 * (L * U) + 1 + L * U))) + 1)) + 1 + st.rowCoords.length * (2 * (L * U) + 1) at hlen_st
  have hmul_b := Nat.mul_le_mul_right
    (2 * (2 * L + 1 + (2 * L + 1 + (2 * (L * U) + 1 + L * U))) + 1) hst_basis
  have hmul_r := Nat.mul_le_mul_right (2 * (L * U) + 1) hst_rc
  have hcalc : 2 * (L * (2 * (2 * L + 1 + (2 * L + 1 + (2 * (L * U) + 1 + L * U))) + 1)) +
      1 + L * (2 * (L * U) + 1) ≤ (16 * U + 32) * (L + 1) ^ 2 := by
    nlinarith
  exact hlen_st.trans (le_trans (by omega) hcalc)

private theorem basisReduce_polyTime :
    ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) => basisReduce q.1 q.2)
      (encBasisReduceInput p)
      (encProd (encList encUnary) (encZModMat p)) := by
  have hfold : ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) =>
        q.2.zipIdx.foldl (basisReduceStep q.1) { basis := [], rowCoords := [] })
      (encBasisReduceInput p) (encBasisState p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encBasisReduceInput p) (encP := encUnary)
      (encA := encProd (encList (encZMod p)) encUnary)
      (encB := encBasisState p) (encL := encList (encProd (encList (encZMod p)) encUnary))
      (par := fun q => q.1) (list := fun q => q.2.zipIdx)
      (init := fun _ => ({ basis := [], rowCoords := [] } : BasisState (ZMod p)))
      (by polytime) (by polytime) (by polytime) basisReduceStep_polyTime
      BasisReduceSizeInv
      (fun _ => ⟨by simp, by simp, rfl, by simp⟩)
      basisReduceStep_preserves_sizeInv
      (PolyBounded.of_forall_le _ 2 (fun _ => le_rfl))
      length_encBasisState_of_sizeInv).1
  exact ComputableInPolyTime.prod
    (ComputableInPolyTime.mapWithInput (encBasisState_basis_polyTime p hfold) (by polytime))
    (encBasisState_rowCoords_polyTime p hfold)

end PolyTimeInternal

/-! ### Layered Non-Commutative ABP PIT and Equivalence in `P` -/

private theorem getD_ofFn_lt {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ}
    (hi : i < n) : (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Reading index `i < n` of `(List.range n).map f` via `getD` returns `f i`. -/
theorem getD_range_map_lt {α : Type*} {n : ℕ} (f : ℕ → α) (d : α) {i : ℕ}
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem range_map_congr {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) {f₁ f₂ : ℕ → α}
    (hf : ∀ i < n₁, f₁ i = f₂ i) :
    (List.range n₁).map f₁ = (List.range n₂).map f₂ := by
  subst h
  exact List.map_congr_left fun i hi => hf i (List.mem_range.mp hi)

private theorem range_foldl_congr {β : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) {f₁ f₂ : β → ℕ → β}
    (init : β) (hf : ∀ acc i, i < n₁ → f₁ acc i = f₂ acc i) :
    (List.range n₁).foldl f₁ init = (List.range n₂).foldl f₂ init := by
  subst h
  induction n₁ generalizing f₁ f₂ init with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih init (fun acc i hi => hf acc i (Nat.lt_succ_of_lt hi))]
    exact hf _ n (Nat.lt_succ_self n)

/-- Folding addition over `List.range n` matches `∑ l ∈ Finset.range n, f l`. -/
theorem sum_range_eq_foldl_zmod {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).foldl (fun acc l => acc + f l) 0) = ∑ l ∈ Finset.range n, f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

/-- Layer width function of a serialized `NoncommABPData R`, forcing source and sink widths `1`. -/
@[expose] def NoncommABPData.widthAt {R : Type*} (D : NoncommABPData R) (k : ℕ) : ℕ :=
  if k = 0 ∨ k = D.degree then 1 else D.widths.getD k 0

/-- Interpret a serialized `NoncommABPData R` as a formal `NoncommABP S (Fin D.numVars) D.degree`
by mapping each entry along `f : R → S`. -/
abbrev NoncommABPData.toNoncommABPWith {R S : Type*} [Zero R] [CommSemiring S] (f : R → S)
    (D : NoncommABPData R) : NoncommABP S (Fin D.numVars) D.degree where
  width := D.widthAt
  width_zero := by simp [NoncommABPData.widthAt]
  width_deg := by simp [NoncommABPData.widthAt]
  weight k x := Matrix.of fun i j =>
    f ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0)

/-- Interpret a serialized `NoncommABPData R` as a formal `NoncommABP R (Fin D.numVars)
D.degree`. -/
@[expose] def NoncommABPData.toNoncommABP {R : Type*} [CommSemiring R] (D : NoncommABPData R) :
    NoncommABP R (Fin D.numVars) D.degree :=
  D.toNoncommABPWith id

/-- Dimension and boundary well-formedness predicate for `NoncommABPData R`. -/
structure NoncommABPData.WellFormed {R : Type*} (D : NoncommABPData R) : Prop where
  /-- Width table has one entry for each layer `0, …, degree`. -/
  widths_length : D.widths.length = D.degree + 1
  /-- Source layer has width `1`. -/
  width_zero : D.widths.getD 0 0 = 1
  /-- Sink layer has width `1`. -/
  width_deg : D.widths.getD D.degree 0 = 1
  /-- Weight table has one transition layer per degree step. -/
  weights_length : D.weights.length = D.degree
  /-- Every layer `k < degree` has `numVars` matrices of shape `width k × width (k + 1)`. -/
  layer_shapes : ∀ k < D.degree,
    (D.weights.getD k []).length = D.numVars ∧
    ∀ x ∈ D.weights.getD k [],
      x.length = D.widths.getD k 0 ∧ ∀ r ∈ x, r.length = D.widths.getD (k + 1) 0

/-- Boolean well-formedness checker for `NoncommABPData R`. -/
@[expose] def NoncommABPData.checkWellFormed {R : Type*} (D : NoncommABPData R) : Bool :=
  (D.widths.length == D.degree + 1) &&
  (D.widths.getD 0 0 == 1) &&
  (D.widths.getD D.degree 0 == 1) &&
  (D.weights.length == D.degree) &&
  (List.range D.degree).all fun k =>
    let wk := D.widths.getD k 0
    let wk1 := D.widths.getD (k + 1) 0
    let layer := D.weights.getD k []
    (layer.length == D.numVars) &&
    layer.all fun x => (x.length == wk) && x.all fun r => r.length == wk1

/-- `D.checkWellFormed = true` iff `D.WellFormed`. -/
theorem NoncommABPData.checkWellFormed_eq_true_iff {R : Type*} (D : NoncommABPData R) :
    D.checkWellFormed = true ↔ D.WellFormed := by
  dsimp only [NoncommABPData.checkWellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro h
    exact ⟨⟨⟨⟨h.widths_length, h.width_zero⟩, h.width_deg⟩, h.weights_length⟩, h.layer_shapes⟩

/-- Polynomial-time computability of `NoncommABPData.checkWellFormed` for any coefficient encoding
`encR`. -/
@[local fun_prop]
theorem NoncommABPData.checkWellFormed_polyTime (R : Type) (encR : R ↪ List Bool) :
    ComputableInPolyTime (NoncommABPData.checkWellFormed (R := R))
      (encNoncommABPDataWith R encR) encBool := by
  polytime [NoncommABPData.checkWellFormed]

/-- For well-formed `D`, `D.widthAt k` agrees with `D.widths.getD k 0` at every `k`. -/
theorem NoncommABPData.widthAt_eq {R : Type*} {D : NoncommABPData R}
    (hD : D.WellFormed) (k : ℕ) : D.widthAt k = D.widths.getD k 0 := by
  dsimp only [NoncommABPData.widthAt]
  by_cases hk0 : k = 0
  · subst hk0
    simpa using hD.width_zero.symm
  · by_cases hkd : k = D.degree
    · subst hkd
      simpa [hk0] using hD.width_deg.symm
    · simp only [hk0, hkd, or_self, ↓reduceIte]

/-- For well-formed `D`, `D.toNoncommABP.width k` agrees with `D.widths.getD k 0` at every `k`. -/
theorem NoncommABPData.width_toNoncommABP_eq {R : Type*} [CommSemiring R] {D : NoncommABPData R}
    (hD : D.WellFormed) (k : ℕ) : D.toNoncommABP.width k = D.widths.getD k 0 :=
  D.widthAt_eq hD k

/-- Serialize any `NoncommABP R (Fin n) d` into a well-formed `NoncommABPData R` computing the
exact same polynomial. -/
@[expose] def NoncommABPData.ofNoncommABP {R : Type*} [CommSemiring R] {n d : ℕ}
    (A : NoncommABP R (Fin n) d) : NoncommABPData R where
  numVars := n
  degree := d
  widths := List.ofFn fun k : Fin (d + 1) => A.width k.val
  weights := List.ofFn fun k : Fin d =>
    List.ofFn fun x : Fin n =>
      List.ofFn fun i : Fin (A.width k.val) =>
        List.ofFn fun j : Fin (A.width (k.val + 1)) => A.weight k.val x i j

/-- Every serialized `NoncommABPData.ofNoncommABP A` is well-formed. -/
theorem NoncommABPData.ofNoncommABP_wellFormed {R : Type*} [CommSemiring R] {n d : ℕ}
    (A : NoncommABP R (Fin n) d) : (NoncommABPData.ofNoncommABP A).WellFormed := by
  refine ⟨by simp [ofNoncommABP], ?_, ?_, by simp [ofNoncommABP], fun k hk => ?_⟩
  · dsimp only [ofNoncommABP]
    rw [getD_ofFn_lt _ _ (Nat.zero_lt_succ d)]
    exact A.width_zero
  · dsimp only [ofNoncommABP]
    rw [getD_ofFn_lt _ _ (Nat.lt_succ_self d)]
    exact A.width_deg
  · have hk' : k < d := hk
    have hw_k : (ofNoncommABP A).widths.getD k 0 = A.width k := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ (Nat.lt_succ_of_le (Nat.le_of_lt hk'))
    have hw_k1 : (ofNoncommABP A).widths.getD (k + 1) 0 = A.width (k + 1) := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ (Nat.succ_lt_succ hk')
    have hlayer : (ofNoncommABP A).weights.getD k [] =
        List.ofFn fun x : Fin n => List.ofFn fun i : Fin (A.width k) =>
          List.ofFn fun j : Fin (A.width (k + 1)) => A.weight k x i j := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ hk'
    rw [hw_k, hw_k1, hlayer]
    refine ⟨by simp [ofNoncommABP], fun x hx => ?_⟩
    obtain ⟨v, _, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hr
    simp

/-- Two layered `NoncommABP`s with equal widths on `0..d` and equal weights on layers `0..d-1`
compute the same polynomial. -/
theorem noncommABP_polynomial_eq_of_eq_on {R : Type*} [CommRing R] {n d : ℕ}
    (A B : NoncommABP R (Fin n) d)
    (hw : ∀ k ≤ d, A.width k = B.width k)
    (hwt : ∀ (k : ℕ) (_hk : k < d) (x : Fin n) (i : ℕ)
      (hiA : i < A.width k) (hiB : i < B.width k) (j : ℕ)
      (hjA : j < A.width (k + 1)) (hjB : j < B.width (k + 1)),
      A.weight k x ⟨i, hiA⟩ ⟨j, hjA⟩ = B.weight k x ⟨i, hiB⟩ ⟨j, hjB⟩) :
    A.polynomial = B.polynomial := by
  have hpre : ∀ k ≤ d, ∀ (i : ℕ) (hiA : i < A.width k) (hiB : i < B.width k),
      A.pre k ⟨i, hiA⟩ = B.pre k ⟨i, hiB⟩ := by
    intro k hk
    induction k with
    | zero =>
      intro i hiA hiB
      have hi0 : i = 0 := Nat.lt_one_iff.mp (A.width_zero ▸ hiA)
      subst hi0
      rw [A.pre_zero, B.pre_zero]
    | succ k ih =>
      intro i hiA hiB
      rw [A.pre_succ, B.pre_succ]
      let e : Fin (A.width k) ≃ Fin (B.width k) := (Fin.castOrderIso (hw k (by omega))).toEquiv
      refine Fintype.sum_equiv e _ _ fun u => ?_
      rw [ih (by omega) u.val u.isLt (hw k (by omega) ▸ u.isLt)]
      congr 1
      simp only [NoncommABP.edge]
      exact Finset.sum_congr rfl fun x _ => by
        rw [hwt k hk x u.val u.isLt (hw k (by omega) ▸ u.isLt) i hiA hiB]
        rfl
  rw [NoncommABP.polynomial, NoncommABP.polynomial]
  exact Fintype.sum_equiv (Fin.castOrderIso (hw d le_rfl)).toEquiv _ _ fun u =>
    hpre d le_rfl u.val u.isLt (hw d le_rfl ▸ u.isLt)

/-- Round-tripping `A` through `NoncommABPData.ofNoncommABP` and `.toNoncommABP` preserves
`A.polynomial`. -/
theorem NoncommABPData.polynomial_toNoncommABP_ofNoncommABP {R : Type*} [CommRing R] {n d : ℕ}
    (A : NoncommABP R (Fin n) d) :
    (NoncommABPData.ofNoncommABP A).toNoncommABP.polynomial = A.polynomial := by
  let D := NoncommABPData.ofNoncommABP A
  have hwf := ofNoncommABP_wellFormed A
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP A (fun k hk => ?_)
    (fun k hk x i _ hiA j _ hjA => ?_)
  · rw [D.width_toNoncommABP_eq hwf k]
    exact getD_ofFn_lt _ _ (Nat.lt_succ_of_le hk)
  · change (((D.weights.getD k []).getD x.val []).getD i []).getD j 0 = _
    have hk' : k < d := hk
    have hx' : x.val < n := x.isLt
    dsimp only [D, ofNoncommABP]
    rw [getD_ofFn_lt _ _ hk']
    dsimp only
    rw [getD_ofFn_lt _ _ hx', getD_ofFn_lt _ _ hiA, getD_ofFn_lt _ _ hjA]
    rfl

/-- Single dot-product transition entry `(k, C, j, a, x)` for `NoncommABPData (ZMod p)`. -/
private def NoncommABPData.transEntry {p : ℕ} [Fact p.Prime] (D : NoncommABPData (ZMod p))
    (k : ℕ) (C : List (List (ZMod p))) (j a x : ℕ) : ZMod p :=
  (List.range (D.widths.getD k 0)).foldl
    (fun acc l =>
      acc + (C.getD l []).getD a 0 *
        ((((D.weights.getD k []).getD x []).getD l []).getD j 0))
    0

/-- List-level transition rows for `NoncommABPData (ZMod p)` at layer `k → k + 1`. -/
private def razShpilkaDataTransitionRows {p : ℕ} [Fact p.Prime] (D : NoncommABPData (ZMod p))
    (k r : ℕ) (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (D.widths.getD (k + 1) 0)).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range D.numVars).map fun x => D.transEntry k C j a x

/-- One Raz–Shpilka layer transition step on `NoncommABPData (ZMod p)`. -/
private def razShpilkaDataStep {p : ℕ} [Fact p.Prime] (D : NoncommABPData (ZMod p))
    (st : List ℕ × List (List (ZMod p))) (k : ℕ) : List ℕ × List (List (ZMod p)) :=
  basisReduce (st.1.length * D.numVars) (razShpilkaDataTransitionRows D k st.1.length st.2)

/-- Raz–Shpilka PIT decision procedure directly on serialized `NoncommABPData (ZMod p)`. -/
def razShpilkaDataIsZero {p : ℕ} [Fact p.Prime] (D : NoncommABPData (ZMod p)) : Bool :=
  D.checkWellFormed &&
    ((List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]])).1.isEmpty

private theorem razShpilkaDataTransitionRows_eq {p : ℕ} [Fact p.Prime]
    {D : NoncommABPData (ZMod p)} (hD : D.WellFormed) (k r : ℕ) (C : List (List (ZMod p))) :
    razShpilkaDataTransitionRows D k r C = razShpilkaTransitionRows D.toNoncommABP k r C := by
  dsimp only [razShpilkaDataTransitionRows, NoncommABPData.transEntry, razShpilkaTransitionRows]
  refine range_map_congr (D.width_toNoncommABP_eq hD (k + 1)).symm fun j hj_lt => ?_
  have hj' : j < D.toNoncommABP.width (k + 1) := (D.width_toNoncommABP_eq hD (k + 1)).symm ▸ hj_lt
  refine List.flatMap_congr fun a _ => List.map_congr_left fun x hx => ?_
  have hx_lt : x < D.numVars := List.mem_range.mp hx
  simp only [hj', hx_lt, ↓reduceDIte]
  refine range_foldl_congr (D.width_toNoncommABP_eq hD k).symm 0 fun acc l hl_lt => ?_
  have hl' : l < D.toNoncommABP.width k := (D.width_toNoncommABP_eq hD k).symm ▸ hl_lt
  simp only [hl', ↓reduceDIte]
  rfl

private theorem razShpilkaDataLayers_eq {p : ℕ} [Fact p.Prime] {D : NoncommABPData (ZMod p)}
    (hD : D.WellFormed) :
    (List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]]) =
      razShpilkaLayers D.toNoncommABP := by
  have hprefix : ∀ t ≤ D.degree,
      (List.range t).foldl (razShpilkaDataStep D) ([0], [[1]]) =
        (List.range t).foldl (razShpilkaStep D.toNoncommABP) ([0], [[1]]) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt ht)]
      dsimp only [razShpilkaDataStep, razShpilkaStep]
      rw [razShpilkaDataTransitionRows_eq hD]
  exact hprefix D.degree le_rfl

/-- Correctness of the serialized layered-ABP PIT decider `razShpilkaDataIsZero`. -/
theorem razShpilkaDataIsZero_eq_true_iff {p : ℕ} [Fact p.Prime] (D : NoncommABPData (ZMod p)) :
    razShpilkaDataIsZero D = true ↔ D.WellFormed ∧ D.toNoncommABP.polynomial = 0 := by
  dsimp only [razShpilkaDataIsZero]
  rw [Bool.and_eq_true, D.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨hwf, his⟩
    refine ⟨hwf, ?_⟩
    rw [← (razShpilka_inv D.toNoncommABP D.degree).pivots_isEmpty_iff_polynomial_eq_zero]
    simpa [razShpilkaLayers, razShpilkaDataLayers_eq hwf] using his
  · rintro ⟨hwf, hzero⟩
    refine ⟨hwf, ?_⟩
    have h0 :=
      (razShpilka_inv D.toNoncommABP D.degree).pivots_isEmpty_iff_polynomial_eq_zero.mpr
        hzero
    simpa [razShpilkaLayers, razShpilkaDataLayers_eq hwf] using h0

/-- Language of well-formed layered non-commutative ABPs over `ZMod p` computing `0`. -/
@[expose] def NoncommABPPIT (p : ℕ) : Set (NoncommABPData (ZMod p)) :=
  { D | D.WellFormed ∧ D.toNoncommABP.polynomial = 0 }

section NoncommABPPolyTime

variable {p : ℕ} [Fact p.Prime]

@[local fun_prop]
private theorem abpTransEntry_polyTime {α : Type} {encIn : α ↪ List Bool}
    {D : α → NoncommABPData (ZMod p)} {k : α → ℕ} {C : α → List (List (ZMod p))}
    {j a x : α → ℕ}
    (hD : ComputableInPolyTime D encIn (encNoncommABPData p))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encZModMat p))
    (hj : ComputableInPolyTime j encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun q => (D q).transEntry (k q) (C q) (j q) (a q) (x q))
      encIn (encZMod p) := by
  let encL := encProd (encProd (encNoncommABPData p) encUnary) (encZModMat p)
  let encPair := encProd encL (encProd (encProd encUnary encUnary) encUnary)
  have hbase : ComputableInPolyTime
      (fun ⟨⟨⟨D', k'⟩, C'⟩, ⟨⟨j', a'⟩, x'⟩⟩ => D'.transEntry k' C' j' a' x')
      encPair (encZMod p) :=
    zmod_foldl_add_range_polyTime (encIn := encPair) (by polytime) (by polytime)
  exact hbase.comp (((hD.prod hk).prod hC).prod ((hj.prod ha).prod hx))

private theorem razShpilkaDataStep_polyTime :
    ComputableInPolyTime
      (fun ⟨⟨D, st⟩, k⟩ => razShpilkaDataStep (p := p) D st k)
      (encProd (encProd (encNoncommABPData p)
        (encProd (encList encUnary) (encList (encList (encZMod p))))) encUnary)
      (encProd (encList encUnary) (encList (encList (encZMod p)))) := by
  unfold razShpilkaDataStep
  have harg : ComputableInPolyTime
      (fun ⟨⟨D, st⟩, k⟩ =>
        (st.1.length * D.numVars, razShpilkaDataTransitionRows D k st.1.length st.2))
      (encProd (encProd (encNoncommABPData p)
        (encProd (encList encUnary) (encList (encList (encZMod p))))) encUnary)
      (encBasisReduceInput p) := by
    polytime [razShpilkaDataTransitionRows]
  convert (basisReduce_polyTime (p := p)).comp' harg using 1

/-- Polynomial-time computability of `razShpilkaDataIsZero` under `encNoncommABPData p`. -/
@[local fun_prop]
theorem razShpilkaDataIsZero_polyTime :
    ComputableInPolyTime (razShpilkaDataIsZero (p := p))
      (encNoncommABPData p) encBool := by
  let encIn := encNoncommABPData p
  let encSt := encProd (encList encUnary) (encList (encList (encZMod p)))
  let inv : NoncommABPData (ZMod p) → List ℕ → List ℕ × List (List (ZMod p)) → Prop :=
    fun D _ st =>
      st.1.length ≤ (encIn D).length + 1 ∧
      (∀ i ∈ st.1, i ≤ (encIn D).length) ∧
      st.2.length ≤ (encIn D).length + 1 ∧
      (∀ r ∈ st.2, r.length ≤ (encIn D).length + 1)
  -- Each layer step preserves the encoding-length invariant via `basisReduce_spec`
  have hpreserve : ∀ (D : NoncommABPData (ZMod p)) (consumed : List ℕ)
      (st : List ℕ × List (List (ZMod p))) (k : ℕ),
      consumed ++ [k] <+: List.range D.degree →
      inv D consumed st →
      inv D (consumed ++ [k]) (razShpilkaDataStep D st k) := by
    intro D _ st k _ _
    set rows := razShpilkaDataTransitionRows D k st.1.length st.2
    have hspec := basisReduce_spec (st.1.length * D.numVars) rows
    have hrows_len : rows.length = D.widths.getD (k + 1) 0 := by
      simp [rows, razShpilkaDataTransitionRows]
    have hrows_le : rows.length ≤ (encIn D).length :=
      hrows_len ▸ (getD_nat_le_length_encList_unary D.widths (k + 1)).trans
        (encNoncommABPDataWith_widths_length_le (ZMod p) (encZMod p) D)
    dsimp only [inv, razShpilkaDataStep]
    exact ⟨hspec.pivots_length_le.trans (hrows_le.trans (Nat.le_succ _)),
      fun i hi => Nat.le_trans (Nat.le_of_lt (hspec.pivots_lt i hi)) hrows_le,
      hspec.coords_length.le.trans (hrows_le.trans (Nat.le_succ _)),
      fun r hr =>
        (hspec.coord_length_le r hr).trans
          (hspec.pivots_length_le.trans (hrows_le.trans (Nat.le_succ _)))⟩
  -- Quadratic bit-length bound on intermediate layer states
  have hbound : ∀ (D : NoncommABPData (ZMod p)) (consumed : List ℕ)
      (st : List ℕ × List (List (ZMod p))),
      consumed <+: List.range D.degree → inv D consumed st →
        (encSt st).length ≤ (4 * zmodListUnitBound p + 12) * ((encIn D).length + 1) ^ 2 := by
    intro D _ st _ ⟨h1, h2, h3, h4⟩
    set L := (encIn D).length
    have hst1 := (length_encList_unary_le st.1 h2).trans (Nat.mul_le_mul_right _ h1)
    have hst2 := (length_encList_list_zmod_le st.2 h4).trans (Nat.mul_le_mul_right _ h3)
    have hpair : (encSt st).length = 2 * ((encList encUnary) st.1).length + 1 +
        ((encList (encList (encZMod p))) st.2).length := length_encProd _ _ st
    nlinarith
  have hfold : ComputableInPolyTime
      (fun D : NoncommABPData (ZMod p) =>
        (List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]]))
      encIn encSt :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encIn) (encP := encIn) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := id) (list := fun D => List.range D.degree) (init := fun _ => ([0], [[1]]))
      (by polytime) (by polytime) (by polytime)
      razShpilkaDataStep_polyTime inv (fun _ => by simp [inv]) hpreserve
      (PolyBounded.of_forall_le _ 2 (fun _ => le_rfl)) hbound).1
  polytime [razShpilkaDataIsZero]

/-- Composition helper for `razShpilkaDataIsZero` in `PolyTime` Aesop proofs. -/
@[local aesop safe apply (rule_sets := [PolyTime])]
theorem razShpilkaDataIsZero_comp_polyTime {α : Type} {encIn : α ↪ List Bool}
    {D : α → NoncommABPData (ZMod p)} (hD : ComputableInPolyTime D encIn (encNoncommABPData p)) :
    ComputableInPolyTime (fun x => razShpilkaDataIsZero (D x)) encIn encBool :=
  razShpilkaDataIsZero_polyTime.comp' hD

end NoncommABPPolyTime

/-! ### Coefficient-parametric pair subtraction and equivalence reduction -/

section NoncommABPPair

/-- Extract the left `NoncommABPData R` from a `NoncommABPPairData R`. -/
abbrev NoncommABPPairData.lhs {R : Type*} (P : NoncommABPPairData R) : NoncommABPData R :=
  ⟨P.numVars, P.degree, P.lhsWidths, P.lhsWeights⟩

/-- Extract the right `NoncommABPData R` from a `NoncommABPPairData R`. -/
abbrev NoncommABPPairData.rhs {R : Type*} (P : NoncommABPPairData R) : NoncommABPData R :=
  ⟨P.numVars, P.degree, P.rhsWidths, P.rhsWeights⟩

/-- Layer width function for the difference `P.lhs - P.rhs`. -/
private def NoncommABPPairData.subWidthAt {R : Type*} (P : NoncommABPPairData R) (k : ℕ) : ℕ :=
  if (k == 0) || (k == P.degree) then 1 else P.lhsWidths.getD k 0 + P.rhsWidths.getD k 0

/-- `k = 0` case of `NoncommABPPairData.subEntry`. -/
private def NoncommABPPairData.subEntryZero {R : Type*} [Ring R] (P : NoncommABPPairData R)
    (x i j : ℕ) : R :=
  let wA1 := P.lhsWidths.getD 1 0
  let valA := (((P.lhsWeights.getD 0 []).getD x []).getD i []).getD j 0
  if P.degree == 1 then
    valA - (((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD 0 0
  else if j < wA1 then valA
  else -(((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD (j - wA1) 0

/-- `0 < k` case of `NoncommABPPairData.subEntry`. -/
private def NoncommABPPairData.subEntryPos {R : Type*} [Ring R] (P : NoncommABPPairData R)
    (k x i j : ℕ) : R :=
  let wA := P.lhsWidths.getD k 0
  let wA1 := P.lhsWidths.getD (k + 1) 0
  let valA := (((P.lhsWeights.getD k []).getD x []).getD i []).getD j 0
  let valB := (((P.rhsWeights.getD k []).getD x []).getD (i - wA) []).getD
    (if k + 1 == P.degree then 0 else j - wA1) 0
  if k + 1 == P.degree then if i < wA then valA else valB
  else if i < wA then if j < wA1 then valA else 0
  else if j < wA1 then 0 else valB

/-- Edge entry `(k, x, i, j)` for the difference `P.lhs - P.rhs` (`1 ≤ P.degree`). -/
private def NoncommABPPairData.subEntry {R : Type*} [Ring R] (P : NoncommABPPairData R)
    (k x i j : ℕ) : R :=
  if k == 0 then P.subEntryZero x i j else P.subEntryPos k x i j

/-- Serialized layer widths for `P.lhs - P.rhs`. -/
private def NoncommABPPairData.subDataWidths {R : Type*} (P : NoncommABPPairData R) : List ℕ :=
  (List.range (P.degree + 1)).map P.subWidthAt

/-- Serialized transition weights for `P.lhs - P.rhs` (`1 ≤ P.degree`). -/
private def NoncommABPPairData.subDataWeights {R : Type*} [Ring R] (P : NoncommABPPairData R) :
    List (List (List (List R))) :=
  (List.range P.degree).map fun k =>
    (List.range P.numVars).map fun x =>
      (List.range (P.subWidthAt k)).map fun i =>
        (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j

/-- Serialized difference ABP `P.lhs - P.rhs` for `1 ≤ P.degree`. -/
private abbrev NoncommABPPairData.subData {R : Type*} [Ring R] (P : NoncommABPPairData R) :
    NoncommABPData R :=
  ⟨P.numVars, P.degree, P.subDataWidths, P.subDataWeights⟩

/-- Every serialized difference ABP `P.subData` is well-formed. -/
private theorem NoncommABPPairData.subData_wellFormed {R : Type*} [Ring R]
    (P : NoncommABPPairData R) : P.subData.WellFormed := by
  refine ⟨by simp [NoncommABPPairData.subDataWidths], ?_, ?_,
    by simp [NoncommABPPairData.subDataWeights], fun k hk => ?_⟩
  · dsimp only [NoncommABPPairData.subData, NoncommABPPairData.subDataWidths]
    rw [List.getD_map_range _ _ (Nat.zero_lt_succ P.degree)]
    simp [NoncommABPPairData.subWidthAt]
  · dsimp only [NoncommABPPairData.subData, NoncommABPPairData.subDataWidths]
    rw [List.getD_map_range _ _ (Nat.lt_succ_self P.degree)]
    simp [NoncommABPPairData.subWidthAt]
  · have hk' : k < P.degree := hk
    dsimp only [NoncommABPPairData.subData, NoncommABPPairData.subDataWidths,
      NoncommABPPairData.subDataWeights]
    rw [List.getD_map_range _ _ hk', List.getD_map_range _ _ (Nat.lt_succ_of_le hk'.le),
      List.getD_map_range _ _ (Nat.succ_lt_succ hk')]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp

/-- `P.subData.toNoncommABP` computes the exact difference polynomial
`(P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).polynomial` over any commutative ring `R`. -/
private theorem NoncommABPPairData.polynomial_subData {R : Type*} [CommRing R]
    {P : NoncommABPPairData R} (hd : 1 ≤ P.degree) (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed) :
    P.subData.toNoncommABP.polynomial =
      (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).polynomial := by
  have hsub_wf : P.subData.WellFormed := P.subData_wellFormed
  have hw_dat : ∀ m ≤ P.degree, P.subData.toNoncommABP.width m = P.subWidthAt m := fun m hm =>
    (P.subData.width_toNoncommABP_eq hsub_wf m).trans
      (List.getD_map_range _ _ (Nat.lt_succ_of_le hm))
  refine noncommABP_polynomial_eq_of_eq_on P.subData.toNoncommABP
    (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd) (fun m hm => ?_)
    (fun k hk x l hlD _ j hjD _ => ?_)
  · rw [hw_dat m hm, NoncommABP.sub_width, P.lhs.width_toNoncommABP_eq hL m,
      P.rhs.width_toNoncommABP_eq hR m]
    dsimp only [NoncommABPPairData.subWidthAt]
    by_cases hm0 : m = 0 <;> by_cases hmd : m = P.degree <;> simp [hm0, hmd]
  · have hk' : k < P.degree := hk
    have hx' : x.val < P.numVars := x.isLt
    have hk_w : P.subData.toNoncommABP.weight k x ⟨l, hlD⟩ ⟨j, hjD⟩ = P.subEntry k x.val l j := by
      change (((P.subDataWeights.getD k []).getD x.val []).getD l []).getD j 0 = _
      dsimp only [NoncommABPPairData.subDataWeights]
      rw [List.getD_map_range _ _ hk', List.getD_map_range _ _ hx',
        List.getD_map_range _ _ (hw_dat k hk'.le ▸ hlD),
        List.getD_map_range _ _ (hw_dat (k + 1) hk' ▸ hjD)]
    rw [hk_w]
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl : l = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPPairData.subWidthAt, hw_dat 0 (Nat.zero_le _)] using hlD)
      by_cases hd1 : P.degree = 1
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp
          (by simpa [NoncommABPPairData.subWidthAt, hd1, hw_dat 1 hk'] using hjD)
        rw [NoncommABP.sub_weight_zero_of_deg_eq_one _ _ hd hd1]
        dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
          NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith, id_eq, Matrix.of_apply,
          Fin.cast]
        simp [hd1]
      · rw [NoncommABP.sub_weight_zero_of_deg_ne_one _ _ hd hd1]
        dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
          NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith, id_eq, Matrix.of_apply]
        simp [beq_false_of_ne hd1, Ne.symm hd1, NoncommABPData.widthAt]
    · by_cases hkd : k + 1 = P.degree
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp (by
          rw [hw_dat (k + 1) hk'] at hjD
          simpa [NoncommABPPairData.subWidthAt, hkd] using hjD)
        rw [NoncommABP.sub_weight_last _ _ hd hk0 hkd]
        dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryPos,
          NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith, id_eq, Matrix.of_apply,
          Fin.cast]
        simp [beq_false_of_ne hk0, hk0, hkd, Nat.ne_of_lt hk', NoncommABPData.widthAt]
      · rw [NoncommABP.sub_weight_mid _ _ hd hk0 (Nat.lt_of_le_of_ne hk' hkd)]
        dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryPos,
          NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith, id_eq, Matrix.of_apply]
        simp [beq_false_of_ne hk0, beq_false_of_ne hkd, hk0, hkd, Nat.ne_of_lt hk',
          NoncommABPData.widthAt]

/-- Equivalence checker on `NoncommABPPairData R` built from any PIT decider `isZero` on
`NoncommABPData R` via block subtraction (`P.subData`) for `1 ≤ P.degree`. -/
def razShpilkaDataEquivOf {R : Type*} [Ring R] (isZero : NoncommABPData R → Bool)
    (P : NoncommABPPairData R) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    if P.degree == 0 then true else isZero P.subData

/-- Correctness of `razShpilkaDataEquivOf isZero` whenever `isZero` decides layered PIT over a
commutative ring `R`. -/
theorem razShpilkaDataEquivOf_eq_true_iff {R : Type*} [CommRing R]
    {isZero : NoncommABPData R → Bool}
    (his : ∀ D : NoncommABPData R, isZero D = true ↔ D.WellFormed ∧ D.toNoncommABP.polynomial = 0)
    (P : NoncommABPPairData R) :
    razShpilkaDataEquivOf isZero P = true ↔
      P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
        P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial := by
  dsimp only [razShpilkaDataEquivOf]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff]
  by_cases hd0 : P.degree = 0
  · simp only [hd0, beq_self_eq_true, ↓reduceIte, and_true]
    have hpoly : ∀ C : NoncommABPData R, C.degree = 0 → C.toNoncommABP.polynomial = 1 := by
      rintro ⟨n, d, ws, wts⟩ hC0
      dsimp only at hC0
      subst hC0
      rw [NoncommABP.polynomial_eq_pre_deg, NoncommABP.pre_zero]
    exact ⟨fun ⟨hL, hR⟩ => ⟨hL, hR, (hpoly P.lhs hd0).trans (hpoly P.rhs hd0).symm⟩,
      fun ⟨hL, hR, _⟩ => ⟨hL, hR⟩⟩
  · have hd1 : 1 ≤ P.degree := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte, his]
    refine ⟨fun ⟨⟨hL, hR⟩, _, hzero⟩ =>
      ⟨hL, hR, by rwa [P.polynomial_subData hd1 hL hR, polynomial_sub, sub_eq_zero] at hzero⟩,
      fun ⟨hL, hR, heq⟩ => ⟨⟨hL, hR⟩, P.subData_wellFormed,
        by rwa [P.polynomial_subData hd1 hL hR, polynomial_sub, sub_eq_zero]⟩⟩

private theorem subWidthAt_polyTime {R α : Type} {encR : R ↪ List Bool} {encIn : α ↪ List Bool}
    {P : α → NoncommABPPairData R} {k : α → ℕ}
    (hP : ComputableInPolyTime P encIn (encNoncommABPPairDataWith R encR))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subWidthAt (k z)) encIn encUnary := by
  polytime [NoncommABPPairData.subWidthAt]

private theorem subEntryPos_polyTime {R α : Type} [Ring R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool} {P : α → NoncommABPPairData R} {k x i j : α → ℕ}
    (hP : ComputableInPolyTime P encIn (encNoncommABPPairDataWith R encR))
    (hk : ComputableInPolyTime k encIn encUnary) (hx : ComputableInPolyTime x encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subEntryPos (k z) (x z) (i z) (j z)) encIn encR := by
  polytime [NoncommABPPairData.subEntryPos]

private theorem subEntryZero_polyTime {R α : Type} [Ring R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool} {P : α → NoncommABPPairData R} {x i j : α → ℕ}
    (hsub : ComputableInPolyTime (fun q : R × R => q.1 - q.2) (encProd encR encR) encR)
    (hneg : ComputableInPolyTime (fun r : R => -r) encR encR)
    (hP : ComputableInPolyTime P encIn (encNoncommABPPairDataWith R encR))
    (hx : ComputableInPolyTime x encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => (P z).subEntryZero (x z) (i z) (j z)) encIn encR := by
  have hvalA : ComputableInPolyTime
      (fun z => ((((P z).lhsWeights.getD 0 []).getD (x z) []).getD (i z) []).getD (j z) 0)
      encIn encR := by
    polytime
  have hvalB0 : ComputableInPolyTime
      (fun z => ((((P z).rhsWeights.getD 0 []).getD (x z) []).getD 0 []).getD 0 0)
      encIn encR := by
    polytime
  have hvalB : ComputableInPolyTime
      (fun z => ((((P z).rhsWeights.getD 0 []).getD (x z) []).getD 0 []).getD
        (j z - (P z).lhsWidths.getD 1 0) 0)
      encIn encR := by
    polytime
  unfold NoncommABPPairData.subEntryZero
  exact ComputableInPolyTime.ite (by polytime) (hsub.comp (hvalA.prod hvalB0))
    (ComputableInPolyTime.ite_decide (by polytime) hvalA (hneg.comp hvalB))

/-- Polynomial-time computability of `razShpilkaDataEquivOf isZero` for any coefficient encoding
`encR` with polynomial-time subtraction and negation. -/
theorem razShpilkaDataEquivOf_polyTime {R : Type} [Ring R] (encR : R ↪ List Bool)
    {isZero : NoncommABPData R → Bool}
    (his : ComputableInPolyTime isZero (encNoncommABPDataWith R encR) encBool)
    (hsub : ComputableInPolyTime (fun q : R × R => q.1 - q.2) (encProd encR encR) encR)
    (hneg : ComputableInPolyTime (fun x : R => -x) encR encR) :
    ComputableInPolyTime (razShpilkaDataEquivOf isZero)
      (encNoncommABPPairDataWith R encR) encBool := by
  have hsubE : ∀ {α : Type} {encIn : α ↪ List Bool} {P : α → NoncommABPPairData R}
      {k x i j : α → ℕ},
      ComputableInPolyTime P encIn (encNoncommABPPairDataWith R encR) →
      ComputableInPolyTime k encIn encUnary → ComputableInPolyTime x encIn encUnary →
      ComputableInPolyTime i encIn encUnary → ComputableInPolyTime j encIn encUnary →
      ComputableInPolyTime (fun z => (P z).subEntry (k z) (x z) (i z) (j z)) encIn encR :=
    fun hP hk hx hi hj => by
      unfold NoncommABPPairData.subEntry
      exact ComputableInPolyTime.ite (by polytime)
        (subEntryZero_polyTime hsub hneg hP hx hi hj)
        (subEntryPos_polyTime hP hk hx hi hj)
  have hsubW : ComputableInPolyTime
      (fun P : NoncommABPPairData R => P.subDataWidths)
      (encNoncommABPPairDataWith R encR) (encList encUnary) := by
    unfold NoncommABPPairData.subDataWidths
    exact ComputableInPolyTime.mapWithInput (by polytime)
      (subWidthAt_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
  have hsubWts : ComputableInPolyTime
      (fun P : NoncommABPPairData R => P.subDataWeights)
      (encNoncommABPPairDataWith R encR) (encList (encList (encList (encList encR)))) := by
    unfold NoncommABPPairData.subDataWeights
    refine ComputableInPolyTime.mapWithInput (by polytime) <|
      ComputableInPolyTime.mapWithInput (by polytime) <|
        ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp (subWidthAt_polyTime (by polytime) (by polytime))) <|
          ComputableInPolyTime.mapWithInput
            (ComputableInPolyTime.range.comp (subWidthAt_polyTime (by polytime) (by polytime)))
            (hsubE (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
  have hsubData : ComputableInPolyTime (NoncommABPPairData.subData (R := R))
      (encNoncommABPPairDataWith R encR) (encNoncommABPDataWith R encR) :=
    encNoncommABPDataWith_mk_polyTime R encR (by polytime) (by polytime) hsubW hsubWts
  have h1 : ComputableInPolyTime (fun P : NoncommABPPairData R => P.lhs.checkWellFormed)
      (encNoncommABPPairDataWith R encR) encBool :=
    (NoncommABPData.checkWellFormed_polyTime R encR).comp (by
      polytime [NoncommABPPairData.lhs])
  have h2 : ComputableInPolyTime (fun P : NoncommABPPairData R => P.rhs.checkWellFormed)
      (encNoncommABPPairDataWith R encR) encBool :=
    (NoncommABPData.checkWellFormed_polyTime R encR).comp (by
      polytime [NoncommABPPairData.rhs])
  have hfun : (fun P : NoncommABPPairData R =>
      if P.degree == 0 then true else isZero P.subData) =
      fun P => (P.degree == 0) || isZero P.subData :=
    funext fun P => by cases P.degree == 0 <;> simp
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod
      (hfun ▸ ComputableInPolyTime.bool_or.comp ((by
        polytime : ComputableInPolyTime (fun P : NoncommABPPairData R => P.degree == 0)
          (encNoncommABPPairDataWith R encR) encBool).prod (his.comp hsubData))))

/-- Language of well-formed layered non-commutative ABP pairs over `ZMod p` sharing variable count
and homogeneous degree and computing identical polynomials. -/
@[expose] def NoncommABPEquiv (p : ℕ) : Set (NoncommABPPairData (ZMod p)) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial }

/-- Deterministic polynomial-time equivalence checker on `NoncommABPPairData (ZMod p)`. -/
def razShpilkaDataEquiv {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData (ZMod p)) : Bool :=
  razShpilkaDataEquivOf razShpilkaDataIsZero P

/-- Correctness of the serialized layered-ABP equivalence decider `razShpilkaDataEquiv`. -/
theorem razShpilkaDataEquiv_eq_true_iff {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData (ZMod p)) :
    razShpilkaDataEquiv P = true ↔ P ∈ NoncommABPEquiv p :=
  razShpilkaDataEquivOf_eq_true_iff razShpilkaDataIsZero_eq_true_iff P

/-- Polynomial-time computability of `razShpilkaDataEquiv`. -/
theorem razShpilkaDataEquiv_polyTime {p : ℕ} [Fact p.Prime] :
    ComputableInPolyTime (razShpilkaDataEquiv (p := p))
      (encNoncommABPPairData p) encBool :=
  razShpilkaDataEquivOf_polyTime (encZMod p) razShpilkaDataIsZero_polyTime
    (ComputableInPolyTime.of_finite fun q : ZMod p × ZMod p => q.1 - q.2)
    (ComputableInPolyTime.of_finite fun x : ZMod p => -x)

end NoncommABPPair

end Cslib.Circuits.Arithmetic
