/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
public import CslibFrontier.Foundations.Analysis.ODE.DescriptorPerturbation
public import CslibFrontier.Languages.Electrical.NetlistInstability
public import CslibFrontier.Languages.Electrical.NetlistTolerance
public import CslibFrontier.Languages.Electrical.ReactiveOrder
public import CslibFrontier.Languages.Electrical.SparseDecoupling
import Mathlib.Data.List.GetD

/-!
# Certified stability of a circuit for every value of several components

`Cslib.Electrical.Text.NetlistCert.check` certifies a netlist with fixed element values. This module
certifies a parsed netlist `P` with a tolerance declaration `D`
(`Cslib.Electrical.Text.ToleranceDecl`): if `NetlistBoxCert.check cert D P` accepts, then for
**every** admitted `θ` the instance `D.substitute θ P` has an operating point to which every
trajectory with zero input converges exponentially, with the same constants for all `θ`
(`Cslib.Electrical.Text.NetlistBoxCert.exists_stable_of_check`). The operating point may depend on
`θ`. The conclusion for one `θ` is that of `NetlistCert.Guarantee`, parts 1 to 3, with an operating
point that is asserted to exist instead of being computed.

The cost is that of one matrix inequality whose size is the number of differential states plus the
number of varying elements; the corners of the box are not visited.

## The method

One instance, the *centre* (`NetlistBoxCert.centre`, untrusted), is reduced to a state equation by a
structured decoupling, as a fixed netlist is. A resistance, capacitance or inductance that differs
from its value at the centre by `-h` is the centre with an additional input `w = h z` in the
equation of that branch: `z` is the branch current for a resistor, the derivative of the branch
voltage for a capacitor and the derivative of the branch current for an inductor
(`Netlist.mnaWithValues`). The additional inputs are the columns of
`Netlist.valueInputs`, so the reduced system with these inputs is checked by the existing
`Cslib.LinearAlgebra.SparseRealizationCert`. The rest is the certificate
`Cslib.LinearAlgebra.BoxLyapunovCert` for a system with constant, unknown gains: a Lyapunov function
that depends on the element values, see
`CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov`.

`ValueRangeCert.lyap` is a tree of such certificates. A single one is `.leaf c`. A node splits the
range of one varying element, so that a box without a common certificate can be covered by several;
the reduction at the centre is shared.

## Assumptions and limits

* **Constant values.** An element value is unknown but does not change with time.
* **Elements.** A parameter of `D` may set resistors, capacitors and inductors. If it names a source
  or a controlled source, the check fails. A declared name that names no branch sets nothing, as for
  `ToleranceDecl.substitute`.
* **Shared parameters.** If a parameter sets several elements, their values are treated as
  independent. The conclusion still holds, but the check may fail where a check that uses the
  dependence would not.
  `CslibFrontier.Languages.Electrical.NetlistParameterBox` has a certificate for this case.
* **Positive values.** The check requires the lower end of each range to be positive.
* **Rational values.** The instances of a `ToleranceDecl` have rational values.
  `ValueRangeCert.exists_stable_of_check_real` states the same for real values, for the modified
  nodal equations with these values (`Netlist.mnaWithValues`); the statement for netlists is derived
  from it.
* **Empty ranges.** `ValueRangeCert.check` rejects a range with `lo > hi`. A `ToleranceDecl` with
  such a range admits no `θ`; its values are read as the range between the two ends, so an accepted
  certificate then says nothing.
* **Zero input.** Nothing is said about the response to an input.
* A rejection says nothing about the circuit. An unstable instance is shown by an instability
  certificate for it, and then every certificate of the box is rejected
  (`Text.NetlistBoxCert.check_eq_false_of_instability`).

## Main definitions

* `Cslib.Electrical.ValueRange`: an element value in a range.
* `Cslib.Electrical.Netlist.mnaWithValues`: the modified nodal equations with real element values.
* `Cslib.Electrical.Netlist.IsStableWith`: stability of a netlist with given constants.
* `Cslib.Electrical.ValueRangeCert`, `Cslib.Electrical.ValueRangeCert.check`: the certificate for a
  netlist and a list of ranges.
* `Cslib.Electrical.Text.ToleranceDecl.valueRanges`, `Cslib.Electrical.Text.NetlistBoxCert`,
  `Cslib.Electrical.Text.NetlistBoxCert.check`: the certificate for a tolerance declaration.

## Main results

* `Cslib.Electrical.Text.NetlistBoxCert.exists_stable_of_check`: stability of every instance.
* `Cslib.Electrical.Text.NetlistBoxCert.check_eq_false_of_instability`: an unstable instance rules
  out every certificate.
* `Cslib.Electrical.ValueRangeCert.exists_stable_of_check_real`: stability of the modified nodal
  equations with real element values, for all values in the ranges.
* `Cslib.Electrical.ValueRangeCert.exists_loop_of_checkReduction`: what an accepted reduction proves
  about the circuit; also used for the completeness theorem in
  `CslibFrontier.Languages.Electrical.NetlistBoxCompleteness`.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (ParametricLoop)
open Cslib.ForMathlib.DescriptorSystem (IsPerturbation IsStableWith loop)
open Cslib.LinearAlgebra.BoxGain (BoxTree)

namespace Cslib.Electrical

/-- A branch whose element takes a value in a range. -/
structure ValueRange where
  /-- The position of the branch in the netlist. -/
  branch : ℕ
  /-- The least value. -/
  lo : ℚ
  /-- The greatest value. -/
  hi : ℚ
  deriving @[expose] DecidableEq

instance : Inhabited ValueRange := ⟨⟨0, 0, 0⟩⟩

namespace Netlist

variable (c : Netlist) (rs : List ValueRange)

/-- The value of the resistor, capacitor or inductor on branch `b`, and `0` for other elements. -/
@[expose] def value (b : ℕ) : ℚ := (c.branch b).elem.value?.getD 0

/-- The sparse row of the quantity that the value of branch `b` multiplies: the branch voltage for a
capacitor (`C v'`), the branch current for a resistor (`R i`) and an inductor (`L i'`). -/
@[expose] def valueRow (b : ℕ) : List (ℕ × ℚ) :=
  match (c.branch b).elem with
  | .capacitor _ => vSparse c.nodes (c.branch b).pos (c.branch b).neg
  | _ => [(c.nodes + b, 1)]

/-- The sparse rows of the input matrix with one column per range: column `k` enters the equation of
the branch of range `k`. -/
@[expose] def valueInputs : List (List (ℕ × ℚ)) :=
  List.replicate c.nodes [] ++ (List.range c.branches.length).map fun b =>
    if b ∈ rs.map (·.branch) then [((rs.map (·.branch)).idxOf b, 1)] else []

/-- The sparse rows of the quantities that the varying values multiply, one per range. -/
@[expose] def valueOutputs : List (List (ℕ × ℚ)) := rs.map fun r => c.valueRow r.branch

/-- The ranges of the gains: the gain of range `r` is the value of its branch in `c` minus the
varying value, so it lies in `[value - r.hi, value - r.lo]`. -/
@[expose] def gainRanges : List GainRange :=
  rs.map fun r => ⟨(c.branch r.branch).elem.isReactive, c.value r.branch - r.hi,
    c.value r.branch - r.lo⟩

variable {c rs} in
/-- The range of the gain that belongs to range `k`. -/
theorem gainRanges_getD (k : Fin rs.length) : (c.gainRanges rs).getD k default =
    ⟨(c.branch (rs.getD k default).branch).elem.isReactive,
      c.value (rs.getD k default).branch - (rs.getD k default).hi,
      c.value (rs.getD k default).branch - (rs.getD k default).lo⟩ := by
  simp [gainRanges, List.getD_eq_getElem?_getD]

/-- **`c'` is `c` with the values `v b` on the branches `b` of `rs`** and nothing else changed. That
the values lie in the ranges is not part of it. -/
structure VariesTo (c : Netlist) (rs : List ValueRange) (v : ℕ → ℚ) (c' : Netlist) :
    Prop where
  /-- The input ports are the same. -/
  inputs : c'.inputs = c.inputs
  /-- The nodes are the same. -/
  nodes : c'.nodes = c.nodes
  /-- The number of branches is the same. -/
  length : c'.branches.length = c.branches.length
  /-- Only the listed values differ. -/
  branch : ∀ b < c.branches.length, c'.branch b =
    if b ∈ rs.map (·.branch) then { c.branch b with elem := (c.branch b).elem.withValue (v b) }
    else c.branch b

variable {c rs}

/-- The modified nodal equations of `c` without sources, with the inputs `valueInputs`. -/
private noncomputable def valueSystem (c : Netlist) (rs : List ValueRange) :
    DescriptorSystem (Fin c.size) (Fin rs.length) where
  E := realOfSparse c.size c.size c.eSparse
  F := realOfSparse c.size c.size c.fSparse
  G := realOfSparse c.size rs.length (c.valueInputs rs)
  b := 0

/-- Entry `(r, j)` of `E` with the real values `v b` on the branches `b` of `bs`, which are
resistors, capacitors or inductors: in the equation of a listed capacitor `C v' = i` or inductor
`L i' = v`, the value times the branch voltage or the branch current; elsewhere that of `c`. -/
@[expose] noncomputable def eEntryWithValues (c : Netlist) (bs : List ℕ) (v : ℕ → ℝ) (r j : ℕ) :
    ℝ :=
  if c.nodes ≤ r ∧ r - c.nodes ∈ bs ∧ (c.branch (r - c.nodes)).elem.isReactive then
    v (r - c.nodes) * (sparseGet (c.valueRow (r - c.nodes)) j : ℚ)
  else c.eEntry r j

/-- Entry `(r, j)` of `F` with the real values `v b` on the branches `b` of `bs`, which are
resistors, capacitors or inductors: in the equation `0 = v - R i` of a listed resistor, the branch
voltage minus the value times the branch current; elsewhere that of `c`. -/
@[expose] noncomputable def fEntryWithValues (c : Netlist) (bs : List ℕ) (v : ℕ → ℝ) (r j : ℕ) :
    ℝ :=
  if c.nodes ≤ r ∧ r - c.nodes ∈ bs ∧ (c.branch (r - c.nodes)).elem matches .resistor _ then
    (vrow c.nodes (c.branch (r - c.nodes)).pos (c.branch (r - c.nodes)).neg j : ℝ) -
      v (r - c.nodes) * crow c.nodes (r - c.nodes) j
  else c.fEntry r j

/-- **The modified nodal equations with real element values.** The equations `E ż = F z + G u + b`
of `c` (`Netlist.mna`) with the resistance, capacitance or inductance of each branch `b` of `bs`
replaced by the real number `v b`; nothing else changes. Netlists store rational values, so a
circuit with real values is not a netlist. For rational values these are the equations of the
netlist with these values, which is how `Text.NetlistBoxCert.exists_stable_of_check` is derived
from the theorem about them. `Netlist.mnaWithCapacitance` does this for one capacitor. -/
@[expose] noncomputable def mnaWithValues (c : Netlist) (bs : List ℕ) (v : ℕ → ℝ) :
    DescriptorSystem (Fin c.size) (Fin c.inputs) :=
  { c.mna with
    E := Matrix.of fun r j => c.eEntryWithValues bs v r j
    F := Matrix.of fun r j => c.fEntryWithValues bs v r j }

private theorem getD_valueInputs (hn : (rs.map (·.branch)).Nodup) {r k : ℕ} (hr : r < c.size)
    (hk : k < rs.length) : sparseGet ((c.valueInputs rs).getD r []) k =
      if c.nodes ≤ r ∧ (rs.getD k default).branch = r - c.nodes then 1 else 0 := by
  rw [valueInputs]
  by_cases hrn : r < c.nodes
  · rw [List.getD_append _ _ _ _ (by simpa using hrn)]
    simp [List.getD_eq_getElem?_getD, hrn]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hrn)
    have hb : b < c.branches.length := by simp only [size] at hr; omega
    rw [List.getD_append_right _ _ _ _ (by simp)]
    have hkb : (rs.getD k default).branch = (rs.map (·.branch))[k]'(by simpa using hk) := by
      simp [List.getD_eq_getElem?_getD, hk]
    simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some,
      Nat.le_add_right, true_and]
    rw [← List.getD_eq_getElem?_getD, hkb]
    split_ifs with h₁ h₂ h₂
    · rw [sparseGet_cons, sparseGet_nil]
      simp only [← h₂, hn.idxOf_getElem, ↓reduceIte, add_zero]
    · rw [sparseGet_cons, sparseGet_nil, add_zero, ite_eq_right]
      rintro rfl
      exact h₂ (List.getElem_idxOf _)
    · exact absurd (h₂ ▸ List.getElem_mem _) h₁
    · rfl

/-- The entries of `valueRow`. -/
private theorem sparseGet_valueRow (b j : ℕ) : sparseGet (c.valueRow b) j =
    if (c.branch b).elem matches .capacitor _ then vrow c.nodes (c.branch b).pos (c.branch b).neg j
    else crow c.nodes b j := by
  rw [valueRow]
  cases (c.branch b).elem <;> simp [sparseGet_vSparse, sparseGet_cons, crow, eq_comm]

/-- The input and output rows of the varying values, with a gain `g b` for branch `b`: the gain
times the row of the quantity, in the equation of each listed branch. -/
private theorem mul_diagonal_mul_apply (hn : (rs.map (·.branch)).Nodup) (g : ℕ → ℝ)
    (i j : Fin c.size) :
    ((c.valueSystem rs).G * diagonal (fun k : Fin rs.length => g (rs.getD k default).branch) *
        realOfSparse rs.length c.size (c.valueOutputs rs)) i j =
      if c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch) then
        g (i - c.nodes) * (sparseGet (c.valueRow (i - c.nodes)) j : ℚ) else 0 := by
  have hG : ∀ k, (c.valueSystem rs).G i k =
      if c.nodes ≤ i ∧ (rs.getD k default).branch = i - c.nodes then 1 else 0 := fun k => by
    simp only [valueSystem, map_apply, ofSparse_apply, getD_valueInputs hn i.is_lt k.is_lt]
    split_ifs <;> simp
  simp only [Matrix.mul_apply (M := _ * _), mul_diagonal, hG]
  split_ifs with h
  · obtain ⟨hi, hm⟩ := h
    obtain ⟨k₀, hk₀, he⟩ := List.getElem_of_mem hm
    have hk₀' : k₀ < rs.length := by simpa using hk₀
    have hb : ∀ k : Fin rs.length, (rs.getD k default).branch = (rs.map (·.branch))[(k : ℕ)]'(by
        simp) := fun k => by simp [List.getD_eq_getElem?_getD]
    rw [Finset.sum_eq_single_of_mem ⟨k₀, hk₀'⟩ (Finset.mem_univ _) fun k _ hne => by
      rw [ite_eq_right, zero_mul, zero_mul]
      rintro ⟨-, h⟩
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hn).1 (((hb k).symm.trans h).trans he.symm)))]
    have hbk : (rs.getD k₀ default).branch = i - c.nodes := (hb ⟨k₀, hk₀'⟩).trans he
    simp only [hi, hbk, and_self, ↓reduceIte, one_mul]
    congr 2
    rw [← hbk, valueOutputs, realOfSparse, map_apply, ofSparse_apply]
    simp [List.getD_eq_getElem?_getD, hk₀']
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right, zero_mul, zero_mul]
    rintro ⟨hi, hk⟩
    exact h ⟨hi, hk ▸ List.mem_map.2 ⟨_, by simp [List.getD_eq_getElem?_getD], rfl⟩⟩

/-- **Real values are gains around the centre.** The modified nodal equations with the real values
`v` are those of `c` with the gain `value - v` closed around each listed branch. -/
private theorem isPerturbation_mnaWithValues (hn : (rs.map (·.branch)).Nodup)
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome) (v : ℕ → ℝ) :
    IsPerturbation (c.valueSystem rs) (realOfSparse rs.length c.size (c.valueOutputs rs))
      (fun k => (c.branch (rs.getD k default).branch).elem.isReactive)
      (fun k => (c.value (rs.getD k default).branch : ℝ) - v (rs.getD k default).branch)
      (c.mnaWithValues (rs.map (·.branch)) v) := by
  constructor
  · ext i j
    rw [Matrix.sub_apply, mul_diagonal_mul_apply hn fun b =>
      if (c.branch b).elem.isReactive then (c.value b : ℝ) - v b else 0]
    simp only [mnaWithValues, of_apply, eEntryWithValues, valueSystem, map_apply, ofSparse_apply,
      sparseGet_eSparse i.is_lt]
    by_cases hi : c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch)
    · have hv := hrs _ hi.2
      simp only [hi, true_and, ↓reduceIte, sparseGet_valueRow, eEntry, value, not_lt.2 hi.1]
      cases h : (c.branch (i - c.nodes)).elem <;>
        simp_all [Element.stamp, Element.isReactive, Element.value?] <;> ring
    · rw [ite_eq_right fun h => hi ⟨h.1, h.2.1⟩, ite_eq_right hi, sub_zero]
  · ext i j
    have hF := (congrFun (congrFun (mna_F_eq (c := c)) i) j).symm.trans (F_apply i j)
    rw [Matrix.add_apply, mul_diagonal_mul_apply hn fun b =>
      if (c.branch b).elem.isReactive then 0 else (c.value b : ℝ) - v b,
      show (c.valueSystem rs).F i j = _ from hF]
    simp only [mnaWithValues, of_apply, fEntryWithValues]
    by_cases hi : c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch)
    · have hv := hrs _ hi.2
      simp only [hi, true_and, ↓reduceIte, sparseGet_valueRow, fEntry, value, not_lt.2 hi.1]
      cases h : (c.branch (i - c.nodes)).elem <;>
        simp_all [Element.stamp, Element.isReactive, Element.value?]
      ring
    · rw [ite_eq_right fun h => hi ⟨h.1, h.2.1⟩, ite_eq_right hi, add_zero]

/-- The equations with real values depend only on the values of the listed branches. -/
theorem mnaWithValues_congr {bs : List ℕ} {v w : ℕ → ℝ} (h : ∀ b ∈ bs, v b = w b) :
    c.mnaWithValues bs v = c.mnaWithValues bs w := by
  have hE : c.eEntryWithValues bs v = c.eEntryWithValues bs w := by
    funext r j
    simp only [eEntryWithValues]
    split_ifs with hc
    · rw [h _ hc.2.1]
    · rfl
  have hF : c.fEntryWithValues bs v = c.fEntryWithValues bs w := by
    funext r j
    simp only [fEntryWithValues]
    split_ifs with hc
    · rw [h _ hc.2.1]
    · rfl
  rw [mnaWithValues, mnaWithValues, hE, hF]

/-- With its own values, the equations with real values are those of the netlist. -/
theorem mnaWithValues_value (bs : List ℕ) :
    c.mnaWithValues bs (fun b => c.value b) = c.mna := by
  have hE : (c.mnaWithValues bs fun b => c.value b).E = c.mna.E := by
    ext i j
    rw [E_apply]
    simp only [mnaWithValues, of_apply, eEntryWithValues]
    split_ifs with h
    · obtain ⟨hi, hm, hr⟩ := h
      simp only [sparseGet_valueRow, eEntry, value, not_lt.2 hi, ↓reduceIte]
      cases h : (c.branch (i - c.nodes)).elem <;>
        simp_all [Element.stamp, Element.isReactive, Element.value?]
    · rfl
  have hF : (c.mnaWithValues bs fun b => c.value b).F = c.mna.F := by
    ext i j
    rw [F_apply]
    simp only [mnaWithValues, of_apply, fEntryWithValues]
    split_ifs with h
    · obtain ⟨hi, hm, hr⟩ := h
      simp only [fEntry, value, not_lt.2 hi, ↓reduceIte]
      cases h : (c.branch (i - c.nodes)).elem <;>
        simp_all [Element.stamp, Element.value?, sub_eq_add_neg]
    · rfl
  exact congrArg₂ (fun E F => { c.mna with E, F }) hE hF

/-- The differential states do not depend on the values: if none of the values is `0`, `E` has the
same kernel. -/
theorem mnaWithValues_E_mulVec_eq_zero {bs : List ℕ} {v w : ℕ → ℝ} (hv : ∀ b ∈ bs, v b ≠ 0)
    {ζ : Fin c.size → ℝ} (h : (c.mnaWithValues bs v).E *ᵥ ζ = 0) :
    (c.mnaWithValues bs w).E *ᵥ ζ = 0 := by
  ext i
  have hi := congrFun h i
  simp only [mnaWithValues, mulVec, dotProduct, of_apply, eEntryWithValues, Pi.zero_apply] at hi ⊢
  split_ifs at hi ⊢ with hc
  · simp only [mul_assoc, ← Finset.mul_sum] at hi ⊢
    rw [(mul_eq_zero.1 hi).resolve_left (hv _ hc.2.1), mul_zero]
  · exact hi

/-- The equation of a capacitor or an inductor is its value times the row of its quantity. -/
private theorem valueSystem_E_apply {b : ℕ} (hb : b < c.branches.length)
    (hr : (c.branch b).elem.isReactive = true) (j : Fin c.size) :
    (c.valueSystem rs).E ⟨c.nodes + b, by simp only [size]; omega⟩ j =
      c.value b * (sparseGet (c.valueRow b) j : ℚ) := by
  simp only [valueSystem, map_apply, ofSparse_apply]
  rw [sparseGet_eSparse (by simp only [size]; omega), sparseGet_valueRow, eEntry, value]
  cases h : (c.branch b).elem <;> simp_all [Element.stamp, Element.isReactive, Element.value?]

/-- The resistors, capacitors and inductors of a well-formed netlist have positive values. -/
theorem value_pos (hc : c.check = true) {b : ℕ} (hb : b < c.branches.length)
    (hv : (c.branch b).elem.value?.isSome) : 0 < c.value b := by
  have hel := List.all_eq_true.1 hc (c.branch b) (by simp [branch, List.getD_eq_getElem?_getD, hb])
  rw [value]
  cases h : (c.branch b).elem <;> simp_all [Element.check, Element.value?]

/-- **The quantities of the varying capacitors and inductors are differential coordinates**: they do
not depend on the algebraic ones, for any decoupling. -/
private theorem valueOutputs_mul_Q₂ {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
    [DecidableEq ρ] (D : (c.valueSystem rs).IndexOneDecoupling κ ρ) (hc : c.check = true)
    (k : Fin rs.length) (hb : (rs.getD k default).branch < c.branches.length)
    (hr : (c.branch (rs.getD k default).branch).elem.isReactive = true) :
    (realOfSparse rs.length c.size (c.valueOutputs rs) * D.Q₂) k = 0 := by
  set b := (rs.getD k default).branch with hb'
  have hv : (c.value b : ℝ) ≠ 0 := by
    refine Rat.cast_ne_zero.2 (value_pos hc hb ?_).ne'
    cases h : (c.branch b).elem <;> simp_all [Element.isReactive, Element.value?]
  have hE : (c.valueSystem rs).E * D.Q₂ = 0 := by
    rw [D.E_eq_mul_Q₁_mul_Q₁', Matrix.mul_assoc, D.Q₁'_Q₂, Matrix.mul_zero]
  have hH : ∀ j, (c.valueSystem rs).E ⟨c.nodes + b, by simp only [size]; omega⟩ j =
      c.value b * realOfSparse rs.length c.size (c.valueOutputs rs) k j := fun j => by
    rw [valueSystem_E_apply hb hr, realOfSparse, map_apply, ofSparse_apply, valueOutputs]
    simp [List.getD_eq_getElem?_getD, hb']
  ext l
  have := congrFun (congrFun hE ⟨c.nodes + b, by simp only [size]; omega⟩) l
  simp only [Matrix.mul_apply, hH, mul_assoc, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left hv

/-- The entries of the equations of an instance are those with the real values. -/
theorem VariesTo.entries {v : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs v c')
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome) {r : ℕ} (hr : r < c.size) :
    (∀ j, (c'.eEntry r j : ℝ) = c.eEntryWithValues (rs.map (·.branch)) (fun b => v b) r j) ∧
      (∀ j < c.size, (c'.fEntry r j : ℝ) =
        c.fEntryWithValues (rs.map (·.branch)) (fun b => v b) r j) ∧
      (∀ q, c'.gEntry r q = c.gEntry r q) ∧ c'.bEntry r = c.bEntry r := by
  simp only [size] at hr
  by_cases hi : r < c.nodes
  · refine ⟨fun j => ?_, fun j hj => ?_, fun q => ?_, ?_⟩
    · simp [eEntry, eEntryWithValues, h.nodes, hi, not_le.2 hi]
    · simp only [fEntry, fEntryWithValues, h.nodes, hi, not_le.2 hi, false_and, ↓reduceIte]
      simp only [size] at hj
      split_ifs with hjn
      · rw [h.branch _ (by omega)]
        split_ifs <;> rfl
      · rfl
    · simp [gEntry, h.nodes, hi]
    · simp [bEntry, h.nodes, hi]
  have hb := h.branch (r - c.nodes) (by omega)
  by_cases hm : r - c.nodes ∈ rs.map (·.branch)
  · have hv := hrs _ hm
    rw [ite_eq_left hm] at hb
    simp only [eEntry, fEntry, gEntry, bEntry, eEntryWithValues, fEntryWithValues, h.nodes, hi, hb,
      hm, not_lt.1 hi, true_and, ↓reduceIte, sparseGet_valueRow]
    cases he : (c.branch (r - c.nodes)).elem <;>
      simp_all [Element.withValue, Element.stamp, Element.isReactive, Element.value?,
        sub_eq_add_neg]
  · rw [ite_eq_right hm] at hb
    simp only [eEntry, fEntry, gEntry, bEntry, eEntryWithValues, fEntryWithValues, h.nodes, hi, hb,
      hm, false_and, and_false, ↓reduceIte, implies_true, and_self]

/-- The entries of the equations with real values do not depend on the rational values that they
replace. -/
theorem VariesTo.entriesWithValues {w : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs w c')
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome) (v : ℕ → ℝ) {r : ℕ}
    (hr : r < c.size) :
    (∀ j, c'.eEntryWithValues (rs.map (·.branch)) v r j =
        c.eEntryWithValues (rs.map (·.branch)) v r j) ∧
      ∀ j < c.size, c'.fEntryWithValues (rs.map (·.branch)) v r j =
        c.fEntryWithValues (rs.map (·.branch)) v r j := by
  obtain ⟨hE, hF, -⟩ := h.entries hrs hr
  by_cases hl : c.nodes ≤ r ∧ r - c.nodes ∈ rs.map (·.branch)
  · have hv := hrs _ hl.2
    have hb := h.branch (r - c.nodes) (by simp only [size] at hr; omega)
    rw [ite_eq_left hl.2] at hb
    clear hE hF
    simp only [eEntryWithValues, fEntryWithValues, eEntry, fEntry, valueRow, h.nodes, hb, hl,
      true_and, not_lt.2 hl.1, ↓reduceIte]
    cases he : (c.branch (r - c.nodes)).elem <;>
      simp_all [Element.withValue, Element.value?, Element.stamp, Element.isReactive]
  · simp only [eEntryWithValues, fEntryWithValues, h.nodes, ← and_assoc, hl, false_and,
      ↓reduceIte] at hE hF ⊢
    exact ⟨hE, hF⟩

/-- A system with the entries of `mnaWithValues` has its properties, if its dimensions are equal to
those of `c`, but not definitionally so. -/
theorem mnaWithValues_transport {bs : List ℕ} {v : ℕ → ℝ}
    (motive : ∀ N q, DescriptorSystem (Fin N) (Fin q) → Prop) {N q : ℕ}
    {T : DescriptorSystem (Fin N) (Fin q)}
    (hN : N = c.size) (hq : q = c.inputs) (hE : ∀ r j, T.E r j = c.eEntryWithValues bs v r j)
    (hF : ∀ r j, T.F r j = c.fEntryWithValues bs v r j) (hG : ∀ r j, T.G r j = c.gEntry r j)
    (hb : ∀ r, T.b r = c.bEntry r) :
    motive N q T ↔ motive _ _ (c.mnaWithValues bs v) := by
  subst hN hq
  obtain ⟨E, F, G, b⟩ := T
  obtain rfl : E = _ := Matrix.ext hE
  obtain rfl : F = _ := Matrix.ext hF
  obtain rfl : G = c.mna.G := Matrix.ext fun r j => (hG r j).trans (G_apply r j).symm
  obtain rfl : b = c.mna.b := funext fun r => (hb r).trans (b_apply r).symm
  rfl

/-- A netlist that varies from a well-formed one in positive values is well formed. -/
theorem VariesTo.check {v : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs v c')
    (hc : c.check = true) (hv : ∀ b ∈ rs.map (·.branch), 0 < v b) : c'.check = true := by
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  intro br hbr
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbr
  have hb' : b < c.branches.length := h.length ▸ hb
  have hbr' : c'.branches[b] = c'.branch b := by
    rw [Netlist.branch, List.getD_eq_getElem _ _ hb]
  have h₀ := hc _ (List.getElem_mem hb')
  have hbc : c.branches[b] = c.branch b := by rw [Netlist.branch,
    List.getD_eq_getElem _ _ hb']
  rw [hbc] at h₀
  rw [hbr', h.branch b hb', h.nodes, h.inputs]
  split_ifs with hm
  · have hv0 := hv b hm
    generalize c.branch b = br at h₀ ⊢
    obtain ⟨p, q, e⟩ := br
    cases e <;> simp_all [Element.withValue, Element.check]
  · exact h₀

/-- **Stability of a circuit with given constants.** There is a vector `z₀` of node potentials and
branch currents such that

1. `z₀` is a constant trajectory with zero input (an operating point);
2. every differential state `x₀`, relative to `z₀` and read by the rows of `Q`, starts a trajectory
   on `[0, ∞)` with zero input;
3. every trajectory on `[0, ∞)` with zero input satisfies
   `‖(φ t, i t) - z₀‖ ≤ M exp (-α t) ‖(φ 0, i 0) - z₀‖` in the Euclidean norm. -/
@[expose] def IsStableWith (c : Netlist) {k : ℕ} (Q : Matrix (Fin k) (Fin c.size) ℝ) (M α : ℝ) :
    Prop :=
  ∃ z₀ : Fin c.size → ℝ,
    c.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j)) (fun _ b => z₀ (Fin.natAdd _ b)) (Ici 0) ∧
    (∀ x₀ : Fin k → ℝ, ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Q *ᵥ (Fin.append (φ 0) (i 0) - z₀) = x₀) ∧
    ∀ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
      ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
        M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖

/-- A greater `M` and a lesser rate are constants too. -/
theorem IsStableWith.mono {c : Netlist} {k : ℕ} {Q : Matrix (Fin k) (Fin c.size) ℝ}
    {M M' α α' : ℝ} (h : c.IsStableWith Q M α) (hM : M ≤ M') (hα : α' ≤ α) :
    c.IsStableWith Q M' α' := by
  obtain ⟨z₀, h₁, h₂, h₃⟩ := h
  exact ⟨z₀, h₁, h₂, fun φ i hφ => Cslib.ForMathlib.le_mul_exp_mul_of_le
    (f := fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖) (norm_nonneg _) (h₃ φ i hφ) hM hα⟩

end Netlist

/-- The rows of `m` rows of `n` entries of the matrix with sparse rows `X`. -/
@[expose] def denseRows (m n : ℕ) (X : List (List (ℕ × ℚ))) : List (List ℚ) :=
  rowsOf m n fun i j => sparseGet (X.getD i []) j

private theorem ofLists_denseRows (m n : ℕ) (X : List (List (ℕ × ℚ))) :
    ofLists m n (denseRows m n X) = ofSparse m n X := by
  ext i j
  simp [denseRows, rowsOf, ofLists_apply, ofList_apply, ofSparse_apply,
    List.getD_eq_getElem?_getD]

/-- **A certificate for the values of a netlist in ranges**, untrusted: a reduction of the netlist
itself, the centre, and certificates for the reduced system. -/
structure ValueRangeCert where
  /-- The structured decoupling of the modified nodal equations of the centre. -/
  dec : SparseDecouplingCert
  /-- The input data of the realization for the inputs `Netlist.valueInputs`. -/
  real : SparseRealizationCert
  /-- The certificates for the reduced system, on a subdivision of the box of gains; `.leaf c` for a
  single one. Coordinate `k` is the gain of range `k`. -/
  lyap : BoxTree BoxLyapunovCert

namespace ValueRangeCert

variable (cert : ValueRangeCert) (c : Netlist) (rs : List ValueRange)

/-- The reduced system `ẋ = A x + B w`, `v = C x + D w` of the centre, from the inputs of the
varying branches to the quantities that the values multiply. -/
@[expose] def system : RatLTI cert.dec.k rs.length rs.length where
  A := cert.dec.A
  B := denseRows cert.dec.k rs.length cert.real.B
  C := denseRows rs.length cert.dec.k
    (SparseRealizationCert.outputRows cert.dec (c.valueOutputs rs))
  D := denseRows rs.length rs.length (cert.real.feedthroughRows cert.dec (c.valueOutputs rs))

/-- The part of the check that does not involve `lyap`: the centre is well formed, the ranges are on
distinct branches with a resistor, capacitor or inductor and are nonempty with positive lower
ends, and the decoupling and the realization are accepted. -/
@[expose] def checkReduction : Bool :=
  c.check && decide (rs.map (·.branch)).Nodup &&
    (rs.all fun r => decide (r.branch < c.branches.length) &&
      (c.branch r.branch).elem.value?.isSome && decide (0 < r.lo) && decide (r.lo ≤ r.hi)) &&
    cert.dec.check c.size c.eSparse c.fSparse &&
    cert.real.check cert.dec c.size c.eSparse c.fSparse (c.valueInputs rs)

/-- The part of the check that involves `lyap`: every leaf certificate is accepted for the reduced
system on its part of the box of gains. -/
@[expose] def checkLyap : Bool :=
  cert.lyap.check
    (fun d a b => d.check (cert.system c rs) (BoxLyapunovCert.boxRanges
      (fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate) a b))
    (fun k => ((c.gainRanges rs).getD k default).lo) fun k => ((c.gainRanges rs).getD k default).hi

/-- **The checker**: the reduction is accepted, and every leaf certificate is accepted for the
reduced system on its part of the box of gains. -/
@[expose] def check : Bool :=
  cert.checkReduction c rs && cert.checkLyap c rs

variable {cert c rs}

/-- **An accepted reduction is the reduced loop of the circuit.** There are an index-one decoupling
`D` of the equations of the centre with one input per range, with the differential coordinates of
the certificate, and outputs `H`, such that the reduced system of the certificate is the loop of
`D` and `H`, its rate channels have no feedthrough, and the modified nodal equations with any real
values `v` are the equations of the centre with the gains `value - v`. -/
theorem exists_loop_of_checkReduction (h : cert.checkReduction c rs = true) :
    ∃ (S : DescriptorSystem (Fin c.size) (Fin rs.length))
      (D : S.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r))
      (H : Matrix (Fin rs.length) (Fin c.size) ℝ),
      let rate := fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate
      D.Q₁' = realOfSparse cert.dec.k c.size cert.dec.Uᵢ ∧
        loop D H rate = { (cert.system c rs).toSystem with rate } ∧
        (∀ k, rate k = true → (loop D H rate).D k = 0) ∧
        ∀ v : ℕ → ℝ, IsPerturbation S H rate
          (fun k => (c.value (rs.getD k default).branch : ℝ) - v (rs.getD k default).branch)
          (c.mnaWithValues (rs.map (·.branch)) v) := by
  simp only [checkReduction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hn⟩, hrs⟩, hd⟩, he⟩ := h
  set rate := fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate
  set S₀ := c.valueSystem rs
  set H := realOfSparse rs.length c.size (c.valueOutputs rs)
  set D := SparseDecouplingCert.toDecoupling (S := S₀) (N := c.size) rfl rfl hd
  refine ⟨S₀, D, H, SparseDecouplingCert.Q₁'_toDecoupling (S := S₀) rfl rfl hd, ?_, fun k hk => ?_,
    fun v => ?_⟩
  · rw [loop, SparseRealizationCert.realization_toDecoupling (S := S₀) rfl rfl rfl hd he
      rs.length (c.valueOutputs rs)]
    simp only [RatLTI.toSystem, system, ofLists_denseRows]
  · have hr : rs.getD k default ∈ rs := by simp [List.getD_eq_getElem?_getD]
    simp only [rate, Netlist.gainRanges_getD] at hk
    have h0 := Netlist.valueOutputs_mul_Q₂ D hc k (hrs _ hr).1.1.1 hk
    rw [show (loop D H rate).D = -(H * D.Q₂ * D.P₂ * S₀.G) from rfl, Matrix.mul_assoc _ D.P₂]
    ext j
    simp only [Matrix.neg_apply, Matrix.mul_apply (M := H * D.Q₂), show (H * D.Q₂) k = 0 from h0,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero]
  · simp only [rate, Netlist.gainRanges_getD]
    refine Netlist.isPerturbation_mnaWithValues hn (fun b hb => ?_) v
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact (hrs r hr).1.1.2

/-- **Stability for all real values in the ranges.** If the check accepts, there are `M` and `α > 0`
such that for all real element values `v b` in the ranges the modified nodal equations of `c` with
these values (`Netlist.mnaWithValues`) are stable with the constants `M` and `α`
(`IsStableWith`): they have an equilibrium `z₀`; every differential state, relative to `z₀` and read
by the first `cert.dec.k` rows of `cert.dec.Uᵢ`, starts a solution with zero input; and every such
solution satisfies `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖`, in the Euclidean norm of all node
potentials and branch currents. -/
theorem exists_stable_of_check_real (h : cert.check c rs = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) →
      IsStableWith (c.mnaWithValues (rs.map (·.branch)) v)
        (realOfSparse cert.dec.k c.size cert.dec.Uᵢ) M α := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨h, hl⟩ := h
  obtain ⟨S₀, D, H, hQ, hloop, hD, hT⟩ := exists_loop_of_checkReduction h
  -- one pair of constants for the box
  obtain ⟨M, α, hα, hstab⟩ := BoxGain.BoxTree.exists_uniform
    (Q := fun M α x => ∀ T : DescriptorSystem (Fin c.size) (Fin c.inputs),
      IsPerturbation S₀ H _ (fun k => x k) T → IsStableWith T D.Q₁' M α)
    (fun hM hβ hQ T hT => by
      obtain ⟨z₀, h₁, h₂, h₃⟩ := hQ T hT
      exact ⟨z₀, h₁, h₂, fun z hz => Cslib.ForMathlib.le_mul_exp_mul_of_le
        (f := fun t => ‖WithLp.toLp 2 (z t - z₀)‖) (norm_nonneg _) (h₃ z hz) hM hβ⟩)
    (fun d a b hd' => by
      have hly := d.isLyapunov_of_check hd'
      rw [RatLTI.parametricLoop_boxRanges, ← hloop] at hly
      simp only [BoxLyapunovCert.boxRanges_getD] at hly
      obtain ⟨M, α, hα, hstab⟩ := Cslib.ForMathlib.DescriptorSystem.exists_stable_of_isLyapunov
        (q := Fin c.inputs) hly hD
      exact ⟨M, α, hα, fun x hx T hT => hstab _ ⟨fun k => (hx k).1, fun k => (hx k).2⟩ T hT⟩)
    cert.lyap hl
  refine ⟨M, α, hα, fun v hv => hQ ▸ hstab (fun i => if i < rs.length then
    (c.value (rs.getD i default).branch : ℝ) - v (rs.getD i default).branch else 0) (fun i => ?_) _
    (by simpa only [Fin.is_lt, ↓reduceIte] using hT v)⟩
  by_cases hi : i < rs.length
  · have h₁ := hv (rs.getD i default) (by simp [List.getD_eq_getElem?_getD, hi])
    simp only [hi, ↓reduceIte, Netlist.gainRanges_getD ⟨i, hi⟩]
    push_cast
    exact ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  · have : (c.gainRanges rs).getD i default = default := by
      simp [Netlist.gainRanges, List.getD_eq_getElem?_getD, not_lt.1 hi]
    simp only [hi, ↓reduceIte, this]
    simp [default]

/-- **Stability for all values in the ranges.** If the check accepts, there are `M` and `α > 0` such
that every netlist `c'` that varies from `c` with values in the ranges is stable with these
constants, with the differential state read by the first `cert.dec.k` rows of `cert.dec.Uᵢ`. -/
private theorem exists_stable_of_check (h : cert.check c rs = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ v c', c.VariesTo rs v c' →
      (∀ r ∈ rs, r.lo ≤ v r.branch ∧ v r.branch ≤ r.hi) →
        c'.IsStableWith (realOfSparse cert.dec.k c'.size cert.dec.Uᵢ) M α := by
  obtain ⟨M, α, hα, hstab⟩ := exists_stable_of_check_real h
  rw [check, checkReduction] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc, hn⟩, hrs⟩, -⟩, -⟩, -⟩ := h
  refine ⟨M, α, hα, fun v c' hv hmem => ?_⟩
  have hrs' : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome ∧ 0 < v b := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    obtain ⟨⟨⟨-, h₂⟩, h₃⟩, -⟩ := hrs r hr
    exact ⟨h₂, h₃.trans_le (hmem r hr).1⟩
  have hc' := hv.check hc fun b hb => (hrs' b hb).2
  have hN : c'.size = c.size := by simp only [Netlist.size, hv.nodes, hv.length]
  have hent := fun r : Fin c'.size =>
    hv.entries (fun b hb => (hrs' b hb).1) (r.is_lt.trans_eq hN)
  -- the instance has the size of the centre, but not definitionally
  obtain ⟨z₀, hz₀, hex, hdec⟩ := (Netlist.mnaWithValues_transport
    (fun N _ T => IsStableWith T (realOfSparse cert.dec.k N cert.dec.Uᵢ) M α) hN hv.inputs
    (fun r j => (Netlist.E_apply r j).trans ((hent r).1 j))
    (fun r j => (Netlist.F_apply r j).trans ((hent r).2.1 j (j.is_lt.trans_eq hN)))
    (fun r j => (Netlist.G_apply r j).trans (by rw [(hent r).2.2.1 j]))
    fun r => (Netlist.b_apply r).trans (by rw [(hent r).2.2.2])).2
    (hstab (fun b => v b) fun r hr => by exact_mod_cast hmem r hr)
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  refine ⟨z₀, (Netlist.isTrajectoryOn_iff hc' hs).2
    (by simpa only [Fin.append_castAdd_natAdd] using hz₀.isSolutionOn (Ici 0)), fun x₀ => ?_,
    fun φ i h t ht => hdec _ ((Netlist.isTrajectoryOn_iff hc' hs).1 h) t ht⟩
  obtain ⟨z, hz, h0⟩ := hex x₀
  exact ⟨fun t j => z t (Fin.castAdd _ j), fun t b => z t (Fin.natAdd _ b),
    (Netlist.isTrajectoryOn_iff hc' hs).2 (by simpa only [Fin.append_castAdd_natAdd] using hz),
    by simpa only [Fin.append_castAdd_natAdd] using h0⟩

end ValueRangeCert

namespace Text

namespace ToleranceDecl

variable (D : ToleranceDecl) (P : ParsedNetlist)

/-- The lower end of the range of parameter `i`, and `0` if there is none. -/
@[expose] def lowerEnd (i : ℕ) : ℚ := (D.map (·.lo)).getD i 0

/-- The upper end of the range of parameter `i`, and `0` if there is none. -/
@[expose] def upperEnd (i : ℕ) : ℚ := (D.map (·.hi)).getD i 0

/-- The ranges of the branches of `P` that `D` sets: for coefficient `k` and range `[lo, hi]`, the
values between `k lo` and `k hi`. -/
@[expose] def valueRanges : List ValueRange :=
  (List.range P.netlist.branches.length).filterMap fun b =>
    match P.branchNames[b]?.bind (D.valueOf (D.map (·.lo))),
        P.branchNames[b]?.bind (D.valueOf (D.map (·.hi))) with
    | some x, some y => some ⟨b, min x y, max x y⟩
    | _, _ => none

variable {D P}

private theorem valueOf_map (f : Tolerance → ℚ) (n : List Char) : D.valueOf (D.map f) n =
    (D.setterOf n).map fun s => s.coeff * (D.map f).getD s.index 0 := by
  rw [valueOf_eq_bind_setterOf]
  cases h : D.setterOf n with
  | none => rfl
  | some s => simp [List.getD_eq_getElem?_getD, lt_length_of_setterOf h]

/-- The branches of an instance. -/
theorem branch_substitute (θ : List ℚ) {b : ℕ} (hb : b < P.netlist.branches.length) :
    (D.substitute θ P).netlist.branch b = (P.branchNames[b]?.bind (D.valueOf θ)).elim
      (P.netlist.branch b) fun v =>
        { P.netlist.branch b with elem := (P.netlist.branch b).elem.withValue v } := by
  simp [Netlist.branch, substitute, List.getD_eq_getElem?_getD, hb]

/-- The ranges of a declaration, by the parameters that set the branches. -/
theorem valueRanges_eq (D : ToleranceDecl) (P : ParsedNetlist) :
    D.valueRanges P = (List.range P.netlist.branches.length).filterMap fun b =>
      (P.branchNames[b]?.bind D.setterOf).map fun s =>
        ⟨b, min (s.coeff * D.lowerEnd s.index) (s.coeff * D.upperEnd s.index),
          max (s.coeff * D.lowerEnd s.index) (s.coeff * D.upperEnd s.index)⟩ := by
  have hmap : ∀ (f : Tolerance → ℚ) (b : ℕ), P.branchNames[b]?.bind (D.valueOf (D.map f)) =
      (P.branchNames[b]?.bind D.setterOf).map fun s => s.coeff * (D.map f).getD s.index 0 := by
    intro f b
    simp only [funext (valueOf_map (D := D) f), Option.map_bind, Function.comp_def]
  simp only [valueRanges, hmap]
  congr 1
  funext b
  cases P.branchNames[b]?.bind D.setterOf <;> rfl

/-- The ranges of a declaration: one for each branch with a declared name, between the values at the
two ends of the range of the parameter that sets it. -/
theorem mem_valueRanges {r : ValueRange} : r ∈ D.valueRanges P ↔
    r.branch < P.netlist.branches.length ∧
      ∃ s, P.branchNames[r.branch]?.bind D.setterOf = some s ∧
        r.lo = min (s.coeff * D.lowerEnd s.index) (s.coeff * D.upperEnd s.index) ∧
        r.hi = max (s.coeff * D.lowerEnd s.index) (s.coeff * D.upperEnd s.index) := by
  simp only [valueRanges_eq, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, s, hs, rfl⟩
    exact ⟨hb, s, hs, rfl, rfl⟩
  · rintro ⟨hb, s, hs, h₁, h₂⟩
    exact ⟨r.branch, hb, s, hs, by rw [← h₁, ← h₂]⟩

/-- The ranges of a declaration belong to different branches. -/
theorem nodup_valueRanges : ((D.valueRanges P).map (·.branch)).Nodup := by
  rw [List.Nodup, List.pairwise_map, valueRanges, List.pairwise_filterMap]
  refine List.nodup_range.imp fun hne r hr r' hr' => ?_
  split at hr <;> split at hr' <;> cases hr <;> cases hr'
  exact hne

/-- A branch without a range is set by no parameter. -/
theorem bind_setterOf_eq_none {b : ℕ} (hb : b < P.netlist.branches.length)
    (hm : b ∉ (D.valueRanges P).map (·.branch)) : P.branchNames[b]?.bind D.setterOf = none := by
  by_contra h
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
  exact hm (List.mem_map.2 ⟨⟨b, _, _⟩, mem_valueRanges.2 ⟨hb, s, hs, rfl, rfl⟩, rfl⟩)

/-- The value that the parameters give to a branch. -/
theorem bind_valueOf (θ : List ℚ) (b : ℕ) : P.branchNames[b]?.bind (D.valueOf θ) =
    (P.branchNames[b]?.bind D.setterOf).bind fun s => θ[s.index]?.map (s.coeff * ·) := by
  simp only [funext (valueOf_eq_bind_setterOf D θ), Option.bind_assoc]

/-- The values `θ` are admitted if there is one per parameter, between the ends of its range. -/
theorem admits_iff_forall_getD {θ : List ℚ} : D.Admits θ ↔ D.length = θ.length ∧
    ∀ i < D.length, D.lowerEnd i ≤ θ.getD i 0 ∧ θ.getD i 0 ≤ D.upperEnd i := by
  rw [Admits, List.forall₂_iff_get]
  refine and_congr_right fun hl => forall_congr' fun i => forall_congr' fun hi => ?_
  simp [lowerEnd, upperEnd, List.getD_eq_getElem?_getD, hi, hl ▸ hi]

/-- Two instances of a declaration vary from each other in the declared branches, with values in the
ranges if the second one is admitted. -/
private theorem variesTo_substitute (θ₀ : List ℚ) {θ : List ℚ} (hθ : D.Admits θ) :
    (D.substitute θ₀ P).netlist.VariesTo (D.valueRanges P)
        (fun b => (P.branchNames[b]?.bind (D.valueOf θ)).getD 0) (D.substitute θ P).netlist ∧
      ∀ r ∈ D.valueRanges P, r.lo ≤ (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD 0 ∧
        (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD 0 ≤ r.hi := by
  have hlen : ∀ θ, (D.substitute θ P).netlist.branches.length = P.netlist.branches.length :=
    fun θ => (substitute_probes D θ P).2.2.2.2.2
  refine ⟨⟨rfl, rfl, by rw [hlen, hlen], fun b hb => ?_⟩, fun r hr => ?_⟩
  · rw [hlen] at hb
    rw [branch_substitute θ hb, branch_substitute θ₀ hb, bind_valueOf, bind_valueOf]
    split_ifs with hm
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, s, hs, -⟩ := mem_valueRanges.1 hr
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
      have hx := List.getElem?_eq_getElem
        ((admits_iff_forall_getD.1 hθ).1 ▸ lt_length_of_setterOf hn : s.index < θ.length)
      simp only [hs, Option.bind_some, hx, Option.map_some, Option.elim, Option.getD_some]
      cases θ₀[s.index]? with
      | none => rfl
      | some v₀ => cases (P.netlist.branch r.branch).elem <;> rfl
    · rw [bind_setterOf_eq_none hb hm]
      rfl
  · obtain ⟨-, s, hs, h₁, h₂⟩ := mem_valueRanges.1 hr
    obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨hl, hle⟩ := admits_iff_forall_getD.1 hθ
    have hi := lt_length_of_setterOf hn
    have hx := List.getElem?_eq_getElem (hl ▸ hi : s.index < θ.length)
    have := hle _ hi
    rw [List.getD_eq_getElem?_getD, hx, Option.getD_some] at this
    simp only [bind_valueOf, hs, Option.bind_some, hx, Option.map_some, Option.getD_some, h₁, h₂]
    exact (image_const_mul_uIcc s.coeff _ _).subset (mem_image_of_mem _ (Icc_subset_uIcc this))

end ToleranceDecl

/-- **A certificate of stability for a parsed netlist with a tolerance declaration**, untrusted: the
parameter values of the centre, and a certificate for the ranges around it. -/
structure NetlistBoxCert extends ValueRangeCert where
  /-- The parameter values of the instance that is reduced. They need not be admitted, but a
  certificate exists only if that instance has a decoupling. -/
  centre : List ℚ

/-- The checker: `ValueRangeCert.check` for the centre and the ranges of the declared branches. -/
@[expose] def NetlistBoxCert.check (cert : NetlistBoxCert) (D : ToleranceDecl)
    (P : ParsedNetlist) : Bool :=
  cert.toValueRangeCert.check (D.substitute cert.centre P).netlist (D.valueRanges P)

/-- **Stability of every instance.** If `cert` is accepted for the netlist `P` and the declaration
`D`, there are `M` and `α > 0` such that for **every** admitted `θ` the circuit of
`D.substitute θ P` has a vector `z₀` of node potentials and branch currents with

1. `z₀` is a constant trajectory with zero input (the operating point of the instance);
2. every differential state, relative to `z₀`, starts a trajectory on `[0, ∞)` with zero input: the
   equations are solvable at every `θ`, and the next statement is not vacuous;
3. every trajectory on `[0, ∞)` with zero input converges to `z₀` exponentially,
   `‖(φ t, i t) - z₀‖ ≤ M exp (-α t) ‖(φ 0, i 0) - z₀‖` in the Euclidean norm of all node potentials
   and branch currents. -/
theorem NetlistBoxCert.exists_stable_of_check {cert : NetlistBoxCert} {D : ToleranceDecl}
    {P : ParsedNetlist} (h : cert.check D P = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ θ, D.Admits θ → ∃ z₀ : Fin (D.substitute θ P).netlist.size → ℝ,
      (D.substitute θ P).netlist.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j))
        (fun _ b => z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ i,
        (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
          realOfSparse cert.dec.k (D.substitute θ P).netlist.size cert.dec.Uᵢ *ᵥ
            (Fin.append (φ 0) (i 0) - z₀) = x₀) ∧
      ∀ φ i, (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ := by
  obtain ⟨M, α, hα, H⟩ := ValueRangeCert.exists_stable_of_check h
  refine ⟨M, α, hα, fun θ hθ => ?_⟩
  obtain ⟨hv, hmem⟩ := ToleranceDecl.variesTo_substitute (P := P) cert.centre hθ
  exact H _ _ hv hmem

/-- **A circuit with an accepted instability certificate is not stable** with any `M` and any rate
`α` for which `α` plus the rate of the certificate is positive. If the rate of the certificate is
nonnegative, every `α > 0` is such a rate. -/
theorem NetlistInstabilityCert.not_isStableWith {unst : NetlistInstabilityCert} {c : Netlist}
    (h : unst.check c = true) {k : ℕ} {Q : Matrix (Fin k) (Fin c.size) ℝ} {M α : ℝ}
    (hr : 0 < α + unst.inst.rate) : ¬c.IsStableWith Q M α := by
  rintro ⟨z₀, -, -, hdec⟩
  obtain ⟨hconst, ⟨φ, i, hφ, hx₀⟩, C, hC, hgrow⟩ :=
    NetlistInstabilityCert.guarantee_of_check (P := ⟨c, [], [], []⟩) h
  -- the two operating points agree if `0 < α`, and else their distance is no greater than the bound
  set d := ‖WithLp.toLp 2 (z₀ - realOfList c.size unst.z₀)‖ with hd
  have hz : ∀ t ≥ 0, d ≤ d * Real.exp (-(α * t)) := fun t ht => by
    rcases lt_or_ge 0 α with hα | hα
    · have := Cslib.ForMathlib.nonpos_of_forall_le_exp hα (hdec _ _ hconst)
      simp only [Fin.append_castAdd_natAdd] at this
      rw [hd, WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub, le_antisymm this (norm_nonneg _),
        zero_mul]
    · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by nlinarith))
  refine not_le.2 hC (Cslib.ForMathlib.nonpos_of_forall_le_exp (K := 1)
    (M := M * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ + d) hr fun t ht => ?_)
  have htri := norm_add_le (WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀))
    (WithLp.toLp 2 (z₀ - realOfList c.size unst.z₀))
  rw [← WithLp.toLp_add, sub_add_sub_cancel] at htri
  have hle := mul_le_mul_of_nonneg_right ((hgrow φ i hφ hx₀ t ht).trans
    (htri.trans (add_le_add (hdec φ i hφ t ht) (hz t ht))))
    (Real.exp_pos (-(unst.inst.rate * t))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hle
  refine hle.trans_eq ?_
  rw [show -((α + unst.inst.rate) * t) = -(α * t) + -(unst.inst.rate * t) by ring, Real.exp_add]
  ring

/-- **An unstable instance rules out every certificate.** If an admitted instance has an accepted
instability certificate with a nonnegative rate, no certificate is accepted for the declaration,
subdivided or not. -/
theorem NetlistBoxCert.check_eq_false_of_instability {D : ToleranceDecl} {P : ParsedNetlist}
    {θ : List ℚ} (hθ : D.Admits θ) {unst : NetlistInstabilityCert}
    (h : unst.check (D.substitute θ P).netlist = true) (hr : 0 ≤ unst.inst.rate)
    (cert : NetlistBoxCert) : cert.check D P = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨M, α, hα, hs⟩ := cert.exists_stable_of_check hc
  exact NetlistInstabilityCert.not_isStableWith h
    (add_pos_of_pos_of_nonneg hα (by exact_mod_cast hr)) (hs θ hθ)

end Text

end Cslib.Electrical
