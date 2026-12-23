/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.RowDeterminant
public import CslibFrontier.Languages.Electrical.NetlistTolerance
public import CslibFrontier.Languages.Electrical.Port
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# DC thresholds of a netlist: the supply at which a comparator input crosses its reference

A supervisor, an enable pin or an undervoltage lockout is a **comparator** whose input is a node
of a resistive network fed from a supply. This module bounds the supply voltage at which that
node crosses the comparator's reference, for **every** element value in a declared tolerance box
(`Cslib.Electrical.Text.ToleranceDecl`), every reference voltage and every pin current in their
declared ranges.

## The question and its data

`Cslib.Electrical.Text.DCThreshold` names three nodes of a netlist read from text (the supply, the
comparator input and their common return), the tolerance declaration, and two
`Cslib.Electrical.Text.SwitchEdge`s, for a rising and a falling input. An edge has a reference
range, a range of the current drawn by the comparator input (positive into the comparator), and
the supply band required of the crossing. The netlist does not contain the supply source or the
comparator: both act through ports (`Netlist.DCPortBehavior`), so the supply voltage is whatever
the operating point has.

**What "turns on" means.** A comparator that is off, with rising reference `vr`, turns on when its
input is at least `vr` (`TurnsOn`); one that is on, with falling reference `vf`, turns off when its
input is at most `vf` (`TurnsOff`). Both are conditions on one DC operating point. No delay, noise,
slew or oscillation is modelled, and nothing is said about how the supply moves between operating
points. The two references are independent declared inputs; no order between them is assumed.

## The check

At fixed element values the supply is an affine function `a v + b i + c` of the input voltage `v`
and the pin current `i` (`Netlist.CrossingForm`), and `a`, `b`, `c` are ratios of determinants of
the modified nodal equations with the supply left free and `v` and `i` imposed
(`Netlist.crossDets`). Each declared resistance enters one row of these equations, affinely. So
every such determinant is affine in each parameter separately, and so is `d (Y - supply)` for a
bound `Y` and the denominator `d`. A function of this kind is positive on the box when it is
positive at its corners. Hence, if `d` has one sign at all corners, the equations are regular on
the whole box and the extreme supply voltages are attained at corners; no monotonicity in a
parameter has to be assumed. The check evaluates the `2 ^ m` corners of `m` parameters exactly
over `ℚ`, so its cost doubles with each parameter: it is meant for a handful of resistors.

This covers any linear network, with series and parallel parts, bridges, fixed bias sources and
controlled sources; at DC a capacitor is open and an inductor is a short. It asks that each
parameter sets **at most one** element: two elements that share a parameter make the determinant
quadratic in it, and corners no longer suffice. (Giving them independent parameters is sound but
may be pessimistic.) Input ports marked `ac` are at zero input. Element values are rational, as
in `ToleranceDecl`; voltages and pin currents are real.

## Main definitions

* `Netlist.crossDets`, `Netlist.CrossingForm`, `Netlist.crossingForm`.
* `ToleranceDecl.corners`.
* `SwitchEdge` and `SwitchEdge.Admits`, `TurnsOn`, `TurnsOff`, `Crossing`.
* `DCThreshold`, and its `Behavior`, `wellPosed`, `crossings`, `violations` and `check`.

## Main results

* `DCThreshold.switches_of_check`: an accepted check bounds the crossing supply of both edges and
  decides the comparator's switching outside the bands, at every operating point of every admitted
  instance.
* `DCThreshold.exists_of_mem_violations`: a reported violation is an operating point of an
  admitted instance whose crossing supply is outside the required band.
* `DCThreshold.violations_eq_nil_iff`: the check of an edge is exact.

The proofs do not follow a source.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### The supply as a function of the comparator input -/

namespace Netlist

variable (c : Netlist) (supply pin : Port)

/-- Entry `(r, j)` of the bordered crossing equations of `c` driven at `supply` and `pin`. The
first `size` columns are the unknowns. The two trivial KCL rows of the port nodes are replaced by
`V_pin = v` and `I_pin = -i`, the other rows are the DC equations with the sources scaled by `s`,
and the last row reads the supply voltage, with corner entry `k`. -/
@[expose] def crossEntry (v i s k : ℚ) (r j : ℕ) : ℚ :=
  let c' := c.withPorts ![supply, pin]
  if j < c'.size then
    if r = c'.size then vrow c'.nodes supply.pos supply.neg j
    else if r = c.nodes then vrow c'.nodes pin.pos pin.neg j
    else if r = c.nodes + 1 then vrow c'.nodes (c.portNode 1) 0 j
    else c'.fEntry r j
  else
    if r = c'.size then k else if r = c.nodes then v else if r = c.nodes + 1 then -i
    else -(s * c'.bEntry r)

/-- The determinants of the bordered crossing equations (`Netlist.crossEntry`) for the last columns
`(v, i, s, k) = (0, 0, 0, 1)`, `(1, 0, 0, 0)`, `(0, 1, 0, 0)` and `(0, 0, 1, 0)`, in this order,
from one elimination. With `d` the first of them, the determinant for `(v, i, s, k)` is
`d (k - supply)`, where `supply` solves the equations for the input voltage `v`, the pin current
`i` and the sources scaled by `s`. -/
@[expose] def crossDets : List ℚ :=
  let N := (c.withPorts ![supply, pin]).size
  borderedDets N (rowsOf (N + 1) (N + 4) fun r j =>
    let u := fun t => if j = N + t then 1 else 0
    c.crossEntry supply pin (u 1) (u 2) (u 3) (u 0) r j)

/-- **The supply voltage of a netlist in terms of its comparator input**: `perRef v + perPin i +
offset` at the input voltage `v` and the pin current `i`, with the determinant `det` of the
equations it solves. -/
structure CrossingForm where
  /-- The determinant of the crossing equations. -/
  det : ℚ
  /-- The supply per volt at the comparator input. -/
  perRef : ℚ
  /-- The supply per ampere drawn by the comparator input. -/
  perPin : ℚ
  /-- The supply at zero input voltage and pin current. -/
  offset : ℚ

/-- The crossing form of a netlist, by Cramer's rule. It is meaningful when `det ≠ 0`. -/
@[expose] def crossingForm : CrossingForm :=
  let ds := c.crossDets supply pin
  let d := ds.getD 0 0
  ⟨d, -ds.getD 1 0 / d, -ds.getD 2 0 / d, -ds.getD 3 0 / d⟩

variable {c supply pin}

/-- The determinant of the bordered crossing equations with last column `(v, i, s, k)`. -/
private noncomputable def crossDet (c : Netlist) (supply pin : Port) (v i s k : ℚ) : ℚ :=
  (Matrix.of fun r j : Fin ((c.withPorts ![supply, pin]).size + 1) =>
    c.crossEntry supply pin v i s k r j).det

private theorem crossDet_eq_det {m : ℕ} (hm : (c.withPorts ![supply, pin]).size = m)
    (v i s k : ℚ) : c.crossDet supply pin v i s k =
      (Matrix.of fun r j : Fin (m + 1) => c.crossEntry supply pin v i s k r j).det := by
  subst hm
  rfl

private theorem crossDets_getD {t : ℕ} (ht : t < 4) : (c.crossDets supply pin).getD t 0 =
    c.crossDet supply pin (if t = 1 then 1 else 0) (if t = 2 then 1 else 0)
      (if t = 3 then 1 else 0) (if t = 0 then 1 else 0) := by
  rw [crossDets, getD_borderedDets _ ((c.withPorts ![supply, pin]).size + 4) _ (by simp [rowsOf])
    (by simp [rowsOf]), crossDet]
  set N := (c.withPorts ![supply, pin]).size
  congr 1
  ext r j
  have hrow (j' : ℕ) (hj : j' < N + 4) (f : ℕ → ℕ → ℚ) :
      ((rowsOf (N + 1) (N + 4) f).getD r []).getD j' 0 = f r j' := by
    simp [rowsOf, List.getD_eq_getElem?_getD, r.isLt, hj]
  rw [Matrix.of_apply, Matrix.of_apply, hrow _ (by split_ifs <;> omega)]
  by_cases hj : (j : ℕ) < N
  · simp [crossEntry, hj, N]
  · have hj' : (j : ℕ) = N := by omega
    simp [crossEntry, hj', N]

private theorem crossingForm_eq : c.crossingForm supply pin =
    ⟨c.crossDet supply pin 0 0 0 1, -c.crossDet supply pin 1 0 0 0 / c.crossDet supply pin 0 0 0 1,
      -c.crossDet supply pin 0 1 0 0 / c.crossDet supply pin 0 0 0 1,
      -c.crossDet supply pin 0 0 1 0 / c.crossDet supply pin 0 0 0 1⟩ := by
  simp only [crossingForm, crossDets_getD (show 0 < 4 by decide),
    crossDets_getD (show 1 < 4 by decide), crossDets_getD (show 2 < 4 by decide),
    crossDets_getD (show 3 < 4 by decide)]
  simp

/-- A bordered determinant: if `z` solves the first `n` equations with the last column as right
side, the determinant is that of the equations times the residual of the last row. -/
private theorem det_bordered {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (z : Fin n → ℚ)
    (hz : ∀ r : Fin n, ∑ j : Fin n, B r.castSucc j.castSucc * z j = B r.castSucc (Fin.last n)) :
    B.det = (B.submatrix Fin.castSucc Fin.castSucc).det *
      (B (Fin.last n) (Fin.last n) - ∑ j : Fin n, B (Fin.last n) j.castSucc * z j) := by
  have h := det_updateCol_sum B (Fin.last n) (Fin.snoc (fun j => -z j) 1 : Fin (n + 1) → ℚ)
  rw [Fin.snoc_last, one_smul] at h
  rw [← h, det_succ_column _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · simp only [updateCol_self, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib, ← two_mul, pow_mul, neg_one_sq,
      one_pow]
    rw [mul_comm, Fin.succAbove_last]
    congr 1
    · congr 1
      ext r j
      simp [Fin.castSucc_ne_last]
    · simp only [mul_comm (z _)]
      ring
  · intro r _ hr
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 hr
    simp only [updateCol_self, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      smul_eq_mul, one_mul, neg_mul, Finset.sum_neg_distrib, ← hz r, mul_comm (z _)]
    simp
  · simp

/-- The matrix of the crossing equations. -/
private abbrev crossMatrix (c : Netlist) (supply pin : Port) :
    Matrix (Fin (c.withPorts ![supply, pin]).size) (Fin (c.withPorts ![supply, pin]).size) ℚ :=
  Matrix.of fun r j => c.crossEntry supply pin 0 0 0 0 r j

/-- The right side of the crossing equations. -/
private abbrev crossRhs (c : Netlist) (supply pin : Port) (v i s : ℚ)
    (r : Fin (c.withPorts ![supply, pin]).size) : ℚ :=
  c.crossEntry supply pin v i s 0 r (c.withPorts ![supply, pin]).size

private theorem crossDet_eq (v i s k : ℚ) (z : Fin (c.withPorts ![supply, pin]).size → ℚ)
    (hz : crossMatrix c supply pin *ᵥ z = crossRhs c supply pin v i s) :
    c.crossDet supply pin v i s k = (crossMatrix c supply pin).det *
      (k - ∑ j : Fin _, vrow (c.withPorts ![supply, pin]).nodes supply.pos supply.neg j * z j) := by
  rw [crossDet_eq_det rfl, det_bordered _ z fun r => ?_]
  · congr 1
    · congr 1
      ext r j
      simp [crossEntry]
    · simp [crossEntry]
  · have h := congrFun hz r
    simp only [mulVec, dotProduct, Matrix.of_apply, crossRhs, crossEntry, lt_irrefl, ite_false,
      r.isLt.ne, Fin.isLt, ite_true] at h
    simpa [crossEntry, r.isLt.ne] using h

private theorem crossDet_one : c.crossDet supply pin 0 0 0 1 = (crossMatrix c supply pin).det := by
  rw [crossDet_eq 0 0 0 1 0 ?_]
  · simp
  · funext r
    simp [crossRhs, crossEntry, r.isLt.ne]

/-- The KCL rows of the two port nodes are trivial, since no branch is attached to them. -/
private theorem portNode_row (hc : c.check = true) (hs : supply.check c = true)
    (hp : pin.check c = true) (k : Fin 2) (j : ℕ) :
    (c.withPorts ![supply, pin]).fEntry (c.nodes + k) j = 0 ∧
      (c.withPorts ![supply, pin]).bEntry (c.nodes + k) = 0 := by
  have hn : (c.withPorts ![supply, pin]).nodes = c.nodes + 2 := rfl
  have hk : c.nodes + (k : ℕ) < (c.withPorts ![supply, pin]).nodes := by omega
  refine ⟨?_, by simp [bEntry, hk]⟩
  simp only [fEntry, hk, ite_true]
  split_ifs with hj
  · rw [neg_eq_zero]
    simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq] at hs hp
    have hb (br : Branch) (h₁ : br.pos ≤ c.nodes) (h₂ : br.neg ≤ c.nodes) :
        br.incidence (c.nodes + k + 1) = 0 := by
      simp [Branch.incidence, show br.pos ≠ c.nodes + k + 1 by omega,
        show br.neg ≠ c.nodes + k + 1 by omega]
    generalize j - (c.withPorts ![supply, pin]).nodes = q
    rw [branch, List.getD_eq_getElem?_getD]
    rcases h : (c.withPorts ![supply, pin]).branches[q]? with _ | br
    · exact hb _ (Nat.zero_le _) (Nat.zero_le _)
    · have hm := List.mem_of_getElem? h
      simp only [withPorts, List.mem_append, List.mem_ofFn] at hm
      rcases hm with hm | ⟨l, rfl⟩
      · exact hb _ (hc br hm).1.1 (hc br hm).1.2
      · refine hb _ ?_ ?_ <;> fin_cases l <;> simp [hs, hp]
  · rfl

private theorem crossMatrix_apply (r j : Fin (c.withPorts ![supply, pin]).size) :
    crossMatrix c supply pin r j =
      if (r : ℕ) = c.nodes then vrow (c.withPorts ![supply, pin]).nodes pin.pos pin.neg j
      else if (r : ℕ) = c.nodes + 1 then
        vrow (c.withPorts ![supply, pin]).nodes (c.portNode 1) 0 j
      else (c.withPorts ![supply, pin]).fEntry r j := by
  simp [crossEntry, r.isLt.ne]

private theorem crossRhs_apply (v i s : ℚ) (r : Fin (c.withPorts ![supply, pin]).size) :
    crossRhs c supply pin v i s r = if (r : ℕ) = c.nodes then v
      else if (r : ℕ) = c.nodes + 1 then -i else -(s * (c.withPorts ![supply, pin]).bEntry r) := by
  simp [crossEntry, r.isLt.ne]

/-- With zero input, the DC port behaviour is the solution set of the crossing equations at the
input voltage `V 1` and the pin current `-I 1`. -/
private theorem dcPortBehavior_iff_cross (hc : c.check = true) (hs : supply.check c = true)
    (hp : pin.check c = true) (V I : Fin 2 → ℝ) :
    c.DCPortBehavior ![supply, pin] 0 V I ↔
      ∃ z : Fin (c.withPorts ![supply, pin]).size → ℝ,
        (∀ r, ∑ j, (crossMatrix c supply pin r j : ℝ) * z j =
          V 1 * crossRhs c supply pin 1 0 0 r + -I 1 * crossRhs c supply pin 0 1 0 r +
            crossRhs c supply pin 0 0 1 r) ∧
        V 0 = ∑ j : Fin _,
          (vrow (c.withPorts ![supply, pin]).nodes supply.pos supply.neg j : ℝ) * z j ∧
        I 0 = ∑ j : Fin _,
          (vrow (c.withPorts ![supply, pin]).nodes (c.portNode 0) 0 j : ℝ) * z j := by
  set c' := c.withPorts ![supply, pin] with hc'def
  have hc' : c'.check = true := withPorts_check hc (Fin.forall_fin_two.2 ⟨hs, hp⟩)
  -- The equations at the unknowns `(φ, i)`.
  have key (φ : Fin c'.nodes → ℝ) (i : Fin c'.branches.length → ℝ) :
      (∀ r, ∑ j, (crossMatrix c supply pin r j : ℝ) * Fin.append φ i j =
          V 1 * crossRhs c supply pin 1 0 0 r + -I 1 * crossRhs c supply pin 0 1 0 r +
            crossRhs c supply pin 0 0 1 r) ↔
        c'.IsOperatingPoint 0 φ i ∧ V 1 = potential φ pin.pos - potential φ pin.neg ∧
          I 1 = potential φ (c.portNode 1) := by
    have hn : c.nodes + 1 < c'.size := by
      have : c'.nodes = c.nodes + 2 := rfl
      rw [Netlist.size]
      omega
    have hg : potential φ 0 = 0 := by simp [potential]
    rw [isOperatingPoint_iff hc', funext_iff]
    have hrow (r : Fin c'.size) : (c'.mna.F *ᵥ Fin.append φ i + c'.mna.G *ᵥ 0 + c'.mna.b) r =
        ∑ j : Fin _, (c'.fEntry r j : ℝ) * Fin.append φ i j + c'.bEntry r := by
      simp [mulVec_zero, mulVec, dotProduct, F_apply, b_apply]
    constructor
    · intro h
      have h₁ := h ⟨c.nodes, Nat.lt_of_succ_lt hn⟩
      have h₂ := h ⟨c.nodes + 1, hn⟩
      simp only [crossMatrix_apply, crossRhs_apply, ite_true, Nat.succ_ne_self, ite_false,
        sum_vrow, hg] at h₁ h₂
      refine ⟨fun r => ?_, by simpa using h₁.symm, by simpa using h₂.symm⟩
      rw [hrow]
      by_cases hr : (r : ℕ) = c.nodes
      · have h := portNode_row hc hs hp 0
        simp only [Fin.val_zero, Nat.add_zero, ← hr] at h
        simp [c', h, (h 0).2]
      by_cases hr' : (r : ℕ) = c.nodes + 1
      · have h := portNode_row hc hs hp 1
        simp only [Fin.val_one, ← hr'] at h
        simp [c', h, (h 0).2]
      have h := h r
      simp only [crossMatrix_apply, crossRhs_apply, hr, hr', ite_false] at h
      rw [h]
      simp [c']
    · rintro ⟨h, h₁, h₂⟩ r
      simp only [crossMatrix_apply, crossRhs_apply]
      split_ifs with hr hr'
      · rw [sum_vrow, h₁]; simp
      · rw [sum_vrow, h₂, hg]; simp
      · have := (hrow r).symm.trans (h r)
        rw [eq_neg_of_add_eq_zero_left this]
        simp [c']
  constructor
  · rintro ⟨φ, i, hop, hk⟩
    refine ⟨Fin.append φ i, (key φ i).2 ⟨hop, (hk 1).1, (hk 1).2⟩, ?_, ?_⟩
    · rw [sum_vrow]; exact (hk 0).1
    · rw [sum_vrow]; exact (hk 0).2.trans (by simp [potential])
  · rintro ⟨z, hz, hV, hI⟩
    rw [← Fin.append_castAdd_natAdd (f := z)] at hz hV hI
    obtain ⟨hop, h₁, h₂⟩ := (key _ _).1 hz
    rw [sum_vrow] at hV hI
    refine ⟨_, _, hop, Fin.forall_fin_two.2 ⟨⟨hV, hI.trans (by simp [potential])⟩, h₁, h₂⟩⟩

/-- **The crossing form gives the operating points.** If the determinant is nonzero, then at every
operating point the supply voltage `V 0` is `perRef V₁ + perPin i + offset` at the input voltage
`V 1` and the pin current `i = -I 1`, and every input voltage and pin current occurs. -/
private theorem crossingForm_spec (hc : c.check = true) (hs : supply.check c = true)
    (hp : pin.check c = true) (hd : (c.crossingForm supply pin).det ≠ 0) :
    (∀ V I, c.DCPortBehavior ![supply, pin] 0 V I →
      V 0 = (c.crossingForm supply pin).perRef * V 1 + (c.crossingForm supply pin).perPin * -I 1 +
        (c.crossingForm supply pin).offset) ∧
    ∀ v i : ℝ, ∃ I₀, c.DCPortBehavior ![supply, pin] 0
      ![(c.crossingForm supply pin).perRef * v + (c.crossingForm supply pin).perPin * i +
        (c.crossingForm supply pin).offset, v] ![I₀, -i] := by
  set A := crossMatrix c supply pin with hA
  have hdA : A.det ≠ 0 := by
    rw [crossingForm_eq] at hd
    rwa [← crossDet_one]
  set l : Fin (c.withPorts ![supply, pin]).size → ℚ := fun j =>
    vrow (c.withPorts ![supply, pin]).nodes supply.pos supply.neg j with hl
  -- The rational solutions for the three right sides, and their supply readings.
  have hsol (v i s : ℚ) : ∃ z, A *ᵥ z = crossRhs c supply pin v i s ∧
      -c.crossDet supply pin v i s 0 / c.crossDet supply pin 0 0 0 1 = ∑ j, l j * z j := by
    have hz : A *ᵥ (A⁻¹ *ᵥ crossRhs c supply pin v i s) = crossRhs c supply pin v i s := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdA), one_mulVec]
    exact ⟨_, hz, by rw [crossDet_eq v i s 0 _ hz, crossDet_one, ← hA]; field_simp; ring⟩
  obtain ⟨z₁, h₁, e₁⟩ := hsol 1 0 0
  obtain ⟨z₂, h₂, e₂⟩ := hsol 0 1 0
  obtain ⟨z₃, h₃, e₃⟩ := hsol 0 0 1
  have hcast {z w : Fin (c.withPorts ![supply, pin]).size → ℚ} (h : A *ᵥ z = w) (r) :
      ∑ j, (A r j : ℝ) * z j = w r := by
    rw [← h]; simp [mulVec, dotProduct]
  have hform (v i : ℝ) : (c.crossingForm supply pin).perRef * v +
      (c.crossingForm supply pin).perPin * i + (c.crossingForm supply pin).offset =
        ∑ j, (l j : ℝ) * (v * z₁ j + i * z₂ j + z₃ j) := by
    simp only [crossingForm_eq, e₁, e₂, e₃, Rat.cast_sum, Rat.cast_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  have hlin (v i : ℝ) (r) : ∑ j, (A r j : ℝ) * (v * z₁ j + i * z₂ j + z₃ j) =
      v * crossRhs c supply pin 1 0 0 r + i * crossRhs c supply pin 0 1 0 r +
        crossRhs c supply pin 0 0 1 r := by
    rw [← hcast h₁, ← hcast h₂, ← hcast h₃, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro V I h
    obtain ⟨z, hz, hV, -⟩ := (dcPortBehavior_iff_cross hc hs hp V I).1 h
    have hdR : (A.map ((↑) : ℚ → ℝ)).det ≠ 0 := by
      rw [show A.map ((↑) : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix A from rfl, ← RingHom.map_det]
      exact (map_ne_zero _).2 hdA
    have h0 := eq_zero_of_mulVec_eq_zero hdR
      (v := fun j => z j - (V 1 * z₁ j + -I 1 * z₂ j + z₃ j)) (funext fun r => by
        simp only [mulVec, dotProduct, Matrix.map_apply, mul_sub, Finset.sum_sub_distrib,
          Pi.zero_apply]
        rw [hz r, hlin, sub_self])
    rw [hV, hform]
    exact Finset.sum_congr rfl fun j _ => by rw [← sub_eq_zero.1 (congrFun h0 j)]
  · intro v i
    refine ⟨_, (dcPortBehavior_iff_cross hc hs hp _ _).2
      ⟨fun j => v * z₁ j + i * z₂ j + z₃ j, fun r => ?_, hform v i, rfl⟩⟩
    rw [hlin]
    simp

end Netlist

namespace Text

/-! ### Corners of a tolerance declaration -/

namespace ToleranceDecl

/-- The corners of the declared box: every parameter at an end of its range. -/
@[expose] def corners : ToleranceDecl → List (List ℚ)
  | [] => [[]]
  | t :: D => (corners D).flatMap fun θ => [t.lo :: θ, t.hi :: θ]

/-- The corners are admitted when the ranges are ordered. -/
private theorem admits_of_mem_corners {D : ToleranceDecl} (hD : ∀ t ∈ D, t.lo ≤ t.hi)
    {θ : List ℚ} (h : θ ∈ D.corners) : D.Admits θ := by
  induction D generalizing θ with
  | nil => simp_all [corners, Admits]
  | cons t D ih =>
    simp only [corners, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    have ht := hD t List.mem_cons_self
    obtain ⟨θ, hθ, rfl | rfl⟩ := h <;>
      exact .cons (by simp [ht]) (ih (fun t h => hD t (List.mem_cons_of_mem _ h)) hθ)

/-- A function of parameter values that is affine in each parameter separately. -/
private def CoordAffine (g : List ℚ → ℚ) : Prop :=
  ∀ pre post x, g (pre ++ x :: post) = (1 - x) * g (pre ++ 0 :: post) + x * g (pre ++ 1 :: post)

/-- **Corners suffice**: a function that is affine in each parameter separately maps the box into
every convex set that contains its values at the corners. -/
private theorem mem_of_forall_corner {S : Set ℚ} (hS : Convex ℚ S) {D : ToleranceDecl}
    {g : List ℚ → ℚ} (hg : CoordAffine g) (hc : ∀ θ ∈ D.corners, g θ ∈ S) {θ : List ℚ}
    (hθ : D.Admits θ) : g θ ∈ S := by
  induction hθ generalizing g with
  | nil => exact hc _ (by simp [corners])
  | @cons t x D θ hx _ ih =>
    refine ih (g := fun θ => g (x :: θ)) (fun pre => hg (x :: pre)) fun θ hθ => ?_
    have hmem : ∀ y ∈ [t.lo, t.hi], g (y :: θ) ∈ S := fun y hy =>
      hc _ (List.mem_flatMap.2 ⟨θ, hθ, by simpa using hy⟩)
    have h₁ := hmem t.lo (by simp)
    have h₂ := hmem t.hi (by simp)
    rcases (hx.1.trans hx.2).eq_or_lt with h | h
    · rwa [show x = t.lo from le_antisymm (h ▸ hx.2) hx.1]
    · have hd : 0 < t.hi - t.lo := sub_pos.2 h
      have e : g (x :: θ) = ((t.hi - x) / (t.hi - t.lo)) • g (t.lo :: θ) +
          ((x - t.lo) / (t.hi - t.lo)) • g (t.hi :: θ) := by
        have hg' := hg [] θ
        simp only [List.nil_append] at hg'
        rw [hg' x, hg' t.lo, hg' t.hi, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [e]
      exact hS h₁ h₂ (div_nonneg (sub_nonneg.2 hx.2) hd.le)
        (div_nonneg (sub_nonneg.2 hx.1) hd.le) (by field_simp; ring)

/-- When each parameter lists at most one element, one parameter value changes the value of at
most one declared name, linearly. -/
private theorem valueOf_insert {D : ToleranceDecl} (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (pre post : List ℚ) :
    (∀ x m, D.valueOf (pre ++ x :: post) m = D.valueOf (pre ++ 0 :: post) m) ∨
      ∃ n ∈ D.names, ∃ k, ∀ x, D.valueOf (pre ++ x :: post) n = some (k * x) ∧
        ∀ m ≠ n, D.valueOf (pre ++ x :: post) m = D.valueOf (pre ++ 0 :: post) m := by
  induction D generalizing pre with
  | nil => exact .inl fun x m => by simp [valueOf]
  | cons t D ih =>
    have ht := hD t List.mem_cons_self
    cases pre with
    | nil =>
      rcases he : t.elems with _ | ⟨⟨n, k⟩, _ | _⟩
      · exact .inl fun x m => by simp [valueOf, he]
      · refine .inr ⟨n, by simp [names, he], k, fun x => ⟨by simp [valueOf, he], fun m hm => ?_⟩⟩
        simp [valueOf, he, List.lookup_cons, beq_false_of_ne hm]
      · simp [he] at ht
    | cons y pre =>
      rcases ih (fun t h => hD t (List.mem_cons_of_mem _ h)) pre with h | ⟨n, hn, k, h⟩
      · exact .inl fun x m => by simp only [List.cons_append, valueOf, h x m]
      · by_cases hl : (t.elems.lookup n).isSome
        · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 hl
          refine .inl fun x m => ?_
          by_cases hm : m = n
          · subst hm; simp [valueOf, hk']
          · simp only [List.cons_append, valueOf, (h x).2 m hm]
        · rw [Option.not_isSome_iff_eq_none] at hl
          refine .inr ⟨n, List.mem_append_right _ hn, k, fun x => ⟨?_, fun m hm => ?_⟩⟩
          · simp only [List.cons_append, valueOf, hl, (h x).1]
          · simp only [List.cons_append, valueOf, (h x).2 m hm]

/-- A value given by admitted parameters of a declaration with positive ranges is positive. -/
private theorem valueOf_pos {D : ToleranceDecl}
    (hD : ∀ t ∈ D, 0 < t.lo ∧ ∀ e ∈ t.elems, 0 < e.2) {θ : List ℚ} (hθ : D.Admits θ)
    {n : List Char} {v : ℚ} (h : D.valueOf θ n = some v) : 0 < v := by
  induction hθ with
  | nil => simp [valueOf] at h
  | @cons t x D θ hx _ ih =>
    obtain ⟨h₁, h₂⟩ := hD t List.mem_cons_self
    simp only [valueOf] at h
    split at h
    · next k hk =>
      cases h
      exact mul_pos (h₂ _ (List.mem_of_lookup_eq_some hk)) (h₁.trans_le hx.1)
    · exact ih (fun t h => hD t (List.mem_cons_of_mem _ h)) h

variable {D : ToleranceDecl} {P : ParsedNetlist}

/-- An admitted instance of an attached declaration is well formed. -/
private theorem substitute_check {θ₀ θ : List ℚ} (hP : P.netlist.check = true)
    (hD : D.Declared P θ₀) (hθ : D.Admits θ) : (D.substitute θ P).netlist.check = true := by
  obtain ⟨-, -, hpos, -, -⟩ := hD
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP ⊢
  intro br hbr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
  have hi' : i < P.netlist.branches.length := by simpa [substitute] using hi
  have h := hP _ (List.getElem_mem hi')
  simp only [substitute, List.getElem_mapIdx]
  rcases hv : P.branchNames[i]?.bind (D.valueOf θ) with _ | v
  · exact h
  · obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hv
    have hv0 := valueOf_pos (fun t ht => ⟨(hpos t ht).1, fun e he => ((hpos t ht).2.2 e he).1⟩)
      hθ hn
    refine ⟨h.1, ?_⟩
    have h := h.2
    simp only [Option.elim]
    generalize P.netlist.branches[i].elem = e at h ⊢
    cases e <;> simp_all [Element.withValue, Element.check]

/-- A name that occurs once occurs at its first index. -/
private theorem eq_idxOf_of_count {l : List (List Char)} {n : List Char} (h : l.count n = 1)
    {q : ℕ} (hq : l[q]? = some n) : q = l.idxOf n := by
  obtain ⟨hql, hqn⟩ := List.getElem?_eq_some_iff.1 hq
  have hi := List.idxOf_lt_length_of_mem (hqn ▸ List.getElem_mem hql)
  by_contra hne
  have h2 : List.Duplicate n l := by
    rw [List.duplicate_iff_exists_distinct_get]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨q, hql⟩, ⟨_, hi⟩, h, hqn.symm, (List.getElem_idxOf hi).symm⟩
    · exact ⟨⟨_, hi⟩, ⟨q, hql⟩, h, (List.getElem_idxOf hi).symm, hqn.symm⟩
  have h3 : 2 ≤ l.count n := by convert List.duplicate_iff_two_le_count.1 h2
  omega

/-- A branch that depends on `x` only through its stamp, affinely. -/
private structure VariesAffinely (B : ℚ → Branch) : Prop where
  pos : ∀ x, (B x).pos = (B 0).pos
  neg : ∀ x, (B x).neg = (B 0).neg
  cp : ∀ x, (B x).elem.stamp.cp = (B 0).elem.stamp.cp
  cn : ∀ x, (B x).elem.stamp.cn = (B 0).elem.stamp.cn
  fV : ∀ x, (B x).elem.stamp.fV = (1 - x) * (B 0).elem.stamp.fV + x * (B 1).elem.stamp.fV
  fI : ∀ x, (B x).elem.stamp.fI = (1 - x) * (B 0).elem.stamp.fI + x * (B 1).elem.stamp.fI
  fC : ∀ x, (B x).elem.stamp.fC = (1 - x) * (B 0).elem.stamp.fC + x * (B 1).elem.stamp.fC
  src : ∀ x, (B x).elem.stamp.src = (1 - x) * (B 0).elem.stamp.src + x * (B 1).elem.stamp.src

private theorem VariesAffinely.of_const {B : ℚ → Branch} (h : ∀ x, B x = B 0) :
    VariesAffinely B := by
  constructor <;> intro x <;> rw [h x] <;> rw [h 1] <;> ring

private theorem VariesAffinely.withValue (br : Branch) (k : ℚ) :
    VariesAffinely fun x => { br with elem := br.elem.withValue (k * x) } := by
  obtain ⟨p, n, e⟩ := br
  cases e <;> constructor <;> intro x <;> simp only [Element.withValue, Element.stamp] <;> ring

/-- With `x` in one parameter, every branch of an instance varies affinely with `x`, and at most
one branch depends on `x`. -/
private theorem exists_variesAffinely (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (hP : ∀ n ∈ D.names, P.branchNames.count n = 1) {m : ℕ} (ps : Fin m → Port)
    (pre post : List ℚ) (B : ℚ → ℕ → Branch)
    (hB : ∀ x, B x = ((D.substitute (pre ++ x :: post) P).netlist.withPorts ps).branch) :
    ∃ b, ∀ q, (q ≠ b → ∀ x, B x q = B 0 q) ∧ VariesAffinely fun x => B x q := by
  have hout {q : ℕ} (hq : ¬ q < P.netlist.branches.length) (x : ℚ) : B x q = B 0 q := by
    simp [hB, Netlist.branch, Netlist.withPorts, Netlist.portNode, substitute,
      List.getD_eq_getElem?_getD, List.getElem?_append, hq]
  have hin {q : ℕ} (hq : q < P.netlist.branches.length) (x : ℚ) : B x q =
      (P.branchNames[q]?.bind (D.valueOf (pre ++ x :: post))).elim P.netlist.branches[q]
        fun v => { P.netlist.branches[q] with elem := P.netlist.branches[q].elem.withValue v } := by
    simp [hB, Netlist.branch, Netlist.withPorts, substitute, List.getD_eq_getElem?_getD,
      List.getElem?_append, hq]
  rcases valueOf_insert hD pre post with h | ⟨n, hn, k, h⟩
  · have h' (q : ℕ) (x : ℚ) : B x q = B 0 q := by
      by_cases hq : q < P.netlist.branches.length
      · rw [hin hq, hin hq, funext (h x)]
      · exact hout hq x
    exact ⟨0, fun q => ⟨fun _ => h' q, .of_const (h' q)⟩⟩
  · have hother {q : ℕ} (hq : P.branchNames[q]? ≠ some n) (x : ℚ) : B x q = B 0 q := by
      by_cases hq' : q < P.netlist.branches.length
      · rw [hin hq', hin hq']
        rcases hm : P.branchNames[q]? with _ | m
        · rfl
        · simp only [Option.bind_some, (h x).2 m fun e => hq (e ▸ hm)]
      · exact hout hq' x
    refine ⟨P.branchNames.idxOf n, fun q =>
      ⟨fun hq => hother fun e => hq (eq_idxOf_of_count (hP n hn) e), ?_⟩⟩
    by_cases hq : P.branchNames[q]? = some n
    · by_cases hq' : q < P.netlist.branches.length
      · simp only [hin hq', hq, Option.bind_some, (h _).1, Option.elim]
        exact .withValue _ k
      · exact .of_const (hout hq')
    · exact .of_const (hother hq)

/-- The determinant of a matrix with at most one row that depends on `x`, affinely, is affine. -/
private theorem det_affine {m : ℕ} (M : ℚ → Matrix (Fin m) (Fin m) ℚ) (r₀ : ℕ)
    (h₁ : ∀ x (r : Fin m), (r : ℕ) ≠ r₀ → M x r = M 0 r)
    (h₂ : ∀ x r, M x r = (1 - x) • M 0 r + x • M 1 r) (x : ℚ) :
    (M x).det = (1 - x) * (M 0).det + x * (M 1).det := by
  by_cases hr : r₀ < m
  · have hu (x : ℚ) : M x = (M 0).updateRow ⟨r₀, hr⟩ (M x ⟨r₀, hr⟩) := by
      ext r j
      by_cases h : r = ⟨r₀, hr⟩
      · subst h; simp
      · rw [updateRow_ne h, h₁ x r fun e => h (Fin.ext e)]
    rw [hu x, h₂ x, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, ← hu 1,
      updateRow_eq_self]
  · have hu (x : ℚ) : M x = M 0 := funext fun r => h₁ x r fun e => hr (e ▸ r.isLt)
    rw [hu x, hu 1]
    ring

/-- **The crossing determinants of the instances are affine in each parameter separately.** -/
private theorem coordAffine_crossDet (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (hP : ∀ n ∈ D.names, P.branchNames.count n = 1) (supply pin : Port) (v i s k : ℚ) :
    CoordAffine fun θ => (D.substitute θ P).netlist.crossDet supply pin v i s k := by
  intro pre post x
  have hsize (x : ℚ) : ((D.substitute (pre ++ x :: post) P).netlist.withPorts
      ![supply, pin]).size = (P.netlist.withPorts ![supply, pin]).size := by
    simp [Netlist.size, Netlist.withPorts, substitute]
  have hnodes (x : ℚ) : ((D.substitute (pre ++ x :: post) P).netlist.withPorts
      ![supply, pin]).nodes = (P.netlist.withPorts ![supply, pin]).nodes := rfl
  have hnodes' (x : ℚ) : (D.substitute (pre ++ x :: post) P).netlist.nodes = P.netlist.nodes := rfl
  obtain ⟨b, hb⟩ := exists_variesAffinely hD hP ![supply, pin] pre post _ fun x => rfl
  have hc (q : ℕ) := (hb q).2
  simp only [Netlist.crossDet_eq_det (hsize _)]
  refine det_affine (fun x => Matrix.of fun r j =>
    (D.substitute (pre ++ x :: post) P).netlist.crossEntry supply pin v i s k r j)
    ((P.netlist.withPorts ![supply, pin]).nodes + b) ?_ ?_ x
  · intro x r hr
    funext j
    simp only [Matrix.of_apply, Netlist.crossEntry, Netlist.fEntry, Netlist.bEntry, hsize, hnodes,
      hnodes', Netlist.portNode, Branch.incidence, (hc _).pos x, (hc _).neg x]
    split_ifs <;> first | rfl | rw [(hb _).1 (by omega) x]
  · intro x r
    funext j
    simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Netlist.crossEntry,
      Netlist.fEntry, Netlist.bEntry, hsize, hnodes, hnodes', Netlist.portNode, Branch.incidence,
      (hc _).pos x, (hc _).neg x, (hc _).pos 1, (hc _).neg 1, (hc _).cp x, (hc _).cn x,
      (hc _).cp 1, (hc _).cn 1, (hc _).fV x, (hc _).fI x, (hc _).fC x, (hc _).src x]
    split_ifs <;> ring

end ToleranceDecl

/-! ### Comparator thresholds -/

/-- **One switching edge of a comparator**: its reference voltage lies in `[refLo, refHi]`, its
input draws a current in `[pinLo, pinHi]` (positive into the comparator, negative out of it), and
the supply at which the input crosses the reference is required to lie in
`[supplyLo, supplyHi]`. -/
structure SwitchEdge where
  /-- The least reference voltage. -/
  refLo : ℚ
  /-- The greatest reference voltage. -/
  refHi : ℚ
  /-- The least current into the comparator input. -/
  pinLo : ℚ
  /-- The greatest current into the comparator input. -/
  pinHi : ℚ
  /-- The least admissible crossing supply. -/
  supplyLo : ℚ
  /-- The greatest admissible crossing supply. -/
  supplyHi : ℚ

/-- The reference voltage `vref` and the pin current `i` are in the declared ranges of the edge. -/
@[expose] def SwitchEdge.Admits (e : SwitchEdge) (vref i : ℝ) : Prop :=
  vref ∈ Icc (e.refLo : ℝ) e.refHi ∧ i ∈ Icc (e.pinLo : ℝ) e.pinHi

/-- **Turning on**: a comparator that is off, with rising reference `vrise`, turns on at an
operating point with input voltage `vpin` when the input is at or above the reference. This is a
static condition; delay and noise are not modelled. -/
@[expose] def TurnsOn (vrise vpin : ℝ) : Prop := vrise ≤ vpin

/-- **Turning off**: a comparator that is on, with falling reference `vfall`, turns off at an
operating point with input voltage `vpin` when the input is at or below the reference. -/
@[expose] def TurnsOff (vfall vpin : ℝ) : Prop := vpin ≤ vfall

/-- **A threshold requirement on a netlist read from text**: the tolerance declaration with its
nominal values, the names of the supply node, of the comparator input and of their common return
(`0` for the ground), and the two edges of the comparator. -/
structure DCThreshold where
  /-- The element values that may vary, and their ranges. -/
  tol : ToleranceDecl
  /-- The parameter values at which the instance is the netlist itself. -/
  nominal : List ℚ
  /-- The supply node. -/
  supply : List Char
  /-- The node of the comparator input. -/
  pin : List Char
  /-- The return node of the supply and of the comparator. -/
  ret : List Char := ['0']
  /-- The edge at which a comparator that is off turns on. -/
  rising : SwitchEdge
  /-- The edge at which a comparator that is on turns off. -/
  falling : SwitchEdge

/-- **A computed crossing**: at the corner `θ` of the tolerance box, with the reference `vref` and
the pin current `pinCurrent`, the comparator input is at the reference when the supply is
`supply`. -/
structure Crossing where
  /-- The parameter values of the instance. -/
  θ : List ℚ
  /-- The reference voltage. -/
  vref : ℚ
  /-- The current into the comparator input. -/
  pinCurrent : ℚ
  /-- The supply voltage at the crossing. -/
  supply : ℚ
  deriving DecidableEq, Repr

namespace DCThreshold

variable (S : DCThreshold) (P : ParsedNetlist)

/-- The port between a named node and the return node. -/
@[expose] def port (n : List Char) : Port :=
  ⟨nodeIndex P.nodeNames n, nodeIndex P.nodeNames S.ret⟩

/-- The DC port behaviour of the instance at `θ`: the supply and input voltages are `V 0` and
`V 1`, the currents that enter the network at the supply and at the input are `I 0` and `I 1`. So
the comparator draws `-I 1`. -/
@[expose] def Behavior (θ : List ℚ) (V I : Fin 2 → ℝ) : Prop :=
  (S.tol.substitute θ P).netlist.DCPortBehavior ![S.port P S.supply, S.port P S.pin] 0 V I

/-- The crossing form of the instance at `θ`. -/
@[expose] def form (θ : List ℚ) : Netlist.CrossingForm :=
  (S.tol.substitute θ P).netlist.crossingForm (S.port P S.supply) (S.port P S.pin)

/-- **The structural check**: the declaration is attached to the netlist, with at most one element
per parameter; the netlist, the ports and the ranges are well formed; and at every corner the
determinant has the sign it has at the nominal values, and the supply increases with the input
voltage. -/
@[expose] def wellPosed : Bool :=
  decide (S.tol.Declared P S.nominal) && S.tol.all (fun t => decide (t.elems.length ≤ 1)) &&
    P.netlist.check && (S.port P S.supply).check P.netlist && (S.port P S.pin).check P.netlist &&
    [S.rising, S.falling].all
      (fun e => decide (e.refLo ≤ e.refHi) && decide (e.pinLo ≤ e.pinHi)) &&
    S.tol.corners.all fun θ =>
      decide (0 < (S.form P S.nominal).det * (S.form P θ).det) && decide (0 < (S.form P θ).perRef)

/-- The crossings of the edge `e` at the corners of the tolerance box and of the ranges of `e`.
The least and the greatest supply among them are the exact ends of the crossing band
(`violations_eq_nil_iff`). -/
@[expose] def crossings (e : SwitchEdge) : List Crossing :=
  S.tol.corners.flatMap fun θ =>
    let f := S.form P θ
    [(e.refLo, e.pinLo), (e.refLo, e.pinHi), (e.refHi, e.pinLo), (e.refHi, e.pinHi)].map fun q =>
      ⟨θ, q.1, q.2, f.perRef * q.1 + f.perPin * q.2 + f.offset⟩

/-- The crossings of the edge `e` outside its required supply band. -/
@[expose] def violations (e : SwitchEdge) : List Crossing :=
  (S.crossings P e).filter fun w =>
    !(decide (e.supplyLo ≤ w.supply) && decide (w.supply ≤ e.supplyHi))

/-- **The threshold check**: the data are well posed and no corner crossing of either edge
violates its band. -/
@[expose] def check : Bool :=
  S.wellPosed P && (S.violations P S.rising).isEmpty && (S.violations P S.falling).isEmpty

variable {S P}

private theorem wellPosed_iff : S.wellPosed P = true ↔
    S.tol.Declared P S.nominal ∧ (∀ t ∈ S.tol, t.elems.length ≤ 1) ∧ P.netlist.check = true ∧
      (S.port P S.supply).check P.netlist = true ∧ (S.port P S.pin).check P.netlist = true ∧
      (∀ e ∈ [S.rising, S.falling], e.refLo ≤ e.refHi ∧ e.pinLo ≤ e.pinHi) ∧
      ∀ θ ∈ S.tol.corners, 0 < (S.form P S.nominal).det * (S.form P θ).det ∧
        0 < (S.form P θ).perRef := by
  simp only [wellPosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- The crossing determinant of the instance at `θ`. -/
private noncomputable def detAt (S : DCThreshold) (P : ParsedNetlist) (v i s k : ℚ)
    (θ : List ℚ) : ℚ :=
  (S.tol.substitute θ P).netlist.crossDet (S.port P S.supply) (S.port P S.pin) v i s k

private theorem form_eq (θ : List ℚ) : S.form P θ =
    ⟨detAt S P 0 0 0 1 θ, -detAt S P 1 0 0 0 θ / detAt S P 0 0 0 1 θ,
      -detAt S P 0 1 0 0 θ / detAt S P 0 0 0 1 θ, -detAt S P 0 0 1 0 θ / detAt S P 0 0 0 1 θ⟩ :=
  Netlist.crossingForm_eq

/-- **Corners decide linear conditions on the crossing form**: if `d ≠ 0` has a fixed sign at the
corners, a condition `α a + β b + γ c + δ > 0` (or `≥ 0`) on the coefficients `a`, `b`, `c` of the
form holds on the whole box when it holds at the corners. -/
private theorem forall_admits {T : Set ℚ} (hT : Convex ℚ T)
    (hpos : ∀ x y : ℚ, 0 < x → (x * y ∈ T ↔ y ∈ T)) (hw : S.wellPosed P = true) (α β γ δ : ℚ)
    (hc : ∀ θ ∈ S.tol.corners, α * (S.form P θ).perRef + β * (S.form P θ).perPin +
      γ * (S.form P θ).offset + δ ∈ T)
    {θ : List ℚ} (hθ : S.tol.Admits θ) :
    0 < (S.form P S.nominal).det * (S.form P θ).det ∧
      α * (S.form P θ).perRef + β * (S.form P θ).perPin + γ * (S.form P θ).offset + δ ∈ T := by
  obtain ⟨hD, h1, -, -, -, -, hcor⟩ := wellPosed_iff.1 hw
  have haff (v i s k : ℚ) : ToleranceDecl.CoordAffine (detAt S P v i s k) :=
    ToleranceDecl.coordAffine_crossDet h1 (fun n hn => by
      obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hn
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      exact ((hD.2.2.1 t ht).2.2 _ he).2.1) _ _ v i s k
  set d₀ := (S.form P S.nominal).det
  have hfd (θ : List ℚ) : (S.form P θ).det = detAt S P 0 0 0 1 θ := by rw [form_eq]
  have hdet : 0 < d₀ * (S.form P θ).det := hfd θ ▸
    ToleranceDecl.mem_of_forall_corner (convex_Ioi (0 : ℚ))
      (g := fun θ => d₀ * detAt S P 0 0 0 1 θ)
      (fun pre post x => by simp only [haff 0 0 0 1 pre post x]; ring)
      (fun θ hθ => hfd θ ▸ (hcor θ hθ).1) hθ
  refine ⟨hdet, ?_⟩
  -- The condition times `d₀ d` is a combination of the four determinants.
  have hg (θ : List ℚ) (h : 0 < d₀ * (S.form P θ).det) :
      d₀ * (-(α * detAt S P 1 0 0 0 θ + β * detAt S P 0 1 0 0 θ + γ * detAt S P 0 0 1 0 θ) +
        δ * detAt S P 0 0 0 1 θ) = d₀ * (S.form P θ).det * (α * (S.form P θ).perRef +
          β * (S.form P θ).perPin + γ * (S.form P θ).offset + δ) := by
    have hd : (S.form P θ).det ≠ 0 := fun h0 => by simp [h0] at h
    simp only [form_eq] at hd ⊢
    field_simp
    ring
  rw [← hpos _ _ hdet, ← hg θ hdet]
  refine ToleranceDecl.mem_of_forall_corner hT (g := fun θ => d₀ * (-(α * detAt S P 1 0 0 0 θ +
    β * detAt S P 0 1 0 0 θ + γ * detAt S P 0 0 1 0 θ) + δ * detAt S P 0 0 0 1 θ))
    (fun pre post x => ?_) (fun θ hθ => ?_) hθ
  · simp only [haff _ _ _ _ pre post x]
    ring
  · have h := (hcor θ hθ).1
    simp only [hg θ h, hpos _ _ h, hc θ hθ]

/-- The operating points of an admitted instance, through its crossing form. -/
private theorem behavior_spec (hw : S.wellPosed P = true) {θ : List ℚ} (hθ : S.tol.Admits θ) :
    0 < (S.form P θ).perRef ∧
      (∀ V I, S.Behavior P θ V I → V 0 =
        (S.form P θ).perRef * V 1 + (S.form P θ).perPin * -I 1 + (S.form P θ).offset) ∧
      ∀ v i : ℝ, ∃ I₀, S.Behavior P θ
        ![(S.form P θ).perRef * v + (S.form P θ).perPin * i + (S.form P θ).offset, v]
        ![I₀, -i] := by
  obtain ⟨hD, -, hP, hs, hp, -, hcor⟩ := wellPosed_iff.1 hw
  obtain ⟨hd, ha⟩ := forall_admits (convex_Ioi (0 : ℚ)) (fun x y hx => mul_pos_iff_of_pos_left hx)
    hw 1 0 0 0 (fun θ hθ => by simpa using (hcor θ hθ).2) hθ
  exact ⟨by simpa using ha, Netlist.crossingForm_spec (ToleranceDecl.substitute_check hP hD hθ)
    hs hp fun h0 => by
      change (S.form P θ).det = 0 at h0
      simp [h0] at hd⟩

/-- An affine function of two variables is at most `M` on a rectangle if it is at its corners. -/
private theorem affine_le_of_corners {a b c v v₁ v₂ i i₁ i₂ M : ℝ} (hv : v ∈ Icc v₁ v₂)
    (hi : i ∈ Icc i₁ i₂) (h₁ : a * v₁ + b * i₁ + c ≤ M) (h₂ : a * v₁ + b * i₂ + c ≤ M)
    (h₃ : a * v₂ + b * i₁ + c ≤ M) (h₄ : a * v₂ + b * i₂ + c ≤ M) : a * v + b * i + c ≤ M := by
  have ha : a * v ≤ a * v₁ ∨ a * v ≤ a * v₂ := (le_total 0 a).symm.imp
    (mul_le_mul_of_nonpos_left hv.1) (mul_le_mul_of_nonneg_left hv.2)
  have hb : b * i ≤ b * i₁ ∨ b * i ≤ b * i₂ := (le_total 0 b).symm.imp
    (mul_le_mul_of_nonpos_left hi.1) (mul_le_mul_of_nonneg_left hi.2)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith

private theorem mem_crossings {e : SwitchEdge} {θ : List ℚ} (hθ : θ ∈ S.tol.corners) {v i : ℚ}
    (hv : v = e.refLo ∨ v = e.refHi) (hi : i = e.pinLo ∨ i = e.pinHi) :
    (⟨θ, v, i, (S.form P θ).perRef * v + (S.form P θ).perPin * i +
      (S.form P θ).offset⟩ : Crossing) ∈ S.crossings P e := by
  refine List.mem_flatMap.2 ⟨θ, hθ, List.mem_map.2 ⟨(v, i), ?_, rfl⟩⟩
  rcases hv with rfl | rfl <;> rcases hi with rfl | rfl <;> simp

/-- **The crossing band**: if no corner crossing violates the band of the edge `e`, the crossing
supply of every admitted instance, reference and pin current lies in the band. -/
private theorem supply_mem_of_violations (hw : S.wellPosed P = true) {e : SwitchEdge}
    (he : S.violations P e = []) {θ : List ℚ} (hθ : S.tol.Admits θ) {v i : ℝ}
    (h : e.Admits v i) :
    (S.form P θ).perRef * v + (S.form P θ).perPin * i + (S.form P θ).offset ∈
      Icc (e.supplyLo : ℝ) e.supplyHi := by
  have hc {θ : List ℚ} (hθ : θ ∈ S.tol.corners) {v i : ℚ} (hv : v = e.refLo ∨ v = e.refHi)
      (hi : i = e.pinLo ∨ i = e.pinHi) := by
    have := List.filter_eq_nil_iff.1 he _ (mem_crossings (P := P) hθ hv hi)
    simpa only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq]
      using this
  have hnn : ∀ x y : ℚ, 0 < x → (x * y ∈ Ici (0 : ℚ) ↔ y ∈ Ici (0 : ℚ)) :=
    fun x y hx => mul_nonneg_iff_of_pos_left hx
  have key {v i : ℚ} (hv : v = e.refLo ∨ v = e.refHi) (hi : i = e.pinLo ∨ i = e.pinHi) :
      e.supplyLo ≤ (S.form P θ).perRef * v + (S.form P θ).perPin * i + (S.form P θ).offset ∧
        (S.form P θ).perRef * v + (S.form P θ).perPin * i + (S.form P θ).offset ≤ e.supplyHi := by
    have h₁ := (forall_admits (convex_Ici 0) hnn hw v i 1 (-e.supplyLo) (fun θ hθ => by
      rw [mem_Ici]; linarith [(hc hθ hv hi).1]) hθ).2
    have h₂ := (forall_admits (convex_Ici 0) hnn hw (-v) (-i) (-1) e.supplyHi (fun θ hθ => by
      rw [mem_Ici]; linarith [(hc hθ hv hi).2]) hθ).2
    rw [mem_Ici] at h₁ h₂
    constructor <;> linarith
  have k₁ := key (.inl rfl) (.inl rfl)
  have k₂ := key (.inl rfl) (.inr rfl)
  have k₃ := key (.inr rfl) (.inl rfl)
  have k₄ := key (.inr rfl) (.inr rfl)
  constructor
  · have := affine_le_of_corners (a := -(S.form P θ).perRef) (b := -(S.form P θ).perPin)
      (c := -(S.form P θ).offset) (M := -e.supplyLo) h.1 h.2 (by cast_linarith [k₁.1])
      (by cast_linarith [k₂.1]) (by cast_linarith [k₃.1]) (by cast_linarith [k₄.1])
    linarith
  · exact affine_le_of_corners h.1 h.2 (by exact_mod_cast k₁.2) (by exact_mod_cast k₂.2)
      (by exact_mod_cast k₃.2) (by exact_mod_cast k₄.2)

/-- **A reported violation is real**: `w` is an admitted instance with an admitted reference and
pin current, it has an operating point whose comparator input is exactly at the reference, and the
supply there is outside the required band. -/
theorem exists_of_mem_violations (hw : S.wellPosed P = true) {e : SwitchEdge}
    (he : e ∈ [S.rising, S.falling]) {w : Crossing} (h : w ∈ S.violations P e) :
    S.tol.Admits w.θ ∧ e.Admits w.vref w.pinCurrent ∧
      (∃ I₀, S.Behavior P w.θ ![w.supply, w.vref] ![I₀, -w.pinCurrent]) ∧
      (w.supply : ℝ) ∉ Icc (e.supplyLo : ℝ) e.supplyHi := by
  obtain ⟨hD, -, -, -, -, hr, -⟩ := wellPosed_iff.1 hw
  obtain ⟨hv, hi⟩ := hr e he
  obtain ⟨hm, hb⟩ := List.mem_filter.1 h
  obtain ⟨θ, hθ, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨⟨v, i⟩, hq, rfl⟩ := List.mem_map.1 hm
  have hθ' := ToleranceDecl.admits_of_mem_corners (fun t ht => (hD.2.2.1 t ht).2.1) hθ
  refine ⟨hθ', ?_, ?_, fun hin => ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [SwitchEdge.Admits, hv, hi]
  · obtain ⟨I₀, hI⟩ := (behavior_spec hw hθ').2.2 v i
    exact ⟨I₀, by push_cast; exact hI⟩
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hb
    exact hb.elim (fun h => h (by exact_mod_cast hin.1)) fun h => h (by exact_mod_cast hin.2)

/-- **The check of an edge is exact**: there is no violation exactly when, at every operating point
of every admitted instance with the comparator input at an admitted reference and an admitted pin
current, the supply is in the required band. -/
theorem violations_eq_nil_iff (hw : S.wellPosed P = true) {e : SwitchEdge}
    (he : e ∈ [S.rising, S.falling]) :
    S.violations P e = [] ↔ ∀ θ, S.tol.Admits θ → ∀ V I, S.Behavior P θ V I →
      e.Admits (V 1) (-I 1) → V 0 ∈ Icc (e.supplyLo : ℝ) e.supplyHi := by
  refine ⟨fun h θ hθ V I hb ha => ?_, fun h => List.eq_nil_iff_forall_not_mem.2 fun w hm => ?_⟩
  · rw [(behavior_spec hw hθ).2.1 V I hb]
    exact supply_mem_of_violations hw h hθ ha
  · obtain ⟨hθ, ha, ⟨I₀, hb⟩, hn⟩ := exists_of_mem_violations hw he hm
    exact hn (h _ hθ _ _ hb (by simpa using ha))

/-- **An accepted check decides the comparator.** At every operating point of every admitted
instance of the netlist, with supply `V 0`, comparator input `V 1` and pin current `-I 1`:

* for every admitted rising reference `vr`, the supply is in the rising band if the input is at
  `vr`; an off comparator turns on if the supply is at least the upper end of the band, and does
  not if it is below the lower end;
* for every admitted falling reference `vf`, the supply is in the falling band if the input is at
  `vf`; an on comparator turns off if the supply is at most the lower end of the band, and does
  not if it is above the upper end. -/
theorem switches_of_check (h : S.check P = true) {θ : List ℚ} (hθ : S.tol.Admits θ)
    {V I : Fin 2 → ℝ} (hb : S.Behavior P θ V I) :
    (∀ vr, S.rising.Admits vr (-I 1) →
      (V 1 = vr → V 0 ∈ Icc (S.rising.supplyLo : ℝ) S.rising.supplyHi) ∧
      (S.rising.supplyHi ≤ V 0 → TurnsOn vr (V 1)) ∧
      (V 0 < S.rising.supplyLo → ¬ TurnsOn vr (V 1))) ∧
    (∀ vf, S.falling.Admits vf (-I 1) →
      (V 1 = vf → V 0 ∈ Icc (S.falling.supplyLo : ℝ) S.falling.supplyHi) ∧
      (V 0 ≤ S.falling.supplyLo → TurnsOff vf (V 1)) ∧
      (S.falling.supplyHi < V 0 → ¬ TurnsOff vf (V 1))) := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hw, hr⟩, hf⟩ := h
  obtain ⟨ha, hV, -⟩ := behavior_spec hw hθ
  have ha : (0 : ℝ) < (S.form P θ).perRef := by exact_mod_cast ha
  have hV := hV V I hb
  constructor
  · intro v hv
    obtain ⟨h₁, h₂⟩ := supply_mem_of_violations hw hr hθ hv
    refine ⟨fun e => by rw [hV, e]; exact ⟨h₁, h₂⟩, fun h => ?_, fun h hle => ?_⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · have := mul_le_mul_of_nonneg_left hle ha.le
      linarith
  · intro v hv
    obtain ⟨h₁, h₂⟩ := supply_mem_of_violations hw hf hθ hv
    refine ⟨fun e => by rw [hV, e]; exact ⟨h₁, h₂⟩, fun h => ?_, fun h hle => ?_⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · have := mul_le_mul_of_nonneg_left hle ha.le
      linarith

end DCThreshold

end Text

end Cslib.Electrical
