/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.BivariateCoeffs
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
public import CslibFrontier.Foundations.Data.Code.RothRuckenstein
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable polynomial-time Roth–Ruckenstein bivariate root-finding over `FieldOps`

This module implements executable breadth-first Roth–Ruckenstein bivariate root-finding
[RothRuckenstein2000] over an arbitrary represented field `ops : Cslib.FieldOps α`. Bivariate
coefficient tables `List (List α)` are decoded by the shared `Cslib.FieldOps.bivariateOfCoeffs`.

## Main definitions

* `Cslib.FieldOps.rrLevels`, `Cslib.FieldOps.rrRoots`: breadth-first frontier and root list over
  a candidate list `enum : List α`, built from the list primitives `isZero`, `rowIsZero`,
  `bivIsZero`, `evalZeroPoly`, `maxRowLen`, `xVal`, `stripX`, `shiftYStep`, `shiftY`, `rrStep`.
* `Cslib.FieldOps.nodeEnum`: canonical candidate list `ops.node 0, ..., ops.node (q - 1)`.
* `Cslib.FieldOps.encCoeffTable`: `encList (encList encα)` encoding of coefficient tables.

## Main results

* `Cslib.FieldOps.Lawful.rrLevels_map`, `Cslib.FieldOps.Lawful.rrRoots_map`: exact correspondence
  with `Cslib.Code.RothRuckenstein.{rrLevels, rrRoots}`.
* `Cslib.FieldOps.Lawful.length_rrLevels_le`, `Cslib.FieldOps.Lawful.length_rrRoots_le`: frontier
  and output bounds by the `Y`-degree.
* `Cslib.FieldOps.Lawful.eval_eq_zero_of_mem_rrRoots` (unconditional soundness),
  `Cslib.FieldOps.Lawful.mem_rrRoots_iff`, and
  `Cslib.FieldOps.Lawful.exists_mem_rrRoots_of_eval_eq_zero` (completeness for exhaustive `enum`).
* `Cslib.FieldOps.IsPolyTime.rrLevels`, `.rrRoots`, `.rrRootsNodeEnum`: compositional
  polynomial-time certificates.
* `Cslib.FieldOps.zmodBinOps_rrRoots_isPolyTime`: binary prime-modulus instantiation for `ZMod p`
  over `encCoeffTable encNat` with unary `p` and `k` (#13700).

## References

* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
-/

public section

namespace Cslib.FieldOps

open Polynomial Turing.MultiTapeTM
open scoped Polynomial.Bivariate

section Definitions

variable {α : Type}

/-- Maximum row length among the coefficient lists of `Q`. -/
@[expose] def maxRowLen (Q : List (List α)) : ℕ :=
  Q.foldl (fun m r => max m r.length) 0

/-- Test whether `a : α` represents zero modulo `ops.norm`. -/
@[expose] def isZero (ops : FieldOps α) [DecidableEq α] (a : α) : Bool :=
  decide (ops.norm a = ops.norm ops.zero)

/-- Test whether every entry of a coefficient row `r : List α` represents zero. -/
@[expose] def rowIsZero (ops : FieldOps α) [DecidableEq α] (r : List α) : Bool :=
  r.all ops.isZero

/-- Test whether every entry of a bivariate coefficient table `Q : List (List α)` represents
zero. -/
@[expose] def bivIsZero (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : Bool :=
  Q.all ops.rowIsZero

/-- Coefficient list of the `X = 0` specialization `Q(0, Y)` obtained by reading each row's
constant term. -/
@[expose] def evalZeroPoly (ops : FieldOps α) (Q : List (List α)) : List α :=
  Q.map fun r => r.headD ops.zero

/-- Maximum common power of `X` dividing every row of `Q` (or `0` when `Q` represents zero). -/
@[expose] def xVal (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : ℕ :=
  ((List.range (maxRowLen Q)).find? fun i =>
    Q.any fun row => !ops.isZero (row.getD i ops.zero)).getD 0

/-- Strip the common power `X ^ (ops.xVal Q)` from every row of `Q`. -/
@[expose] def stripX (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : List (List α) :=
  let d := ops.xVal Q
  Q.map (·.drop d)

/-- Single Horner step for `Q(X, β + X * Y₁)`: computes `c(X) + (β + X * Y₁) * R(X, Y₁)`. -/
@[expose] def shiftYStep (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) : List (List α) :=
  ops.padd c (ops.psmul β (R.getD 0 [])) ::
    (List.range R.length).map fun j =>
      ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])

/-- Compute the bivariate Roth–Ruckenstein shift `Q(X, β + X * Y₁)` over `ops`. -/
@[expose] def shiftY (ops : FieldOps α) (Q : List (List α)) (β : α) : List (List α) :=
  Q.reverse.foldl (fun R c => ops.shiftYStep β c R) []

/-- Single breadth-first Roth–Ruckenstein frontier expansion step over candidate elements
`enum : List α`. -/
@[expose] def rrStep (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (L : List (List α × List (List α))) : List (List α × List (List α)) :=
  L.flatMap fun p =>
    (enum.filter fun β => ops.isZero (ops.peval (ops.evalZeroPoly p.2) β)).map fun β =>
      (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))

/-- Iterated `k`-step breadth-first Roth–Ruckenstein frontier `(prefix, Q_s)` over `ops`. -/
@[expose] def rrLevels (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (Q : List (List α)) (k : ℕ) : List (List α × List (List α)) :=
  (ops.rrStep enum)^[k] (if ops.bivIsZero Q then [] else [([], ops.stripX Q)])

/-- Breadth-first Roth–Ruckenstein root-finding over `ops`, returning ascending coefficient lists
of length `k` for roots `P` of `Q(X, P(X)) = 0` with coefficients in `enum`. -/
@[expose] def rrRoots (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (Q : List (List α)) (k : ℕ) : List (List α) :=
  ((ops.rrLevels enum Q k).filter fun p => ops.rowIsZero (p.2.getD 0 [])).map Prod.fst

/-- Canonical enumeration of the first `q` field nodes `ops.node 0, ..., ops.node (q - 1)`. -/
@[expose] def nodeEnum (ops : FieldOps α) (q : ℕ) : List α :=
  (List.range q).map ops.node

end Definitions

section ListStructural

variable {α : Type}

private theorem le_maxRowLen_of_mem {Q : List (List α)} {r : List α} (hr : r ∈ Q) :
    r.length ≤ maxRowLen Q := by
  have hgen : ∀ (l : List (List α)) (m : ℕ),
      (r ∈ l → r.length ≤ l.foldl (fun acc row => max acc row.length) m) ∧
        m ≤ l.foldl (fun acc row => max acc row.length) m := by
    intro l
    induction l with
    | nil =>
      intro m
      exact ⟨fun h => absurd h List.not_mem_nil, le_rfl⟩
    | cons x xs ih =>
      intro m
      refine ⟨fun h => ?_, (le_max_left m x.length).trans (ih (max m x.length)).2⟩
      rcases List.mem_cons.mp h with rfl | hxs
      · exact (le_max_right m r.length).trans (ih (max m r.length)).2
      · exact (ih (max m x.length)).1 hxs
  exact (hgen Q 0).1 hr

private theorem maxRowLen_le {Q : List (List α)} {B : ℕ}
    (hB : ∀ r ∈ Q, r.length ≤ B) : maxRowLen Q ≤ B :=
  Q.foldlRecOn (motive := fun m => m ≤ B) _ (Nat.zero_le B) fun _ hm x hx =>
    max_le hm (hB x hx)

private theorem length_shiftYStep (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) : (ops.shiftYStep β c R).length = R.length + 1 := by
  simp only [shiftYStep, List.length_cons, List.length_map, List.length_range]

private theorem length_getD_le {R : List (List α)} {m : ℕ} (hR : ∀ r ∈ R, r.length ≤ m)
    (j : ℕ) : (R.getD j []).length ≤ m := by
  rcases lt_or_ge j R.length with hj | hj
  · exact List.getD_eq_getElem R [] hj ▸ hR _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]
    exact Nat.zero_le m

/-- Rows of `ops.shiftYStep β c R` grow by at most one coefficient, and every entry is an
`ops.add` output. -/
private theorem rows_shiftYStep (ops : FieldOps α) (β : α) {c : List α} {R : List (List α)}
    {m : ℕ} {P : α → Prop} (hadd : ∀ u v, P (ops.add u v)) (hc : c.length ≤ m + 1)
    (hR : ∀ r ∈ R, r.length ≤ m) :
    ∀ r ∈ ops.shiftYStep β c R, r.length ≤ m + 1 ∧ ∀ a ∈ r, P a := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨?_, fun a ha => ops.mem_padd_closed hadd _ _ ha⟩
    have := length_getD_le hR 0
    simp only [length_padd, length_psmul]
    omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨?_, fun a ha => ops.mem_padd_closed hadd _ _ ha⟩
    have := length_getD_le hR j
    have := length_getD_le hR (j + 1)
    simp only [length_padd, length_psmul, List.length_cons]
    omega

/-- `ops.shiftY Q β` keeps the row count of `Q`, grows rows by at most `Q.length`, and consists of
`ops.add` outputs. -/
private theorem rows_shiftY (ops : FieldOps α) (β : α) {P : α → Prop}
    (hadd : ∀ u v, P (ops.add u v)) {m : ℕ} {Q : List (List α)} (hQ : ∀ r ∈ Q, r.length ≤ m) :
    (ops.shiftY Q β).length = Q.length ∧
      ∀ r ∈ ops.shiftY Q β, r.length ≤ m + Q.length ∧ ∀ a ∈ r, P a := by
  rw [shiftY, List.foldl_reverse]
  induction Q with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hlen, hrows⟩ := ih fun r hr => hQ r (List.mem_cons_of_mem c hr)
    have hc := hQ c List.mem_cons_self
    refine ⟨by rw [List.foldr_cons, length_shiftYStep, hlen, List.length_cons], fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := rows_shiftYStep ops β (m := m + cs.length) hadd (by omega)
      (fun r hr => (hrows r hr).1) r hr
    exact ⟨by simpa only [List.length_cons, ← Nat.add_assoc] using h1, h2⟩

private theorem rows_stripX [DecidableEq α] (ops : FieldOps α) (T : List (List α)) {m : ℕ}
    {P : α → Prop} (hT : ∀ r ∈ T, r.length ≤ m ∧ ∀ a ∈ r, P a) :
    ∀ r ∈ ops.stripX T, r.length ≤ m ∧ ∀ a ∈ r, P a := by
  simp only [stripX, List.mem_map]
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨(List.length_drop ..).trans_le ((Nat.sub_le _ _).trans (hT r hr).1),
    fun a ha => (hT r hr).2 a (List.mem_of_mem_drop ha)⟩

end ListStructural

section RingAlgebraic

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F}

namespace RingLawful

private theorem ofCoeffList_evalZeroPoly (h : ops.RingLawful toField) (Q : List (List α)) :
    ofCoeffList ((ops.evalZeroPoly Q).map toField) =
      Cslib.Code.RothRuckenstein.evalZeroPoly (bivariateOfCoeffs toField Q) := by
  ext j
  rw [Cslib.Code.RothRuckenstein.coeff_evalZeroPoly,
    coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero,
    coeff_ofCoeffList, evalZeroPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map]
  cases hqj : Q[j]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.getD_eq_getElem?_getD, hqj,
      List.getElem?_nil, h.toRing_zero]
  | some r =>
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hqj]
    cases r with
    | nil =>
      simp only [List.headD_nil, List.getElem?_nil, Option.getD_none, h.toRing_zero]
    | cons a t =>
      simp only [List.headD_cons, List.getElem?_cons_zero, Option.getD_some]

private theorem bivariateOfCoeffs_shiftYStep (h : ops.RingLawful toField) (β : α) (c : List α)
    (R : List (List α)) :
    bivariateOfCoeffs toField (ops.shiftYStep β c R) =
      C (ofCoeffList (c.map toField)) +
        (C (C (toField β)) + C X * Y) * bivariateOfCoeffs toField R := by
  ext : 1
  refine Finsupp.ext fun j => ?_
  rw [coeff_bivariateOfCoeffs, coeff_add, coeff_C, add_mul, coeff_add, coeff_C_mul, mul_assoc,
    coeff_C_mul, shiftYStep]
  cases j with
  | zero =>
    have hX0 : (Y * bivariateOfCoeffs toField R).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    simp only [↓reduceIte, hX0, mul_zero, add_zero, List.getD_cons_zero, h.ofCoeffList_padd,
      h.ofCoeffList_psmul, coeff_bivariateOfCoeffs]
  | succ k =>
    have hXk : (Y * bivariateOfCoeffs toField R).coeff (k + 1) =
        (bivariateOfCoeffs toField R).coeff k :=
      Polynomial.coeff_X_mul _ _
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, hXk, List.getD_cons_succ]
    by_cases hk : k < R.length
    · have hlt : k < ((List.range R.length).map fun j =>
          ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])).length := by
        simp only [List.length_map, List.length_range]
        exact hk
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range, h.ofCoeffList_padd,
        h.ofCoeffList_psmul, coeff_bivariateOfCoeffs, coeff_bivariateOfCoeffs, List.map_cons,
        ofCoeffList_cons, h.toRing_zero, C_0, zero_add]
    · have hk' : R.length ≤ k := Nat.le_of_not_lt hk
      have hge : ((List.range R.length).map fun j =>
          ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])).length ≤ k := by
        simp only [List.length_map, List.length_range]
        exact hk'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, List.map_nil,
        ofCoeffList_nil, coeff_bivariateOfCoeffs, coeff_bivariateOfCoeffs,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk',
        List.getElem?_eq_none (Nat.le_succ_of_le hk')]
      simp only [Option.getD_none, List.map_nil, ofCoeffList_nil, mul_zero, add_zero]

private theorem bivariateOfCoeffs_shiftY (h : ops.RingLawful toField) (Q : List (List α))
    (β : α) :
    bivariateOfCoeffs toField (ops.shiftY Q β) =
      Cslib.Code.RothRuckenstein.shiftY (bivariateOfCoeffs toField Q) (toField β) := by
  rw [shiftY, List.foldl_reverse, Cslib.Code.RothRuckenstein.shiftY_eq_comp]
  induction Q with
  | nil => simp [bivariateOfCoeffs]
  | cons c cs ih =>
    rw [List.foldr_cons, h.bivariateOfCoeffs_shiftYStep, ih]
    simp only [bivariateOfCoeffs, List.map_cons, ofCoeffList_cons, add_comp, C_comp, mul_comp,
      X_comp]

end RingLawful

end RingAlgebraic

section FieldAlgebraic

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
variable {ops : FieldOps α} {toField : α → F} {q : ℕ}

namespace Lawful

private theorem isZero_eq_true_iff (h : ops.Lawful toField q) (a : α) :
    ops.isZero a = true ↔ toField a = 0 := by
  rw [isZero, decide_eq_true_eq, h.norm_eq_iff, h.toRing_zero]

private theorem rowIsZero_eq_true_iff (h : ops.Lawful toField q) (r : List α) :
    ops.rowIsZero r = true ↔ ofCoeffList (r.map toField) = 0 := by
  rw [rowIsZero, List.all_eq_true]
  constructor
  · intro hr
    ext i
    rw [coeff_ofCoeffList, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hi : r[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      exact (h.isZero_eq_true_iff a).mp (hr a (List.mem_of_getElem? hi))
  · intro hr a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hc := congrArg (fun p : F[X] => p.coeff i) hr
    have hilt : i < (r.map toField).length := by
      rw [List.length_map]
      exact hi
    rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ hilt, List.getElem_map, coeff_zero] at hc
    exact (h.isZero_eq_true_iff _).mpr hc

private theorem bivIsZero_eq_true_iff (h : ops.Lawful toField q) (Q : List (List α)) :
    ops.bivIsZero Q = true ↔ bivariateOfCoeffs toField Q = 0 := by
  rw [bivIsZero, List.all_eq_true]
  constructor
  · intro hQ
    ext : 1
    refine Finsupp.ext fun j => ?_
    rw [coeff_bivariateOfCoeffs, coeff_zero]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (h.rowIsZero_eq_true_iff _).mp (hQ _ (List.getElem_mem hj))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      simp only [Option.getD_none, List.map_nil, ofCoeffList_nil]
  · intro hQ r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have hc := congrArg (fun P : F[X][Y] => P.coeff j) hQ
    rw [coeff_bivariateOfCoeffs, List.getD_eq_getElem _ _ hj, coeff_zero] at hc
    exact (h.rowIsZero_eq_true_iff _).mpr hc

private theorem any_not_isZero_iff_exists_coeff_ne_zero (h : ops.Lawful toField q)
    (Q : List (List α)) (i : ℕ) :
    (Q.any fun row => !ops.isZero (row.getD i ops.zero)) = true ↔
      ∃ j, ((bivariateOfCoeffs toField Q).coeff j).coeff i ≠ 0 := by
  simp only [List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨row, hrow, hnz⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    refine ⟨j, ?_⟩
    rw [coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero, List.getD_eq_getElem _ _ hj]
    exact fun h0 => Bool.noConfusion (((h.isZero_eq_true_iff _).mpr h0).symm.trans hnz)
  · rintro ⟨j, hj⟩
    have hj_lt : j < Q.length := by
      by_contra hge
      rw [coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero,
        List.getD_eq_default _ _ (Nat.le_of_not_lt hge), List.getD_nil, h.toRing_zero] at hj
      exact hj rfl
    refine ⟨Q[j], List.getElem_mem hj_lt, ?_⟩
    rw [coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero,
      List.getD_eq_getElem _ _ hj_lt] at hj
    cases hiz : ops.isZero (Q[j].getD i ops.zero)
    · rfl
    · exact absurd ((h.isZero_eq_true_iff _).mp hiz) hj

private theorem xVal_eq (h : ops.Lawful toField q) (Q : List (List α)) :
    ops.xVal Q = Cslib.Code.RothRuckenstein.xVal (bivariateOfCoeffs toField Q) := by
  have hany := any_not_isZero_iff_exists_coeff_ne_zero h Q
  by_cases hQ : bivariateOfCoeffs toField Q = 0
  · rw [hQ, Cslib.Code.RothRuckenstein.xVal_zero, xVal,
      List.find?_range_eq_none.2 fun i _ => ?_, Option.getD_none]
    by_contra ha
    obtain ⟨j, hj⟩ := (hany i).mp (by simpa using ha)
    simp [hQ] at hj
  · set d := Cslib.Code.RothRuckenstein.xVal (bivariateOfCoeffs toField Q)
    have hd := (hany d).mpr (Cslib.Code.RothRuckenstein.exists_coeff_coeff_xVal_ne_zero hQ)
    obtain ⟨r, hr, hrz⟩ := List.any_eq_true.mp hd
    have hd_lt : d < r.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge),
        (h.isZero_eq_true_iff _).mpr h.toRing_zero] at hrz
      simp at hrz
    rw [xVal, List.find?_range_eq_some.2
      ⟨hd, List.mem_range.2 (hd_lt.trans_le (le_maxRowLen_of_mem hr)), fun i hi => ?_⟩,
      Option.getD_some]
    rw [Bool.not_eq_true']
    by_contra htr
    obtain ⟨j, hj⟩ := (hany i).mp (by simpa using htr)
    exact hj (Cslib.Code.RothRuckenstein.coeff_coeff_eq_zero_of_lt_xVal j hi)

private theorem bivariateOfCoeffs_stripX (h : ops.Lawful toField q) (Q : List (List α)) :
    bivariateOfCoeffs toField (ops.stripX Q) =
      Cslib.Code.RothRuckenstein.stripX (bivariateOfCoeffs toField Q) := by
  by_cases hQ : bivariateOfCoeffs toField Q = 0
  · have hQ_zero : ops.bivIsZero Q = true := (h.bivIsZero_eq_true_iff Q).mpr hQ
    have hst_zero : ops.bivIsZero (ops.stripX Q) = true := by
      refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun a ha => ?_
      obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp (List.all_eq_true.mp hQ_zero orig horig) a
        (List.mem_of_mem_drop ha)
    have hleft : bivariateOfCoeffs toField (ops.stripX Q) = 0 :=
      (h.bivIsZero_eq_true_iff _).mp hst_zero
    have hmul0 := Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX (bivariateOfCoeffs toField Q)
    rw [hQ, mul_eq_zero] at hmul0
    have hright : Cslib.Code.RothRuckenstein.stripX (bivariateOfCoeffs toField Q) = 0 := by
      rw [hQ]
      exact hmul0.resolve_left (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
    exact hleft.trans hright.symm
  · have hmul : C (X ^ ops.xVal Q) * bivariateOfCoeffs toField (ops.stripX Q) =
        bivariateOfCoeffs toField Q := by
      ext j i
      rw [coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hi
      · rw [coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero,
          coeff_coeff_bivariateOfCoeffs _ ops.zero h.toRing_zero]
        dsimp only [stripX]
        rw [List.getD_eq_getElem?_getD, @List.getD_eq_getElem?_getD _ (Q.map _), List.getElem?_map]
        cases hq : Q[j]? with
        | none =>
          simp only [Option.map_none, List.getElem?_nil, Option.getD_none,
            List.getD_eq_getElem?_getD, hq]
        | some r =>
          simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hq,
            List.getElem?_drop, Nat.add_sub_of_le hi]
      · rw [h.xVal_eq Q] at hi
        exact (Cslib.Code.RothRuckenstein.coeff_coeff_eq_zero_of_lt_xVal j
          (Nat.lt_of_not_le hi)).symm
    have hmul' : C (X ^ ops.xVal Q) *
        Cslib.Code.RothRuckenstein.stripX (bivariateOfCoeffs toField Q) =
          bivariateOfCoeffs toField Q := by
      rw [h.xVal_eq Q, Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX]
    exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (hmul.trans hmul'.symm)

/-- `ops.rrLevels` maps elementwise to `Cslib.Code.RothRuckenstein.rrLevels`. -/
theorem rrLevels_map [DecidableEq F] (h : ops.Lawful toField q) (enum : List α)
    (Q : List (List α)) (s : ℕ) :
    (ops.rrLevels enum Q s).map (fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)) =
      Cslib.Code.RothRuckenstein.rrLevels (enum.map toField) (bivariateOfCoeffs toField Q) s := by
  induction s with
  | zero =>
    rw [rrLevels, Function.iterate_zero, id_eq, Cslib.Code.RothRuckenstein.rrLevels_zero]
    by_cases hz : ops.bivIsZero Q = true
    · rw [ite_eq_left hz, ite_eq_left ((h.bivIsZero_eq_true_iff Q).mp hz)]
      rfl
    · have hne : bivariateOfCoeffs toField Q ≠ 0 := fun h0 =>
        hz ((h.bivIsZero_eq_true_iff Q).mpr h0)
      rw [ite_eq_right hz, ite_eq_right hne, List.map_singleton, List.map_nil,
        h.bivariateOfCoeffs_stripX Q]
  | succ s ih =>
    rw [rrLevels, Function.iterate_succ_apply', ← rrLevels,
      Cslib.Code.RothRuckenstein.rrLevels_succ, ← ih, rrStep, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.map_map]
    have hpred : ∀ β, ops.isZero (ops.peval (ops.evalZeroPoly p.2) β) =
        decide ((Cslib.Code.RothRuckenstein.evalZeroPoly (bivariateOfCoeffs toField p.2)).eval
          (toField β) = 0) := fun β => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, h.isZero_eq_true_iff, h.toRingLawful.toRing_peval,
        h.toRingLawful.ofCoeffList_evalZeroPoly]
    have hact : ∀ β, (fun x : List α × List (List α) =>
          (x.1.map toField, bivariateOfCoeffs toField x.2))
          (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β)) =
        (p.1.map toField ++ [toField β],
          Cslib.Code.RothRuckenstein.stripX
            (Cslib.Code.RothRuckenstein.shiftY (bivariateOfCoeffs toField p.2) (toField β))) :=
      fun β => by
        simp only [List.map_append, List.map_singleton, h.bivariateOfCoeffs_stripX,
          h.toRingLawful.bivariateOfCoeffs_shiftY]
    clear hp ih
    induction enum with
    | nil => rfl
    | cons β bs ihb =>
      rw [List.filter_cons, List.map_cons, List.filter_cons, hpred β]
      cases decide ((Cslib.Code.RothRuckenstein.evalZeroPoly (bivariateOfCoeffs toField p.2)).eval
          (toField β) = 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, ihb]
      · simp only [↓reduceIte, List.map_cons, Function.comp_apply, hact β, ihb]

/-- `ops.rrRoots` maps elementwise to `Cslib.Code.RothRuckenstein.rrRoots`. -/
theorem rrRoots_map [DecidableEq F] (h : ops.Lawful toField q) (enum : List α)
    (Q : List (List α)) (k : ℕ) :
    (ops.rrRoots enum Q k).map (List.map toField) =
      Cslib.Code.RothRuckenstein.rrRoots (enum.map toField) (bivariateOfCoeffs toField Q) k := by
  rw [rrRoots, Cslib.Code.RothRuckenstein.rrRoots_eq, ← h.rrLevels_map enum Q k]
  have hfilter : ∀ (L : List (List α × List (List α))),
      ((L.filter fun p => ops.rowIsZero (p.2.getD 0 [])).map Prod.fst).map (List.map toField) =
        ((L.map fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)).filter fun p =>
          decide (p.2.coeff 0 = 0)).map Prod.fst := by
    intro L
    induction L with
    | nil => rfl
    | cons p ps ihp =>
      have heq : ops.rowIsZero (p.2.getD 0 []) =
          decide ((bivariateOfCoeffs toField p.2).coeff 0 = 0) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, h.rowIsZero_eq_true_iff, coeff_bivariateOfCoeffs]
      simp only [List.filter_cons, List.map_cons, heq]
      split_ifs <;> simp only [List.map_cons, ihp]
  exact hfilter _

/-- Frontier-size bound: at every step `s ≥ 1`,
`(ops.rrLevels enum Q s).length ≤ (bivariateOfCoeffs toField Q).natDegree`. -/
theorem length_rrLevels_le (h : ops.Lawful toField q) {enum : List α}
    (hnodup : (enum.map toField).Nodup) (Q : List (List α)) {s : ℕ} (hs : 1 ≤ s) :
    (ops.rrLevels enum Q s).length ≤ (bivariateOfCoeffs toField Q).natDegree := by
  classical
  rw [← List.length_map (f := fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)),
    h.rrLevels_map enum Q s]
  exact Cslib.Code.RothRuckenstein.length_rrLevels_le hnodup _ hs

/-- Output list-size bound: when `enum.map toField` is duplicate-free, `ops.rrRoots enum Q k`
contains at most `(bivariateOfCoeffs toField Q).natDegree` candidate roots. -/
theorem length_rrRoots_le (h : ops.Lawful toField q) {enum : List α}
    (hnodup : (enum.map toField).Nodup) (Q : List (List α)) (k : ℕ) :
    (ops.rrRoots enum Q k).length ≤ (bivariateOfCoeffs toField Q).natDegree := by
  classical
  rw [← List.length_map (f := List.map toField), h.rrRoots_map enum Q k]
  exact Cslib.Code.RothRuckenstein.length_rrRoots_le hnodup _ k

/-- **Unconditional soundness of `ops.rrRoots`**: every `cs ∈ ops.rrRoots enum Q k` has
length `k` and represents `P = ofCoeffList (cs.map toField)` of degree `< k` satisfying
`(bivariateOfCoeffs toField Q).eval P = 0`. -/
theorem eval_eq_zero_of_mem_rrRoots (h : ops.Lawful toField q) {enum : List α}
    {Q : List (List α)} {k : ℕ} {cs : List α} (hcs : cs ∈ ops.rrRoots enum Q k) :
    cs.length = k ∧
      (ofCoeffList (cs.map toField)).degree < k ∧
      (bivariateOfCoeffs toField Q).eval (ofCoeffList (cs.map toField)) = 0 := by
  classical
  have hmem : cs.map toField ∈ Cslib.Code.RothRuckenstein.rrRoots (enum.map toField)
      (bivariateOfCoeffs toField Q) k := by
    rw [← h.rrRoots_map enum Q k]
    exact List.mem_map_of_mem hcs
  obtain ⟨hlen, heval⟩ := Cslib.Code.RothRuckenstein.eval_eq_zero_of_mem_rrRoots hmem
  rw [List.length_map] at hlen
  rw [Cslib.Code.RothRuckenstein.polyOfCoeffs_eq_ofCoeffList] at heval
  exact ⟨hlen, (degree_ofCoeffList_lt _).trans_le (by rw [List.length_map, hlen]), heval⟩

/-- **Soundness and completeness of `ops.rrRoots`** over any exhaustive candidate list `enum`:
`cs.map toField` appears in `(ops.rrRoots enum Q k).map (List.map toField)` iff `cs.length = k`
and `(bivariateOfCoeffs toField Q).eval (ofCoeffList (cs.map toField)) = 0`. -/
theorem mem_rrRoots_iff (h : ops.Lawful toField q) {enum : List α}
    (hfull : ∀ β : F, β ∈ enum.map toField) {Q : List (List α)}
    (hQ : bivariateOfCoeffs toField Q ≠ 0) (k : ℕ) (cs : List α) :
    cs.map toField ∈ (ops.rrRoots enum Q k).map (List.map toField) ↔
      cs.length = k ∧ (bivariateOfCoeffs toField Q).eval (ofCoeffList (cs.map toField)) = 0 := by
  classical
  rw [h.rrRoots_map enum Q k, Cslib.Code.RothRuckenstein.mem_rrRoots_iff hfull hQ,
    Cslib.Code.RothRuckenstein.polyOfCoeffs_eq_ofCoeffList, List.length_map]

/-- **Completeness against bivariate root evaluation**: if `P : F[X]` has `P.degree < k` and
`(bivariateOfCoeffs toField Q).eval P = 0` (with `bivariateOfCoeffs toField Q ≠ 0` and `enum`
exhaustive), then some `cs ∈ ops.rrRoots enum Q k` of length `k` decodes to `P`. -/
theorem exists_mem_rrRoots_of_eval_eq_zero (h : ops.Lawful toField q) {enum : List α}
    (hfull : ∀ β : F, β ∈ enum.map toField) {Q : List (List α)}
    (hQ : bivariateOfCoeffs toField Q ≠ 0) {k : ℕ} {P : F[X]} (hP_deg : P.degree < k)
    (hP_eval : (bivariateOfCoeffs toField Q).eval P = 0) :
    ∃ cs ∈ ops.rrRoots enum Q k, cs.length = k ∧ ofCoeffList (cs.map toField) = P := by
  classical
  have hmemF : (List.ofFn fun i : Fin k => P.coeff i.val) ∈
      Cslib.Code.RothRuckenstein.rrRoots (enum.map toField) (bivariateOfCoeffs toField Q) k := by
    rw [Cslib.Code.RothRuckenstein.mem_rrRoots_iff hfull hQ, List.length_ofFn]
    refine ⟨rfl, ?_⟩
    rwa [Cslib.Code.RothRuckenstein.polyOfCoeffs_ofFn_coeff hP_deg]
  rw [← h.rrRoots_map enum Q k, List.mem_map] at hmemF
  obtain ⟨cs, hcs_mem, hcs_eq⟩ := hmemF
  refine ⟨cs, hcs_mem, (h.eval_eq_zero_of_mem_rrRoots hcs_mem).1, ?_⟩
  rw [hcs_eq, ← Cslib.Code.RothRuckenstein.polyOfCoeffs_eq_ofCoeffList,
    Cslib.Code.RothRuckenstein.polyOfCoeffs_ofFn_coeff hP_deg]

end Lawful

end FieldAlgebraic

section NodeEnumAlgebraic

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- Decoded elements of `ops.nodeEnum q` are pairwise distinct under `ops.Lawful toField q`. -/
theorem Lawful.nodup_map_nodeEnum (h : ops.Lawful toField q) :
    ((ops.nodeEnum q).map toField).Nodup := by
  rw [nodeEnum, List.map_map]
  exact List.nodup_range.map_on fun i hi j hj heq =>
    h.node_injOn (Finset.mem_range.2 (List.mem_range.1 hi))
      (Finset.mem_range.2 (List.mem_range.1 hj)) heq

/-- For a finite field `F` of cardinality `q`, `ops.nodeEnum q` enumerates every element of `F`
(the exhaustiveness hypothesis of `Lawful.mem_rrRoots_iff`). -/
theorem Lawful.mem_map_nodeEnum [Fintype F] (h : ops.Lawful toField q) (hq : Fintype.card F = q)
    (β : F) : β ∈ (ops.nodeEnum q).map toField := by
  classical
  have huniv : ((ops.nodeEnum q).map toField).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup h.nodup_map_nodeEnum, List.length_map, nodeEnum,
      List.length_map, List.length_range, hq]
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ β)

end NodeEnumAlgebraic

/-- Encoding of a two-level coefficient table (bivariate polynomial coefficients or list of
univariate polynomial coefficient lists) over element encoding `encα`, `encList`-framed at both
the outer and inner levels (`encList (encList encα)`). -/
abbrev encCoeffTable {α : Type} (encα : α ↪ List Bool) :
    List (List α) ↪ List Bool :=
  encList (encList encα)

section TableBounds

variable {α : Type} {encα : α ↪ List Bool}

/-- A table with at most `n` rows, each of at most `m` entries encoding in at most `b` bits,
encodes in at most `n * (2 * (m * (2 * b + 1)) + 1)` bits. -/
private theorem length_encCoeffTable_le {T : List (List α)} {n m b : ℕ} (hn : T.length ≤ n)
    (hrows : ∀ r ∈ T, r.length ≤ m ∧ ∀ a ∈ r, (encα a).length ≤ b) :
    (encCoeffTable encα T).length ≤ n * (2 * (m * (2 * b + 1)) + 1) :=
  length_encList_le_mul _ hn fun r hr => length_encList_le_mul _ (hrows r hr).1 (hrows r hr).2

/-- Row count, row lengths, and entry sizes of a table are bounded by its encoded length. -/
private theorem encCoeffTable_bounds (T : List (List α)) :
    T.length ≤ (encCoeffTable encα T).length ∧ ∀ r ∈ T,
      r.length ≤ (encCoeffTable encα T).length ∧
        ∀ a ∈ r, (encα a).length ≤ (encCoeffTable encα T).length := by
  refine ⟨SizedListEncoding.length_le (encA := encList encα) (encL := encCoeffTable encα) T,
    fun r hr => ?_⟩
  have hr' :=
    SizedListEncoding.length_elem_le (encA := encList encα) (encL := encCoeffTable encα) T r hr
  exact ⟨(SizedListEncoding.length_le (encA := encα) (encL := encList encα) r).trans hr',
    fun a ha =>
      (SizedListEncoding.length_elem_le (encA := encα) (encL := encList encα) r a ha).trans hr'⟩

end TableBounds

namespace IsPolyTime

open ComputableInPolyTime

section PolyTimeCore

variable {π α γ : Type} {ops : π → FieldOps α}
variable {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm add padd psmul peval node

private theorem decide_isZero [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).isZero (a x)) encIn encBool := by
  unfold FieldOps.isZero
  exact (decide_eq' (h.norm hs ha) (h.norm hs (h.zero hs))).of_enc_eq fun _ => rfl

attribute [local fun_prop] decide_isZero

private theorem rowIsZero_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {r : γ → List α} (hs : ComputableInPolyTime s encIn encπ)
    (hr : ComputableInPolyTime r encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).rowIsZero (r x)) encIn encBool := by
  unfold FieldOps.rowIsZero
  polytime

attribute [local fun_prop] rowIsZero_pt

private theorem bivIsZero_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).bivIsZero (Q x)) encIn encBool := by
  unfold FieldOps.bivIsZero
  polytime

attribute [local fun_prop] bivIsZero_pt

private theorem evalZeroPoly_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).evalZeroPoly (Q x)) encIn (encList encα) := by
  unfold FieldOps.evalZeroPoly
  polytime

attribute [local fun_prop] evalZeroPoly_pt

private theorem maxRowLen_pt {Q : γ → List (List α)}
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => maxRowLen (Q x)) encIn encUnary := by
  have hfold := foldl' (encA := encList encα) (encL := encCoeffTable encα)
    (encB := encUnary) (list := Q) (init := fun _ => 0)
    (step := fun acc row => max acc row.length) hQ (by polytime) (by polytime)
    (B := fun x => (encCoeffTable encα (Q x)).length) hQ.polyBounded_length
    (fun x i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact maxRowLen_le fun row hrow =>
        ((encCoeffTable_bounds (Q x)).2 row (List.mem_of_mem_take hrow)).1)
  exact hfold.of_enc_eq fun _ => rfl

attribute [local fun_prop] maxRowLen_pt

private theorem xVal_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).xVal (Q x)) encIn encUnary := by
  unfold FieldOps.xVal
  polytime

attribute [local fun_prop] xVal_pt

private theorem stripX_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).stripX (Q x)) encIn (encCoeffTable encα) := by
  unfold FieldOps.stripX
  polytime

attribute [local fun_prop] stripX_pt

private theorem shiftYStep_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {β : γ → α} {c : γ → List α} {R : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ) (hβ : ComputableInPolyTime β encIn encα)
    (hc : ComputableInPolyTime c encIn (encList encα))
    (hR : ComputableInPolyTime R encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).shiftYStep (β x) (c x) (R x))
      encIn (encCoeffTable encα) := by
  unfold FieldOps.shiftYStep
  polytime

attribute [local fun_prop] shiftYStep_pt

private theorem shiftY_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} {β : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hβ : ComputableInPolyTime β encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).shiftY (Q x) (β x))
      encIn (encCoeffTable encα) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  refine (foldlWith (encA := encList encα) (encP := encProd encπ encα)
    (par := fun x => (s x, β x)) (list := fun x => (Q x).reverse) (init := fun _ => [])
    (step := fun sb R c => (ops sb.1).shiftYStep sb.2 c R)
    (hs.prod hβ) ((listReverse (encList encα)).comp hQ) (const []) (by polytime)
    (B := fun x => (encCoeffTable encα (Q x)).length * (2 * (((encCoeffTable encα (Q x)).length +
      (encCoeffTable encα (Q x)).length) * (2 * B (s x) + 1)) + 1))
    (by
      have := hB.comp hs.polyBounded_length
      growth_poly) fun x i _ => ?_).of_enc_eq fun _ => rfl
  obtain ⟨hQlen, hQrows⟩ := encCoeffTable_bounds (encα := encα) (Q x)
  set T := ((Q x).reverse.take i).reverse
  have hT : T.length ≤ (encCoeffTable encα (Q x)).length := by
    simp only [T, List.length_reverse]
    exact (List.length_take_le' _ _).trans ((List.length_reverse ..).trans_le hQlen)
  obtain ⟨hlen, hrows⟩ := rows_shiftY (ops (s x)) (β x)
    (P := fun a => (encα a).length ≤ B (s x)) (hadd_le (s x)) (Q := T) fun r hr =>
    (hQrows r (List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp hr)))).1
  have hfold : ((Q x).reverse.take i).foldl (fun R c => (ops (s x)).shiftYStep (β x) c R) [] =
      (ops (s x)).shiftY T (β x) := by
    simp only [T, shiftY, List.reverse_reverse]
  dsimp only
  rw [hfold]
  exact length_encCoeffTable_le (hlen.trans_le hT) fun r hr =>
    ⟨(hrows r hr).1.trans (Nat.add_le_add_left hT _), (hrows r hr).2⟩

attribute [local fun_prop] shiftY_pt

private theorem rrStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {L : γ → List (List α × List (List α))}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hL : ComputableInPolyTime L encIn
      (encList (encProd (encList encα) (encCoeffTable encα)))) :
    ComputableInPolyTime (fun x => (ops (s x)).rrStep (enum x) (L x)) encIn
      (encList (encProd (encList encα) (encCoeffTable encα))) := by
  unfold FieldOps.rrStep
  polytime

attribute [local fun_prop] rrStep_pt

private theorem rrLevels_invariants [DecidableEq α] (ops : FieldOps α) (enum : List α)
    {Q : List (List α)} {m : ℕ} {P : α → Prop} (hadd : ∀ u v, P (ops.add u v))
    (hQ : ∀ r ∈ Q, r.length ≤ m ∧ ∀ a ∈ r, P a) {s : ℕ} {p : List α × List (List α)}
    (hp : p ∈ ops.rrLevels enum Q s) :
    (∀ β ∈ p.1, β ∈ enum) ∧ p.1.length = s ∧ p.2.length ≤ Q.length ∧
      ∀ r ∈ p.2, r.length ≤ m + s * Q.length ∧ ∀ a ∈ r, P a := by
  induction s generalizing p with
  | zero =>
    rw [FieldOps.rrLevels, Function.iterate_zero, id_eq] at hp
    split_ifs at hp
    · exact absurd hp List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨by simp, rfl, by simp [stripX], by simpa using rows_stripX ops Q hQ⟩
  | succ s ih =>
    rw [FieldOps.rrLevels, Function.iterate_succ_apply', ← FieldOps.rrLevels, rrStep] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    obtain ⟨prev, hprev, β, hβ, rfl⟩ := hp
    obtain ⟨h1, h2, h3, h4⟩ := ih hprev
    obtain ⟨h5, h6⟩ := rows_shiftY ops β hadd fun r hr => (h4 r hr).1
    refine ⟨fun b hb => (List.mem_append.mp hb).elim (h1 b) fun hb =>
      List.mem_singleton.mp hb ▸ hβ.1, by simp [h2], by simpa [stripX, h5] using h3,
      fun r hr => ?_⟩
    obtain ⟨hr1, hr2⟩ := rows_stripX ops _ h6 r hr
    refine ⟨?_, hr2⟩
    rw [add_one_mul]
    omega

private abbrev rrLevelsSize (E N k b : ℕ) : ℕ :=
  (E + 1) * (2 * (2 * (k * (2 * N + 1)) +
    E * (2 * ((E + k * E) * (2 * (b + E) + 1)) + 1) + 2) + 1)

private theorem encList_rrLevels_le [DecidableEq α] {ops : FieldOps α} {enum : List α}
    {Q : List (List α)} {b k i : ℕ} (hadd : ∀ u v, (encα (ops.add u v)).length ≤ b)
    (hLaw : ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      ops.Lawful toField q ∧ (enum.map toField).Nodup) (hi : i ≤ k) :
    (encList (encProd (encList encα) (encCoeffTable encα)) (ops.rrLevels enum Q i)).length ≤
      rrLevelsSize (encCoeffTable encα Q).length (encList encα enum).length k b := by
  obtain ⟨hQlen, hQrows⟩ := encCoeffTable_bounds (encα := encα) Q
  have hlen : (ops.rrLevels enum Q i).length ≤ (encCoeffTable encα Q).length + 1 := by
    rcases i with _ | i
    · rw [FieldOps.rrLevels, Function.iterate_zero, id_eq]
      split_ifs <;> simp
    · obtain ⟨F, _, toField, q, hL, hnodup⟩ := hLaw
      have := (hL.length_rrLevels_le hnodup Q (s := i + 1) i.succ_pos).trans
        (natDegree_bivariateOfCoeffs_le toField Q)
      omega
  refine length_encList_le_mul _ hlen fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := rrLevels_invariants ops enum
    (P := fun a => (encα a).length ≤ b + (encCoeffTable encα Q).length)
    (fun u v => (hadd u v).trans (Nat.le_add_right _ _))
    (fun r hr => ⟨(hQrows r hr).1, fun a ha => ((hQrows r hr).2 a ha).trans (Nat.le_add_left _ _)⟩)
    hp
  have hp1 := length_encList_le_mul encα (h2.trans_le hi) fun β hβ =>
    SizedListEncoding.length_elem_le (encA := encα) (encL := encList encα) enum β (h1 β hβ)
  have hp2 := length_encCoeffTable_le (h3.trans hQlen) fun r hr =>
    ⟨(h4 r hr).1.trans (Nat.add_le_add_left (Nat.mul_le_mul hi hQlen) _), (h4 r hr).2⟩
  enc_len

/-- Compositional polynomial-time certificate for `FieldOps.rrLevels`. -/
theorem rrLevels [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {k : γ → ℕ} {Q : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      (ops (s x)).Lawful toField q ∧ ((enum x).map toField).Nodup) :
    ComputableInPolyTime (fun x => (ops (s x)).rrLevels (enum x) (Q x) (k x)) encIn
      (encList (encProd (encList encα) (encCoeffTable encα))) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  exact iterateWith (encPar := encProd encπ (encList encα)) (par := fun x => (s x, enum x))
    (init := fun x =>
      if (ops (s x)).bivIsZero (Q x) then [] else [([], (ops (s x)).stripX (Q x))])
    (step := fun se L => (ops se.1).rrStep se.2 L) (hs.prod henum) hk (by polytime)
    (by polytime) (bound := fun x => rrLevelsSize (encCoeffTable encα (Q x)).length
      (encList encα (enum x)).length (k x) (B (s x)))
    (by
      have := hB.comp hs.polyBounded_length
      dsimp only [rrLevelsSize]
      growth_poly)
    fun x i hi => encList_rrLevels_le (hadd_le (s x)) (hLaw x) hi

attribute [local fun_prop] rrLevels

/-- Compositional polynomial-time certificate for `FieldOps.rrRoots`. -/
theorem rrRoots [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      (ops (s x)).Lawful toField q ∧ ((enum x).map toField).Nodup) :
    ComputableInPolyTime (fun x => (ops (s x)).rrRoots (enum x) (Q x) (k x))
      encIn (encCoeffTable encα) := by
  have hlev := rrLevels h hs henum hk hQ hLaw
  unfold FieldOps.rrRoots
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.nodeEnum`. -/
theorem nodeEnum (h : IsPolyTime ops encπ encα) {s : γ → π} {q : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).nodeEnum (q x)) encIn (encList encα) := by
  unfold FieldOps.nodeEnum
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.rrRoots` over `FieldOps.nodeEnum`
(running in time polynomial in `q`, `|Q|`, `k`, and `(encπ s).length`). -/
theorem rrRootsNodeEnum [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hq : ComputableInPolyTime q encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).rrRoots ((ops (s x)).nodeEnum (q x)) (Q x) (k x))
      encIn (encCoeffTable encα) :=
  rrRoots h hs (nodeEnum h hs hq) hk hQ fun x =>
    let ⟨F, inst, toField, hL⟩ := hLaw x
    ⟨F, inst, toField, q x, hL, Lawful.nodup_map_nodeEnum hL⟩

end PolyTimeCore

end IsPolyTime

section ZModBin

/-- `nodeEnum q` for `zmodBinOps p` simplifies to `List.range q`. -/
@[simp]
theorem zmodBinOps_nodeEnum (p q : ℕ) : (zmodBinOps p).nodeEnum q = List.range q := by
  simp only [nodeEnum, zmodBinOps, zmodOps]
  exact List.map_id _

/-- Polynomial-time complexity of `(zmodBinOps p).rrRoots (List.range p) Q k` over binary
coefficient lists `encCoeffTable encNat` when `p` and `k` are unary. -/
theorem zmodBinOps_rrRoots_isPolyTime {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {Q : γ → List (List ℕ)} {k : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encNat))
    (hp_prime : ∀ x, (p x).Prime) :
    ComputableInPolyTime (fun x => (zmodBinOps (p x)).rrRoots (List.range (p x)) (Q x) (k x))
      encIn (encCoeffTable encNat) := by
  have hres := zmodBinOps_isPolyTime.rrRootsNodeEnum
    (ComputableInPolyTime.unary_to_binary.comp hp) hp hk hQ fun x =>
      letI : Fact (p x).Prime := ⟨hp_prime x⟩
      ⟨ZMod (p x), inferInstance, Nat.cast, zmodBinOps_lawful (p := p x)⟩
  exact hres.of_enc_eq fun x => by
    rw [zmodBinOps_nodeEnum]
    rfl

end ZModBin

end Cslib.FieldOps
