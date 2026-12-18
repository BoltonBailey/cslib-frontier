/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.PolyTime

/-!
# Executable polynomial-time Sudan and Guruswami–Sudan bivariate interpolation

Executable weighted-multiplicity Guruswami–Sudan and Sudan bivariate interpolation over
`Cslib.FieldOps`, backed by Gaussian kernel extraction (`Cslib.FieldOps.kernelVec`), binary
exponentiation (`Cslib.FieldOps.pow`), binary natural casting (`Cslib.FieldOps.natCast`), and the
binary prime-field operations `Cslib.FieldOps.zmodBinOps`. This realizes the executable
interpolation step of #13700 ([Sudan1997], [GuruswamiSudan1999],
[GuruswamiRudraSudan2019, Algorithms 12.2.2–12.2.3, §12.3]).

## Scope and limitations

* Interpolation outputs a row-major `Y`-then-`X` coefficient grid `List (List α)` decoded by
  `Cslib.FieldOps.bivariateOfCoeffs`. Bivariate root finding (`RothRuckenstein.rrRoots` /
  `Polynomial.roots`) and full end-to-end list decoding are out of scope for this module and
  deferred to the root-finding follow-up in #13700.
* Running-time certificates (`Cslib.FieldOps.IsPolyTime.gsWeightedInterpolant`, `.gsInterpolant`)
  certify `Turing.MultiTapeTM.ComputableInPolyTime` for unary parameters `(d, D, mult_i)` and
  arbitrary field parameter encoding `encπ`, yielding polynomial time in binary `log p` (`encNat p`)
  and unary `(d, D, m)` via `Cslib.FieldOps.zmodBinOps`
  (`Cslib.FieldOps.computableInPolyTime_zmodBinOps_gsWeightedInterpolant`,
  `Cslib.FieldOps.computableInPolyTime_zmodBinOps_gsInterpolant`).
* Like `Cslib.Code.Sudan.minDegPoly`, the least-`Y`-degree scan returns a valid interpolant of
  minimum `Y`-degree whenever the linear-constraint count is strictly below
  `#(Sudan.monomials d D)`; tie-breaking among kernel vectors follows `monomialsListUpTo` column
  ordering rather than the `noncomputable` `Fintype.equivFin` ordering of `Sudan.minDegPoly`.

## Main definitions

* `Cslib.FieldOps.monomialsListUpTo`, `Cslib.FieldOps.monomialsList`,
  `Cslib.FieldOps.multPairsList`: executable monomial and multiplicity-pair enumerations.
* `Cslib.FieldOps.bivariateOfCoeffs`, `Cslib.FieldOps.packMonomialCoeffs`: decoding and row-major
  packing for `R[X][Y]`.
* `Cslib.FieldOps.gsShiftEntry`, `Cslib.FieldOps.gsWeightedRows`: shifted-derivative constraint
  matrix construction in `FieldOps`.
* `Cslib.FieldOps.gsWeightedInterpolant`, `Cslib.FieldOps.gsInterpolant`,
  `Cslib.FieldOps.sudanInterpolant`: executable weighted Guruswami–Sudan, uniform Guruswami–Sudan,
  and Sudan bivariate interpolants.

## Main results

* `Cslib.FieldOps.Lawful.weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant`,
  `Cslib.FieldOps.Lawful.isWeightedInterpolant_bivariateOfCoeffs_gsWeightedInterpolant`,
  `Cslib.FieldOps.Lawful.natDegree_bivariateOfCoeffs_gsWeightedInterpolant_le`: weighted
  Guruswami–Sudan correctness and least-`Y`-degree minimality.
* `Cslib.FieldOps.Lawful.isInterpolant_bivariateOfCoeffs_gsInterpolant`,
  `Cslib.FieldOps.Lawful.isInterpolant_bivariateOfCoeffs_gsInterpolant_of_lt`,
  `Cslib.FieldOps.Lawful.isInterpolant_bivariateOfCoeffs_sudanInterpolant`: uniform-multiplicity
  Guruswami–Sudan and Sudan interpolant certificates.
* `Cslib.FieldOps.IsPolyTime.gsWeightedInterpolant`, `Cslib.FieldOps.IsPolyTime.gsInterpolant`:
  compositional `ComputableInPolyTime` certificates for arbitrary `FieldOps.IsPolyTime`.
* `Cslib.FieldOps.computableInPolyTime_zmodBinOps_gsWeightedInterpolant`,
  `Cslib.FieldOps.computableInPolyTime_zmodBinOps_gsInterpolant`: polynomial-time certificates
  over `ZMod p` in binary `encNat p` and unary `(d, D, mult_i)`.
-/

public section

namespace Cslib.FieldOps

open Cslib.Code Finset Polynomial Polynomial.Bivariate Turing.MultiTapeTM
open scoped Polynomial.Bivariate

/-! ### Executable monomials, multiplicity pairs, and bivariate packing -/

section Defs

/-- Row-major list of monomial exponents `(a, b)` with `a + d * b ≤ D` and `b ≤ min j D`,
matching `Cslib.Code.Sudan.monomialsUpTo d D j`. -/
@[expose] def monomialsListUpTo (d D j : ℕ) : List (ℕ × ℕ) :=
  ((List.range (min j D + 1)).flatMap fun b =>
    (List.range (D + 1)).map fun a => (a, b)).filter fun ab =>
      decide (ab.1 + d * ab.2 ≤ D)

/-- Row-major list of all monomial exponents `(a, b)` of `(1, d)`-weighted degree at most `D`,
matching `Cslib.Code.Sudan.monomials d D`. -/
abbrev monomialsList (d D : ℕ) : List (ℕ × ℕ) :=
  monomialsListUpTo d D D

/-- List of multiplicity-`m` vanishing offset pairs `(r, s)` with `r + s < m`, matching
`Cslib.Code.GuruswamiSudan.multPairs m`. -/
@[expose] def multPairsList (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).flatMap fun r => (List.range m).map fun s => (r, s)).filter fun rs =>
    decide (rs.1 + rs.2 < m)

/-- Bivariate polynomial in `R[X][Y]` decoded from a row-major `Y`-then-`X` list of
coefficient lists (`coeffs[b][a]` is the coefficient of `X ^ a * Y ^ b`). -/
@[expose] noncomputable def bivariateOfCoeffs {α : Type} {R : Type*} [Semiring R]
    (toRing : α → R) (coeffs : List (List α)) : R[X][Y] :=
  ofCoeffList (coeffs.map fun row => ofCoeffList (row.map toRing))

/-- Pack a coefficient vector `cs` aligned with `mons` into a `(min j D + 1) × (D + 1)`
row-major coefficient grid `List (List α)`, filling absent entries with `ops.zero`. -/
@[expose] def packMonomialCoeffs {α : Type} (ops : FieldOps α) (D j : ℕ)
    (mons : List (ℕ × ℕ)) (cs : List α) : List (List α) :=
  let pairs := mons.zip cs
  (List.range (min j D + 1)).map fun b =>
    (List.range (D + 1)).map fun a =>
      (pairs.find? fun p => decide (p.1 = (a, b))).elim ops.zero Prod.snd

/-- Matrix entry `C(a, r) * C(b, s) * x ^ (a - r) * y ^ (b - s)` in `ops` for the `(r, s)`
shifted-derivative row at `(x, y)` and monomial `(a, b)`. -/
@[expose] def gsShiftEntry {α : Type} (ops : FieldOps α) (x y : α) (r s a b : ℕ) : α :=
  ops.mul
    (ops.mul (ops.natCast (a.choose r)) (ops.natCast (b.choose s)))
    (ops.mul (ops.pow x (a - r)) (ops.pow y (b - s)))

/-- Constraint matrix rows for weighted-multiplicity Guruswami–Sudan interpolation over monomial
list `mons` and point-multiplicity triples `(x, y, mult)`. -/
@[expose] def gsWeightedRows {α : Type} (ops : FieldOps α) (mons : List (ℕ × ℕ))
    (pts : List (α × α × ℕ)) : List (List α) :=
  pts.flatMap fun (x, y, mult) =>
    (multPairsList mult).map fun rs =>
      mons.map fun ab => ops.gsShiftEntry x y rs.1 rs.2 ab.1 ab.2

/-- Executable weighted-multiplicity Guruswami–Sudan bivariate interpolant of least `Y`-degree
at most `D`, returning a row-major `List (List α)` coefficient grid (or `[]` when no bounded-`Y`
kernel vector is nonzero). -/
@[expose] def gsWeightedInterpolant {α : Type} [DecidableEq α] (ops : FieldOps α)
    (d D : ℕ) (pts : List (α × α × ℕ)) : List (List α) :=
  let z0 := ops.norm ops.zero
  ((List.range (D + 1)).find? fun j =>
    let mons := monomialsListUpTo d D j
    let kv := ops.kernelVec mons.length (ops.gsWeightedRows mons pts)
    kv.any fun v => !decide (ops.norm v = z0)).elim [] fun j =>
    let mons := monomialsListUpTo d D j
    packMonomialCoeffs ops D j mons (ops.kernelVec mons.length (ops.gsWeightedRows mons pts))

/-- Executable uniform multiplicity-`m` Guruswami–Sudan bivariate interpolant of least `Y`-degree
at most `D`. -/
@[expose] def gsInterpolant {α : Type} [DecidableEq α] (ops : FieldOps α)
    (m d D : ℕ) (pts : List (α × α)) : List (List α) :=
  ops.gsWeightedInterpolant d D (pts.map fun p => (p.1, p.2, m))

/-- Executable Sudan bivariate interpolant of least `Y`-degree at most `D` (the `m = 1`
specialization of `gsInterpolant`). -/
abbrev sudanInterpolant {α : Type} [DecidableEq α] (ops : FieldOps α)
    (d D : ℕ) (pts : List (α × α)) : List (List α) :=
  ops.gsInterpolant 1 d D pts

end Defs

/-! ### Structural properties of monomial and multiplicity lists -/

section EnumerationLemmas

private theorem nodup_product_range_of_inj (m n : ℕ) (f : ℕ → ℕ → ℕ × ℕ)
    (hf : ∀ i₁ j₁ i₂ j₂, f i₁ j₁ = f i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) :
    ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · exact List.nodup_range.map fun a₁ a₂ h => (hf i a₁ i a₂ h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne ab h1 h2 => ?_
    simp only [List.mem_map, List.mem_range] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h2⟩ := h2
    exact hne (hf _ _ _ _ h2).1.symm

private theorem nodup_monomialsListUpTo (d D j : ℕ) : (monomialsListUpTo d D j).Nodup :=
  (nodup_product_range_of_inj (min j D + 1) (D + 1) (fun b a => (a, b))
    fun _ _ _ _ h => ⟨(Prod.ext_iff.1 h).2, (Prod.ext_iff.1 h).1⟩).filter _

private theorem mem_monomialsListUpTo {d D j : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomialsListUpTo d D j ↔ ab ∈ Sudan.monomialsUpTo d D j := by
  simp only [monomialsListUpTo, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Sudan.monomialsUpTo, Finset.mem_filter, Sudan.mem_monomials]
  constructor
  · rintro ⟨⟨b, hb, a, ha, rfl⟩, hwd⟩
    have hbmin : b ≤ min j D := Nat.lt_succ_iff.1 hb
    exact ⟨⟨Nat.lt_succ_iff.1 ha, hbmin.trans (min_le_right j D), hwd⟩,
      hbmin.trans (min_le_left j D)⟩
  · rintro ⟨⟨ha, hbd, hwd⟩, hbj⟩
    exact ⟨⟨ab.2, Nat.lt_succ_iff.2 (le_min hbj hbd), ab.1, Nat.lt_succ_iff.2 ha, rfl⟩, hwd⟩

private theorem toFinset_monomialsListUpTo (d D j : ℕ) :
    (monomialsListUpTo d D j).toFinset = Sudan.monomialsUpTo d D j := by
  ext ab
  simp only [List.mem_toFinset, mem_monomialsListUpTo]

private theorem length_monomialsListUpTo (d D j : ℕ) :
    (monomialsListUpTo d D j).length = #(Sudan.monomialsUpTo d D j) := by
  rw [← List.toFinset_card_of_nodup (nodup_monomialsListUpTo d D j), toFinset_monomialsListUpTo]

private theorem monomialsUpTo_self (d D : ℕ) : Sudan.monomialsUpTo d D D = Sudan.monomials d D := by
  ext ab
  simp only [Sudan.monomialsUpTo, Finset.mem_filter, and_iff_left_iff_imp]
  intro h
  exact (Sudan.mem_monomials.1 h).2.1

private theorem length_monomialsList (d D : ℕ) :
    (monomialsList d D).length = #(Sudan.monomials d D) := by
  rw [monomialsList, length_monomialsListUpTo, monomialsUpTo_self]

private theorem nodup_multPairsList (m : ℕ) : (multPairsList m).Nodup :=
  (nodup_product_range_of_inj m m Prod.mk fun _ _ _ _ h => Prod.ext_iff.1 h).filter _

private theorem mem_multPairsList {m : ℕ} {rs : ℕ × ℕ} :
    rs ∈ multPairsList m ↔ rs ∈ GuruswamiSudan.multPairs m := by
  simp only [multPairsList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, GuruswamiSudan.mem_multPairs]
  constructor
  · rintro ⟨_, hlt⟩
    exact hlt
  · intro hlt
    exact ⟨⟨rs.1, by omega, rs.2, by omega, rfl⟩, hlt⟩

private theorem length_multPairsList (m : ℕ) : (multPairsList m).length = m * (m + 1) / 2 := by
  have hfin : (multPairsList m).toFinset = GuruswamiSudan.multPairs m := by
    ext rs
    simp only [List.mem_toFinset, mem_multPairsList]
  rw [← List.toFinset_card_of_nodup (nodup_multPairsList m), hfin, GuruswamiSudan.card_multPairs]

private theorem length_gsWeightedRows {α : Type} (ops : FieldOps α) (mons : List (ℕ × ℕ))
    (pts : List (α × α × ℕ)) :
    (ops.gsWeightedRows mons pts).length =
      ∑ i : Fin pts.length, pts[i].2.2 * (pts[i].2.2 + 1) / 2 := by
  rw [gsWeightedRows]
  induction pts with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | cons p pts ih =>
    rcases p with ⟨x, y, mult⟩
    rw [List.flatMap_cons, List.length_append, List.length_map, length_multPairsList, ih]
    exact (Fin.sum_univ_succ fun i : Fin ((x, y, mult) :: pts).length =>
      ((x, y, mult) :: pts)[i].2.2 * (((x, y, mult) :: pts)[i].2.2 + 1) / 2).symm

end EnumerationLemmas

/-! ### Bivariate polynomial decoding and algebraic correctness -/

section AlgebraicCorrectness

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- Every `Y`-slice of `bivariateOfCoeffs` decodes via `ofCoeffList`. -/
theorem coeff_bivariateOfCoeffs {R : Type*} [Semiring R] (toRing : α → R)
    (coeffs : List (List α)) (b : ℕ) :
    (bivariateOfCoeffs toRing coeffs).coeff b = ofCoeffList ((coeffs.getD b []).map toRing) := by
  rw [bivariateOfCoeffs, coeff_ofCoeffList]
  by_cases hb : b < coeffs.length
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hb]), List.getElem_map,
      List.getD_eq_getElem _ _ hb]
  · have hle : (coeffs.map fun row => ofCoeffList (row.map toRing)).length ≤ b := by
      rw [List.length_map]
      exact Nat.le_of_not_lt hb
    rw [List.getD_eq_default _ _ hle, List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]
    simp only [List.map_nil, ofCoeffList_nil]

/-- Coefficient `(a, b)` of `bivariateOfCoeffs` under `ops.RingLawful`. -/
theorem coeff_coeff_bivariateOfCoeffs {R : Type*} [CommRing R] {toRing : α → R}
    (h : ops.RingLawful toRing) (coeffs : List (List α)) (a b : ℕ) :
    ((bivariateOfCoeffs toRing coeffs).coeff b).coeff a =
      toRing ((coeffs.getD b []).getD a ops.zero) := by
  rw [coeff_bivariateOfCoeffs, coeff_ofCoeffList, ← h.toRing_zero, List.getD_map]

private theorem natDegree_bivariateOfCoeffs_le {R : Type*} [Semiring R] (toRing : α → R)
    (coeffs : List (List α)) :
    (bivariateOfCoeffs toRing coeffs).natDegree ≤ coeffs.length - 1 := by
  rcases coeffs with _ | ⟨r, rs⟩
  · simp only [bivariateOfCoeffs, List.map_nil, ofCoeffList_nil, Polynomial.natDegree_zero,
      zero_le]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun b hb => ?_
    have hle : (r :: rs).length ≤ b := by
      rw [List.length_cons] at hb ⊢
      omega
    rw [coeff_bivariateOfCoeffs, List.getD_eq_default _ _ hle]
    simp only [List.map_nil, ofCoeffList_nil]

/-- `gsWeightedInterpolant` always has `Y`-degree at most `D`. -/
theorem natDegree_bivariateOfCoeffs_gsWeightedInterpolant_le_bound [DecidableEq α]
    {R : Type*} [Semiring R] (ops : FieldOps α) (toRing : α → R) (d D : ℕ)
    (pts : List (α × α × ℕ)) :
    (bivariateOfCoeffs toRing (ops.gsWeightedInterpolant d D pts)).natDegree ≤ D := by
  rw [gsWeightedInterpolant]
  dsimp only
  cases hfind : (List.range (D + 1)).find? _ with
  | none =>
    rw [Option.elim_none]
    simp only [bivariateOfCoeffs, List.map_nil, ofCoeffList_nil, Polynomial.natDegree_zero,
      Nat.zero_le]
  | some j =>
    rw [Option.elim_some]
    refine (natDegree_bivariateOfCoeffs_le toRing _).trans ?_
    rw [packMonomialCoeffs, List.length_map, List.length_range, Nat.add_sub_cancel]
    exact min_le_right _ _

private theorem getD_map_range {β : Type*} (n i : ℕ) (f : ℕ → β) (d : β) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range, hi]),
      List.getElem_map, List.getElem_range]
  · refine List.getD_eq_default _ _ ?_
    simp only [List.length_map, List.length_range]
    omega

private theorem find?_zip_eq_some {l : List (ℕ × ℕ)} {cs : List α}
    (hnodup : l.Nodup) (hlen : l.length = cs.length) {i : ℕ} (hi : i < l.length) :
    ((l.zip cs).find? fun p => decide (p.1 = l[i])) = some (l[i], cs[i]) := by
  induction l generalizing cs i with
  | nil => simp only [List.length_nil, Nat.not_lt_zero] at hi
  | cons hd tl ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hnot, htl⟩ := List.nodup_cons.1 hnodup
      cases i with
      | zero =>
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_zero, decide_true]
      | succ i =>
        have hlt : i < tl.length := Nat.lt_of_succ_lt_succ hi
        have hne : hd ≠ tl[i] := fun h => hnot (h ▸ List.getElem_mem hlt)
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ,
          decide_eq_false hne]
        exact ih htl hlen hlt

private theorem find?_zip_eq_none_of_notMem {l : List (ℕ × ℕ)} {cs : List α}
    {ab : ℕ × ℕ} (hnot : ab ∉ l) :
    ((l.zip cs).find? fun p => decide (p.1 = ab)) = none := by
  rw [List.find?_eq_none]
  intro p hp hpred
  have hmem : p.1 ∈ l := (List.of_mem_zip hp).1
  simp only [decide_eq_true_eq] at hpred
  exact hnot (hpred ▸ hmem)

private noncomputable def fnOfCoeffs (mons : List (ℕ × ℕ)) (u : Fin mons.length → F)
    (ab : ℕ × ℕ) : F :=
  if h : ab ∈ mons then u ⟨mons.idxOf ab, List.idxOf_lt_length_iff.2 h⟩ else 0

private theorem fnOfCoeffs_getElem {mons : List (ℕ × ℕ)} (hnodup : mons.Nodup)
    (u : Fin mons.length → F) (col : Fin mons.length) :
    fnOfCoeffs mons u mons[col.val] = u col := by
  have hmem : mons[col.val] ∈ mons := List.getElem_mem col.isLt
  have hidx : mons.idxOf mons[col.val] < mons.length := List.idxOf_lt_length_iff.2 hmem
  rw [fnOfCoeffs, dite_eq_left hmem]
  congr 1
  ext
  exact (hnodup.getElem_inj_iff (i := mons.idxOf mons[col.val]) (j := col.val)).1
    (List.getElem_idxOf hidx)

private theorem bivariateOfCoeffs_packMonomialCoeffs_eq_fnOfCoeffs
    (h : ops.RingLawful toField) {d D j : ℕ} {cs : List α}
    (hlen : cs.length = (monomialsListUpTo d D j).length) :
    bivariateOfCoeffs toField (packMonomialCoeffs ops D j (monomialsListUpTo d D j) cs) =
      Sudan.bivariateOf (Sudan.monomialsUpTo d D j)
        (fnOfCoeffs (monomialsListUpTo d D j) fun col => toField (cs.getD col.val ops.zero)) := by
  set mons := monomialsListUpTo d D j
  ext b a
  rw [coeff_coeff_bivariateOfCoeffs h, Sudan.coeff_coeff_bivariateOf]
  by_cases hm : (a, b) ∈ Sudan.monomialsUpTo d D j
  · have hmem : (a, b) ∈ mons := mem_monomialsListUpTo.2 hm
    have hbd := Finset.mem_filter.1 hm
    have haD : a < D + 1 := Nat.lt_succ_of_le (Sudan.mem_monomials.1 hbd.1).1
    have hbD : b < min j D + 1 :=
      Nat.lt_succ_of_le (le_min hbd.2 (Sudan.mem_monomials.1 hbd.1).2.1)
    have hidx : mons.idxOf (a, b) < mons.length := List.idxOf_lt_length_iff.2 hmem
    have hfind := find?_zip_eq_some (nodup_monomialsListUpTo d D j) hlen.symm hidx
    rw [List.getElem_idxOf hidx] at hfind
    rw [packMonomialCoeffs, getD_map_range]
    simp only [hm, hbD, ↓reduceIte]
    rw [getD_map_range]
    simp only [haD, ↓reduceIte, fnOfCoeffs, dite_eq_left hmem]
    rw [hfind, Option.elim_some]
    simp only [List.getD_eq_getElem _ _ (hlen ▸ hidx)]
  · have hnot : (a, b) ∉ mons := fun hc => hm (mem_monomialsListUpTo.1 hc)
    rw [packMonomialCoeffs, getD_map_range]
    simp only [hm, ↓reduceIte]
    by_cases hb : b < min j D + 1
    · simp only [hb, ↓reduceIte, getD_map_range]
      by_cases ha : a < D + 1
      · simp only [ha, ↓reduceIte]
        rw [find?_zip_eq_none_of_notMem hnot, Option.elim_none, h.toRing_zero]
      · simp only [ha, ↓reduceIte, h.toRing_zero]
    · simp only [hb, ↓reduceIte, List.getD_nil, h.toRing_zero]

private theorem toField_gsShiftEntry (h : ops.RingLawful toField) (x y : α) (r s a b : ℕ) :
    toField (ops.gsShiftEntry x y r s a b) =
      (a.choose r : F) * (b.choose s : F) * toField x ^ (a - r) * toField y ^ (b - s) := by
  rw [gsShiftEntry, h.toRing_mul, h.toRing_mul, h.toRing_mul, h.toRing_natCast, h.toRing_natCast,
    h.toRing_pow, h.toRing_pow]
  ring

private theorem sum_fin_eq_sum_toFinset {mons : List (ℕ × ℕ)} (hnodup : mons.Nodup)
    (g : ℕ × ℕ → F) :
    (∑ col : Fin mons.length, g mons[col.val]) = ∑ m ∈ mons.toFinset, g m := by
  refine Finset.sum_bij (fun col _ => mons[col.val])
    (fun col _ => List.mem_toFinset.2 (List.getElem_mem col.isLt))
    (fun col₁ _ col₂ _ heq => Fin.ext ((hnodup.getElem_inj_iff).1 heq))
    (fun m hm => by
      have hm' : m ∈ mons := List.mem_toFinset.1 hm
      exact ⟨⟨mons.idxOf m, List.idxOf_lt_length_iff.2 hm'⟩, Finset.mem_univ _,
        List.getElem_idxOf _⟩)
    (fun _ _ => rfl)

private theorem coeff_coeff_shift_bivariateOf_fn (h : ops.RingLawful toField)
    {mons : List (ℕ × ℕ)} (hnodup : mons.Nodup) (u : Fin mons.length → F)
    (x y : α) (r s : ℕ) :
    ((Polynomial.Bivariate.shift (toField x) (toField y)
        (Sudan.bivariateOf mons.toFinset (fnOfCoeffs mons u))).coeff s).coeff r =
      (fun col : Fin mons.length =>
        toField (ops.gsShiftEntry x y r s mons[col.val].1 mons[col.val].2)) ⬝ᵥ u := by
  rw [GuruswamiSudan.coeff_coeff_shift_bivariateOf, dotProduct]
  rw [← sum_fin_eq_sum_toFinset hnodup]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [fnOfCoeffs_getElem hnodup, toField_gsShiftEntry h]
  ring

private theorem vanishesToOrder_of_kernelVec [DecidableEq α] (h : ops.Lawful toField q)
    {d D j : ℕ} (pts : List (α × α × ℕ)) :
    let mons := monomialsListUpTo d D j
    let cs := ops.kernelVec mons.length (ops.gsWeightedRows mons pts)
    ∀ p ∈ pts, VanishesToOrder p.2.2 (toField p.1) (toField p.2.1)
      (bivariateOfCoeffs toField (packMonomialCoeffs ops D j mons cs)) := by
  intro mons cs p hp r s hrs
  rcases p with ⟨x, y, mult⟩
  have hcs_len : cs.length = mons.length := ops.length_kernelVec _ _
  have hpack := bivariateOfCoeffs_packMonomialCoeffs_eq_fnOfCoeffs h.toRingLawful hcs_len
    (d := d) (D := D) (j := j)
  rw [hpack, ← toFinset_monomialsListUpTo d D j,
    coeff_coeff_shift_bivariateOf_fn h.toRingLawful (nodup_monomialsListUpTo d D j)]
  set rows := ops.gsWeightedRows mons pts
  let row := mons.map fun ab => ops.gsShiftEntry x y r s ab.1 ab.2
  have hrow_mem : row ∈ rows := by
    dsimp only [rows]
    rw [gsWeightedRows, List.mem_flatMap]
    exact ⟨(x, y, mult), hp, List.mem_map.2 ⟨(r, s),
      mem_multPairsList.2 (GuruswamiSudan.mem_multPairs.2 hrs), rfl⟩⟩
  obtain ⟨idx, hidx, hrow_eq⟩ := List.mem_iff_getElem.1 hrow_mem
  have hmul := congrFun (h.mulVec_kernelVec mons.length rows) ⟨idx, hidx⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun col _ => ?_
  dsimp only
  simp only [Fin.getElem_fin]
  have hrow_len : row.length = mons.length := List.length_map _
  have hcol : col.val < rows[idx].length := by
    rw [hrow_eq, hrow_len]
    exact col.isLt
  rw [List.getD_eq_getElem _ _ hcol]
  simp only [row, hrow_eq, List.getElem_map]
  rfl

private theorem kernelVec_ne_zero_of_bivariate_sol [DecidableEq α] (h : ops.Lawful toField q)
    {d D j : ℕ} (pts : List (α × α × ℕ)) {Q : F[X][Y]}
    (hQ0 : Q ≠ 0) (hQwd : Sudan.WeightedDegreeLE d D Q) (hQdeg : Q.natDegree ≤ min j D)
    (hQvan : ∀ p ∈ pts, VanishesToOrder p.2.2 (toField p.1) (toField p.2.1) Q) :
    ∃ col : Fin (monomialsListUpTo d D j).length,
      toField ((ops.kernelVec (monomialsListUpTo d D j).length
        (ops.gsWeightedRows (monomialsListUpTo d D j) pts)).getD col.val ops.zero) ≠ 0 := by
  set mons := monomialsListUpTo d D j
  set rows := ops.gsWeightedRows mons pts
  let u : Fin mons.length → F := fun col => (Q.coeff mons[col.val].2).coeff mons[col.val].1
  have hQsub : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ Sudan.monomialsUpTo d D j := by
    intro a b hab
    have hbdeg : b ≤ Q.natDegree :=
      Polynomial.le_natDegree_of_ne_zero fun hb0 => hab (hb0 ▸ Polynomial.coeff_zero a)
    have hbmin := hbdeg.trans hQdeg
    exact Finset.mem_filter.2 ⟨Sudan.mem_monomials.2
      ⟨(Nat.le_add_right a (d * b)).trans (hQwd a b hab), hbmin.trans (min_le_right j D),
        hQwd a b hab⟩, hbmin.trans (min_le_left j D)⟩
  have hQeq : Q = Sudan.bivariateOf mons.toFinset (fnOfCoeffs mons u) := by
    rw [toFinset_monomialsListUpTo]
    refine (Sudan.eq_bivariateOf hQsub).trans (Sudan.bivariateOf_congr fun m hm => ?_)
    have hmem : m ∈ mons := mem_monomialsListUpTo.2 hm
    have hidx : mons.idxOf m < mons.length := List.idxOf_lt_length_iff.2 hmem
    have hget : mons[mons.idxOf m] = m := List.getElem_idxOf hidx
    rw [fnOfCoeffs, dite_eq_left hmem]
    simp only [u, hget]
  have hu0 : u ≠ 0 := by
    intro hu
    apply hQ0
    rw [hQeq]
    refine (Sudan.bivariateOf_congr (c' := 0) fun m hm => ?_).trans (by
      simp only [Sudan.bivariateOf, Pi.zero_apply, map_zero, Finset.sum_const_zero])
    have hmem : m ∈ mons := by rwa [← List.mem_toFinset]
    have hidx : mons.idxOf m < mons.length := List.idxOf_lt_length_iff.2 hmem
    rw [fnOfCoeffs, dite_eq_left hmem]
    exact congrFun hu ⟨mons.idxOf m, hidx⟩
  have hker : Matrix.mulVec (Matrix.of fun (i : Fin rows.length) (col : Fin mons.length) =>
      toField (rows[i.val].getD col.val ops.zero)) u = 0 := by
    ext i
    simp only [Matrix.mulVec, Matrix.of_apply, Pi.zero_apply]
    have hmem : rows[i.val] ∈ rows := List.getElem_mem i.isLt
    simp only [rows, gsWeightedRows, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨⟨x, y, mult⟩, hp, rs, hrs, hrow⟩ := hmem
    have hrs' : rs.1 + rs.2 < mult := GuruswamiSudan.mem_multPairs.1 (mem_multPairsList.1 hrs)
    have hvan := hQvan (x, y, mult) hp rs.1 rs.2 hrs'
    rw [hQeq, coeff_coeff_shift_bivariateOf_fn h.toRingLawful (nodup_monomialsListUpTo d D j)]
      at hvan
    rw [← hvan]
    have hrow_eq :
        rows[i.val] = mons.map fun ab => ops.gsShiftEntry x y rs.1 rs.2 ab.1 ab.2 := by
      simpa only [rows, gsWeightedRows] using hrow.symm
    refine Finset.sum_congr rfl fun col _ => ?_
    dsimp only
    rw [hrow_eq, List.getD_eq_getElem _ _ (by simp only [List.length_map, col.isLt]),
      List.getElem_map]
  exact Function.ne_iff.1 (h.toField_kernelVec_ne_zero mons.length rows ⟨u, hu0, hker⟩)

private theorem find?_gsWeightedInterpolant_some_of_ok [DecidableEq α] (h : ops.Lawful toField q)
    (d D : ℕ) (pts : List (α × α × ℕ)) {j₀ : ℕ} (hj₀ : j₀ ≤ D)
    (hok : ∃ col : Fin (monomialsListUpTo d D j₀).length,
      toField ((ops.kernelVec (monomialsListUpTo d D j₀).length
        (ops.gsWeightedRows (monomialsListUpTo d D j₀) pts)).getD col.val ops.zero) ≠ 0) :
    ∃ j ≤ j₀,
      ((List.range (D + 1)).find? fun j' =>
        let mons := monomialsListUpTo d D j'
        let kv := ops.kernelVec mons.length (ops.gsWeightedRows mons pts)
        kv.any fun v => !decide (ops.norm v = ops.norm ops.zero)) = some j := by
  let ok : ℕ → Bool := fun j' =>
    let mons := monomialsListUpTo d D j'
    let kv := ops.kernelVec mons.length (ops.gsWeightedRows mons pts)
    kv.any fun v => !decide (ops.norm v = ops.norm ops.zero)
  have hok_j₀ : ok j₀ = true := by
    obtain ⟨col, hcol⟩ := hok
    have hlen : col.val < (ops.kernelVec (monomialsListUpTo d D j₀).length
        (ops.gsWeightedRows (monomialsListUpTo d D j₀) pts)).length := by
      rw [ops.length_kernelVec]
      exact col.isLt
    simp only [ok, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨_, List.getElem_mem hlen, ?_⟩
    rw [h.norm_eq_iff, h.toRing_zero]
    rwa [← List.getD_eq_getElem _ ops.zero hlen]
  have hnot : (List.range (D + 1)).find? ok ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.1 hnone j₀ (List.mem_range.2 (Nat.lt_succ_of_le hj₀))
    simp only [hok_j₀] at hfalse
    exact hfalse trivial
  obtain ⟨j, hj_eq⟩ := Option.ne_none_iff_exists'.1 hnot
  have hle : j ≤ j₀ := by
    by_contra hgt
    have hjlt : j₀ < j := Nat.lt_of_not_ge hgt
    obtain ⟨_, idx, hidx, hj_idx, hprev⟩ := List.find?_eq_some_iff_getElem.1 hj_eq
    have hidx_eq : idx = j := by simpa only [List.getElem_range] using hj_idx
    subst hidx_eq
    have hfalse := hprev j₀ hjlt
    simp only [List.getElem_range, hok_j₀] at hfalse
    cases hfalse
  exact ⟨j, hle, hj_eq⟩

namespace Lawful

/-- `gsWeightedInterpolant` always produces a bivariate polynomial of `(1, d)`-weighted degree
at most `D` (including when no nonzero kernel vector exists and `[]` is returned). -/
theorem weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant [DecidableEq α]
    (h : ops.Lawful toField q) (d D : ℕ) (pts : List (α × α × ℕ)) :
    Sudan.WeightedDegreeLE d D
      (bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts)) := by
  rw [gsWeightedInterpolant]
  dsimp only
  cases hfind : (List.range (D + 1)).find? _ with
  | none =>
    intro a b h0
    rw [Option.elim_none] at h0
    simp only [bivariateOfCoeffs, List.map_nil, ofCoeffList_nil, Polynomial.coeff_zero] at h0
    exact (h0 rfl).elim
  | some j =>
    rw [Option.elim_some, bivariateOfCoeffs_packMonomialCoeffs_eq_fnOfCoeffs h.toRingLawful
      (ops.length_kernelVec _ _)]
    exact Sudan.weightedDegreeLE_bivariateOf (Finset.filter_subset _ _) _

/-- Every output of `gsWeightedInterpolant` vanishes to order at least `mult` at each
`(x, y, mult)` in `pts`. -/
theorem vanishesToOrder_bivariateOfCoeffs_gsWeightedInterpolant [DecidableEq α]
    (h : ops.Lawful toField q) (d D : ℕ) (pts : List (α × α × ℕ)) :
    ∀ x y mult, (x, y, mult) ∈ pts → VanishesToOrder mult (toField x) (toField y)
      (bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts)) := by
  rw [gsWeightedInterpolant]
  dsimp only
  cases hfind : (List.range (D + 1)).find? _ with
  | none =>
    intro _ _ _ _ r s _
    rw [Option.elim_none]
    simp only [bivariateOfCoeffs, List.map_nil, ofCoeffList_nil, map_zero, Polynomial.coeff_zero]
  | some j =>
    rw [Option.elim_some]
    intro x y mult hmem
    exact vanishesToOrder_of_kernelVec h pts (x, y, mult) hmem

/-- **Weighted Guruswami–Sudan executable interpolation correctness.** Whenever the total
shifted-derivative constraint count `∑ i, mult_i * (mult_i + 1) / 2` is strictly below
`#(Sudan.monomials d D)`, `gsWeightedInterpolant` produces a nonzero weighted-multiplicity
Guruswami–Sudan interpolant (`Cslib.Code.GuruswamiSudan.IsWeightedInterpolant`). -/
theorem isWeightedInterpolant_bivariateOfCoeffs_gsWeightedInterpolant [DecidableEq α]
    (h : ops.Lawful toField q) {d D : ℕ} {pts : List (α × α × ℕ)}
    (hn : ∑ i : Fin pts.length,
        (Prod.snd ∘ Prod.snd) pts[i] * ((Prod.snd ∘ Prod.snd) pts[i] + 1) / 2 <
      #(Sudan.monomials d D)) :
    GuruswamiSudan.IsWeightedInterpolant
      (fun i : Fin pts.length => toField pts[i].1)
      (fun i : Fin pts.length => toField ((Prod.fst ∘ Prod.snd) pts[i]))
      (fun i : Fin pts.length => (Prod.snd ∘ Prod.snd) pts[i])
      d D (bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts)) := by
  have hlt : (ops.gsWeightedRows (monomialsList d D) pts).length < (monomialsList d D).length := by
    rw [length_gsWeightedRows, length_monomialsList]
    exact hn
  obtain ⟨col, hcol⟩ := h.exists_ne_zero_kernelVec_of_lt hlt
  obtain ⟨j, _, hj_eq⟩ := find?_gsWeightedInterpolant_some_of_ok h d D pts le_rfl ⟨col, hcol⟩
  have hj_ok : (let mons := monomialsListUpTo d D j
      let kv := ops.kernelVec mons.length (ops.gsWeightedRows mons pts)
      kv.any fun v => !decide (ops.norm v = ops.norm ops.zero)) = true :=
    (List.find?_eq_some_iff_getElem.1 hj_eq).1
  simp only [List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj_ok
  obtain ⟨v, hv_mem, hv_nz⟩ := hj_ok
  obtain ⟨col_v, hcol_v, hv_get⟩ := List.mem_iff_getElem.1 hv_mem
  have hmons_len : col_v < (monomialsListUpTo d D j).length := by
    simpa only [ops.length_kernelVec] using hcol_v
  have hv_ne0 : toField v ≠ 0 := fun h0 =>
    hv_nz ((h.norm_eq_iff _ _).2 (h0.trans h.toRing_zero.symm))
  have hne0 : bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts) ≠ 0 := by
    intro h0
    set mons := monomialsListUpTo d D j
    have hcoeff := congrArg (fun Q : F[X][Y] => (Q.coeff mons[col_v].2).coeff mons[col_v].1) h0
    rw [gsWeightedInterpolant] at hcoeff
    dsimp only at hcoeff
    have hm_sub : (mons[col_v].1, mons[col_v].2) ∈ Sudan.monomialsUpTo d D j :=
      mem_monomialsListUpTo.1 (List.getElem_mem hmons_len)
    rw [hj_eq, Option.elim_some,
      bivariateOfCoeffs_packMonomialCoeffs_eq_fnOfCoeffs h.toRingLawful (ops.length_kernelVec _ _),
      Sudan.coeff_coeff_bivariateOf,
      fnOfCoeffs_getElem (nodup_monomialsListUpTo d D j) _ ⟨col_v, hmons_len⟩] at hcoeff
    simp only [hm_sub, ↓reduceIte, Polynomial.coeff_zero] at hcoeff
    rw [List.getD_eq_getElem _ _ hcol_v, hv_get] at hcoeff
    exact hv_ne0 hcoeff
  refine ⟨hne0, weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant h d D pts, fun i => ?_⟩
  exact vanishesToOrder_bivariateOfCoeffs_gsWeightedInterpolant h d D pts
    pts[i].1 pts[i].2.1 pts[i].2.2 (List.getElem_mem i.isLt)

/-- **Least `Y`-degree minimality of `gsWeightedInterpolant`.** Every nonzero solution `Q'` of
`(1, d)`-weighted degree at most `D` (for arbitrary `d, D : ℕ`) has `Y`-degree at least that of
`gsWeightedInterpolant`. -/
theorem natDegree_bivariateOfCoeffs_gsWeightedInterpolant_le [DecidableEq α]
    (h : ops.Lawful toField q) {d D : ℕ} {pts : List (α × α × ℕ)} {Q' : F[X][Y]}
    (hQ0 : Q' ≠ 0) (hQwd : Sudan.WeightedDegreeLE d D Q')
    (hQvan : ∀ x y mult, (x, y, mult) ∈ pts → VanishesToOrder mult (toField x) (toField y) Q') :
    (bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts)).natDegree ≤ Q'.natDegree := by
  by_cases hQdeg : Q'.natDegree ≤ D
  · have hok := kernelVec_ne_zero_of_bivariate_sol h pts hQ0 hQwd (le_min le_rfl hQdeg)
      (fun p hp => hQvan p.1 p.2.1 p.2.2 hp)
    obtain ⟨j, hj_le, hj_eq⟩ := find?_gsWeightedInterpolant_some_of_ok h d D pts hQdeg hok
    have hdeg_j :
        (bivariateOfCoeffs toField (ops.gsWeightedInterpolant d D pts)).natDegree ≤ j := by
      rw [gsWeightedInterpolant]
      dsimp only
      rw [hj_eq, Option.elim_some]
      refine (natDegree_bivariateOfCoeffs_le toField _).trans ?_
      rw [packMonomialCoeffs, List.length_map, List.length_range, Nat.add_sub_cancel]
      exact min_le_left _ _
    exact hdeg_j.trans hj_le
  · have hbd := natDegree_bivariateOfCoeffs_gsWeightedInterpolant_le_bound ops toField d D pts
    omega

/-- **Uniform Guruswami–Sudan executable interpolation correctness.** Whenever
`|pts| * (m * (m + 1) / 2) < #(Sudan.monomials d D)`, `gsInterpolant` produces a valid
multiplicity-`m` Guruswami–Sudan interpolant (`Cslib.Code.GuruswamiSudan.IsInterpolant`). -/
theorem isInterpolant_bivariateOfCoeffs_gsInterpolant [DecidableEq α]
    (h : ops.Lawful toField q) {m d D : ℕ} {pts : List (α × α)}
    (hn : pts.length * (m * (m + 1) / 2) < #(Sudan.monomials d D)) :
    GuruswamiSudan.IsInterpolant
      (fun i : Fin pts.length => toField pts[i].1)
      (fun i : Fin pts.length => toField pts[i].2)
      m d D (bivariateOfCoeffs toField (ops.gsInterpolant m d D pts)) := by
  let ptsW := pts.map fun p => (p.1, p.2, m)
  have hnW : ∑ i : Fin ptsW.length,
      (Prod.snd ∘ Prod.snd) ptsW[i] * ((Prod.snd ∘ Prod.snd) ptsW[i] + 1) / 2 <
      #(Sudan.monomials d D) := by
    simpa only [ptsW, Fin.getElem_fin, List.getElem_map, Function.comp_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, List.length_map, smul_eq_mul] using hn
  have hW := isWeightedInterpolant_bivariateOfCoeffs_gsWeightedInterpolant h hnW
  refine ⟨hW.ne_zero, hW.weightedDegree_le, fun i => ?_⟩
  have hvan := hW.vanishes (i.cast (List.length_map _).symm)
  simpa only [gsInterpolant, ptsW, Fin.getElem_fin, List.getElem_map, Fin.val_cast,
    Function.comp_apply] using hvan

/-- Closed-form multiplicity-`m` Guruswami–Sudan executable interpolation certificate for `1 ≤ d`
and `|pts| * d * m * (m + 1) < (D + 1) * (D + 2)`. -/
theorem isInterpolant_bivariateOfCoeffs_gsInterpolant_of_lt [DecidableEq α]
    (h : ops.Lawful toField q) {m d D : ℕ} {pts : List (α × α)} (hd : 1 ≤ d)
    (hn : pts.length * d * m * (m + 1) < (D + 1) * (D + 2)) :
    GuruswamiSudan.IsInterpolant
      (fun i : Fin pts.length => toField pts[i].1)
      (fun i : Fin pts.length => toField pts[i].2)
      m d D (bivariateOfCoeffs toField (ops.gsInterpolant m d D pts)) :=
  isInterpolant_bivariateOfCoeffs_gsInterpolant h
    (GuruswamiSudan.card_mul_lt_card_monomials_of_lt hd hn)

/-- **Sudan executable interpolation correctness.** Whenever `|pts| < #(Sudan.monomials d D)`,
`sudanInterpolant` produces a valid Sudan interpolant (`Cslib.Code.Sudan.IsInterpolant`). -/
theorem isInterpolant_bivariateOfCoeffs_sudanInterpolant [DecidableEq α]
    (h : ops.Lawful toField q) {d D : ℕ} {pts : List (α × α)}
    (hn : pts.length < #(Sudan.monomials d D)) :
    Sudan.IsInterpolant
      (fun i : Fin pts.length => toField pts[i].1)
      (fun i : Fin pts.length => toField pts[i].2)
      d D (bivariateOfCoeffs toField (ops.sudanInterpolant d D pts)) :=
  (GuruswamiSudan.isInterpolant_one_iff_sudan).1
    (isInterpolant_bivariateOfCoeffs_gsInterpolant h (m := 1)
      (by simpa only [show (1 : ℕ) * (1 + 1) / 2 = 1 by decide, mul_one] using hn))

end Lawful

end AlgebraicCorrectness

/-! ### Polynomial-time certificates -/

namespace IsPolyTime

open ComputableInPolyTime

private theorem monomialsListUpTo_pt {γ : Type} {encIn : γ ↪ List Bool}
    {d D j : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => monomialsListUpTo (d x) (D x) (j x))
      encIn (encList (encProd encUnary encUnary)) := by
  have hmin : ComputableInPolyTime (fun x => min (j x) (D x) + 1) encIn encUnary :=
    unary_add' (unary_min' hj hD) (const 1)
  have hgrid : ComputableInPolyTime
      (fun x => (List.range (min (j x) (D x) + 1)).flatMap fun b =>
        (List.range (D x + 1)).map fun a => (a, b))
      encIn (encList (encProd encUnary encUnary)) := by
    refine flatMapWithInput (range.comp hmin) ?_
    refine mapWithInput (range.comp (unary_add' (by polytime) (const 1))) ?_
    polytime
  unfold _root_.Cslib.FieldOps.monomialsListUpTo
  refine filterWithInput hgrid ?_
  exact unary_le' (unary_add' (by polytime) (unary_mul' (by polytime) (by polytime)))
    (by polytime)

private theorem multPairsList_pt {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => multPairsList (m x))
      encIn (encList (encProd encUnary encUnary)) := by
  have hgrid : ComputableInPolyTime
      (fun x => (List.range (m x)).flatMap fun r => (List.range (m x)).map fun s => (r, s))
      encIn (encList (encProd encUnary encUnary)) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine mapWithInput (range.comp (by polytime)) ?_
    polytime
  unfold _root_.Cslib.FieldOps.multPairsList
  refine filterWithInput hgrid ?_
  exact unary_lt' (unary_add' (by polytime) (by polytime)) (by polytime)

private theorem gsShiftEntry_pt {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {x y : γ → α} {r sIdx a b : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hx : ComputableInPolyTime x encIn encα)
    (hy : ComputableInPolyTime y encIn encα)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hsIdx : ComputableInPolyTime sIdx encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun t => (ops (s t)).gsShiftEntry (x t) (y t) (r t) (sIdx t) (a t) (b t))
      encIn encα := by
  have hc1 := h.natCast hs (binary_choose' ha hr)
  have hc2 := h.natCast hs (binary_choose' hb hsIdx)
  have hsub1 := unary_sub' ha hr
  have hsub2 := unary_sub' hb hsIdx
  unfold _root_.Cslib.FieldOps.gsShiftEntry
  exact h.mul hs (h.mul hs hc1 hc2)
    (h.mul hs (h.pow hs hx (by polytime)) (h.pow hs hy (by polytime)))

private theorem gsWeightedRows_pt {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {mons : γ → List (ℕ × ℕ)}
    {pts : γ → List (α × α × ℕ)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hmons : ComputableInPolyTime mons encIn (encList (encProd encUnary encUnary)))
    (hpts : ComputableInPolyTime pts encIn (encList (encProd encα (encProd encα encUnary)))) :
    ComputableInPolyTime (fun t => (ops (s t)).gsWeightedRows (mons t) (pts t))
      encIn (encList (encList encα)) := by
  have hrw : ∀ (o : FieldOps α) (m : List (ℕ × ℕ)) (ps : List (α × α × ℕ)),
      o.gsWeightedRows m ps = ps.flatMap fun p =>
        (multPairsList p.2.2).map fun rs =>
          m.map fun ab => o.gsShiftEntry p.1 p.2.1 rs.1 rs.2 ab.1 ab.2 := by
    intro o m ps
    rw [gsWeightedRows]
  simp_rw [hrw]
  refine flatMapWithInput hpts ?_
  refine mapWithInput (multPairsList_pt (by polytime)) ?_
  refine mapWithInput (by polytime) ?_
  exact gsShiftEntry_pt h (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime)

private theorem packMonomialCoeffs_pt {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {D j : γ → ℕ}
    {mons : γ → List (ℕ × ℕ)} {cs : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hmons : ComputableInPolyTime mons encIn (encList (encProd encUnary encUnary)))
    (hcs : ComputableInPolyTime cs encIn (encList encα)) :
    ComputableInPolyTime (fun t => packMonomialCoeffs (ops (s t)) (D t) (j t) (mons t) (cs t))
      encIn (encList (encList encα)) := by
  unfold _root_.Cslib.FieldOps.packMonomialCoeffs
  have hmin : ComputableInPolyTime (fun t => min (j t) (D t) + 1) encIn encUnary :=
    unary_add' (unary_min' hj hD) (const 1)
  have hpairs : ComputableInPolyTime (fun t => (mons t).zip (cs t))
      encIn (encList (encProd (encProd encUnary encUnary) encα)) :=
    (zip (encProd encUnary encUnary) encα).comp (hmons.prod hcs)
  refine mapWithInput (range.comp hmin) ?_
  refine mapWithInput (range.comp (unary_add' (hD.comp (fst _ _)) (const 1))) ?_
  have hfind : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ =>
        ((mons p.1.1).zip (cs p.1.1)).find? fun q => decide (q.1 = (p.2, p.1.2)))
      (encProd (encProd encIn encUnary) encUnary)
      (encSilentOption (encProd (encProd encUnary encUnary) encα)) := by
    refine findWithInput (hpairs.comp ((fst _ _).comp (fst _ _))) ?_
    exact decide_eq'
      (left := fun w : ((γ × ℕ) × ℕ) × ((ℕ × ℕ) × α) => w.2.1)
      (right := fun w => (w.1.2, w.1.1.2))
      (encA := encProd (encProd (encProd encIn encUnary) encUnary)
        (encProd (encProd encUnary encUnary) encα))
      (encB := encProd encUnary encUnary) (by polytime) (by polytime)
  exact optionElimWithInput hfind (h.zero (hs.comp ((fst _ _).comp (fst _ _)))) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.gsWeightedInterpolant` with unary
`(d, D, mult_i)` and arbitrary field-parameter encoding `encπ`. -/
theorem gsWeightedInterpolant {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {d D : γ → ℕ} {pts : γ → List (α × α × ℕ)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList (encProd encα (encProd encα encUnary)))) :
    ComputableInPolyTime (fun x => (ops (s x)).gsWeightedInterpolant (d x) (D x) (pts x))
      encIn (encList (encList encα)) := by
  unfold _root_.Cslib.FieldOps.gsWeightedInterpolant
  have hmons : ComputableInPolyTime
      (fun p : γ × ℕ => monomialsListUpTo (d p.1) (D p.1) p.2)
      (encProd encIn encUnary) (encList (encProd encUnary encUnary)) :=
    monomialsListUpTo_pt (hd.comp (fst _ _)) (hD.comp (fst _ _)) (snd _ _)
  have hrows := gsWeightedRows_pt h (hs.comp (fst _ _)) hmons (hpts.comp (fst _ _))
  have hkv := h.kernelVec (hs.comp (fst _ _)) hmons.length_list' hrows
  have hfind : ComputableInPolyTime
      (fun x => (List.range (D x + 1)).find? fun j =>
        (let mons := monomialsListUpTo (d x) (D x) j
        let kv := (ops (s x)).kernelVec mons.length ((ops (s x)).gsWeightedRows mons (pts x))
        kv.any fun v => !decide ((ops (s x)).norm v = (ops (s x)).norm (ops (s x)).zero)))
      encIn (encSilentOption encUnary) := by
    refine findWithInput (range.comp (unary_add' hD (const 1))) ?_
    refine anyWithInput hkv ?_
    have heq : ComputableInPolyTime
        (fun w : (γ × ℕ) × α =>
          decide ((ops (s w.1.1)).norm w.2 = (ops (s w.1.1)).norm (ops (s w.1.1)).zero))
        (encProd (encProd encIn encUnary) encα) encBool :=
      decide_eq' (h.norm (hs.comp ((fst _ _).comp (fst _ _))) (snd _ _))
        (h.norm (hs.comp ((fst _ _).comp (fst _ _)))
          (h.zero (hs.comp ((fst _ _).comp (fst _ _)))))
    polytime
  exact optionElimWithInput hfind (const [])
    (packMonomialCoeffs_pt h (hs.comp (fst _ _)) (hD.comp (fst _ _)) (snd _ _) hmons hkv)

/-- Compositional polynomial-time certificate for `FieldOps.gsInterpolant` with unary `(m, d, D)`
and arbitrary field-parameter encoding `encπ` (specializing `m = 1` gives `sudanInterpolant`). -/
theorem gsInterpolant {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {m d D : γ → ℕ} {pts : γ → List (α × α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList (encProd encα encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).gsInterpolant (m x) (d x) (D x) (pts x))
      encIn (encList (encList encα)) := by
  unfold _root_.Cslib.FieldOps.gsInterpolant
  refine h.gsWeightedInterpolant hs hd hD ?_
  exact mapWithInput hpts (by polytime)

end IsPolyTime

open ComputableInPolyTime in
/-- **Polynomial-time weighted Guruswami–Sudan interpolation over `ZMod p` in binary `p`**:
computable in time polynomial in the binary bit-length `log p` of the prime `p` (`encNat p`),
unary `(d, D, mult_i)`, and the binary-encoded point list. -/
theorem computableInPolyTime_zmodBinOps_gsWeightedInterpolant :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) =>
        (zmodBinOps x.1).gsWeightedInterpolant x.2.1 x.2.2.1 x.2.2.2)
      (encProd encNat (encProd encUnary (encProd encUnary
        (encList (encProd encNat (encProd encNat encUnary))))))
      (encList (encList encNat)) :=
  zmodBinOps_isPolyTime.gsWeightedInterpolant (by polytime) (by polytime) (by polytime)
    (by polytime)

open ComputableInPolyTime in
/-- **Polynomial-time uniform Guruswami–Sudan interpolation over `ZMod p` in binary `p`**:
computable in time polynomial in `log p` (`encNat p`), unary `(m, d, D)`, and the binary-encoded
point list (`m = 1` gives `sudanInterpolant`). -/
theorem computableInPolyTime_zmodBinOps_gsInterpolant :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) =>
        (zmodBinOps x.1).gsInterpolant x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encProd encNat (encProd encUnary (encProd encUnary (encProd encUnary
        (encList (encProd encNat encNat))))))
      (encList (encList encNat)) :=
  zmodBinOps_isPolyTime.gsInterpolant (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime)

end Cslib.FieldOps
