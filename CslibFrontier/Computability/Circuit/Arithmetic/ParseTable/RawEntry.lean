/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ProjectedModularEvaluation
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow
import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolCall
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Raw binary checks and initialization of a torus-entry query

The processor checks each guessed residue against the supplied modulus and rejects
the zero vector. It obtains each exponent from the shifted row and monomial
coordinates. Advice stores the coordinates of one and the two basis
tables. A boxed query is assembled in axis order, each point followed by its
powering digits, with the selected source-basis row at the end.

## Main definitions

* `RawTorusAxis` and `RawTorusEntry` carry the data encoded by `encRawTorusAxis` and
  `encRawTorusEntry`. The advice and modulus are supplied inputs.
* `rawTorusAxisValid` checks one row and `rawTorusAxisInputs` builds its input block.
* `RawTorusEntry.accepts` tests the guess using `RawTorusEntry.inputs` and `RawTorusEntry.weights`.

## Main results

* `rawTorusAxisValid_iff` characterizes a successful coordinate check.
* `computableInPolyTime_RawTorusEntry_accepts` gives the binary verifier.
* `exists_rawTorusEntry_scratch_call` runs the check in a bounded window with an outside frame.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow Turing.MultiTapeTM Cslib.Encoding ComputableInPolyTime

/-- One shifted box query and the guessed prime residues of its torus coordinate. -/
structure RawTorusAxis where
  /-- Shifted row and exponent query. -/
  row : EntryCoordinateQuery
  /-- Guessed residues for this coordinate, in basis order. -/
  point : List ℕ

/-- The encoding keeps the row words binary and charges every guess in the vector. -/
enc_structure encRawTorusAxis : RawTorusAxis where
  row : encEntryCoordinateQuery,
  point : (encList encNat)

/-- The raw coordinates and comparison guess, together with the common evaluator advice. -/
structure RawTorusEntry where
  /-- Prime modulus. -/
  modulus : ℕ
  /-- Number of digit wires for each power, charged in unary. -/
  digits : ℕ
  /-- The torus coordinates in axis order. -/
  axes : List RawTorusAxis
  /-- Prime coordinates of one in the auxiliary basis. -/
  one : List ℕ
  /-- Rows giving the auxiliary coordinates of the base-field basis. -/
  sourceRows : List (List ℕ)
  /-- Rows giving each projection functional on the auxiliary basis. -/
  targetRows : List (List ℕ)
  /-- Row number of the input basis element. -/
  source : ℕ
  /-- Row number of the output coordinate. -/
  target : ℕ
  /-- Shared straight-line prime-field code. -/
  code : List (ArithOp ℕ × List ℕ) × List ℕ
  /-- The natural represented by the comparison bits. -/
  guess : ℕ

/-- The digit count is unary. Residues and row indices are binary. -/
enc_structure encRawTorusEntry : RawTorusEntry where
  modulus : encNat,
  digits : encUnary,
  axes : (encList encRawTorusAxis),
  one : (encList encNat),
  sourceRows : (encList (encList encNat)),
  targetRows : (encList (encList encNat)),
  source : encNat,
  target : encNat,
  code : (Circuit.encCode (ArithOp.encoding encNat)),
  guess : encNat

/-- The per-axis check enforces the torus residue format, support box, and allotted power digits. -/
@[expose] def rawTorusAxisValid (p b w : ℕ) (a : RawTorusAxis) : Bool :=
  let ⟨row, point⟩ := a
  (decide (point.length = b) && point.all (fun x => decide (x < p))) &&
    (point.any (fun x => decide (0 < x)) &&
      (row.checkedPower.isSome && decide ((row.checkedPower.getD 0).size ≤ w)))

/-- Each axis starts with the point, followed by one vector per low-endian exponent bit. -/
@[expose] def rawTorusAxisInputs (w : ℕ) (one : List ℕ) (a : RawTorusAxis) : List ℕ :=
  let ⟨row, point⟩ := a
  point ++ ((List.range w).map fun j =>
    if (row.checkedPower.getD 0).testBit j then one else List.replicate one.length 0).flatten

/-- All inputs in the wire order of the compiled field circuit. -/
@[expose] def RawTorusEntry.inputs (a : RawTorusEntry) : List ℕ :=
  (a.axes.map (rawTorusAxisInputs a.digits a.one)).flatten ++ a.sourceRows.getD a.source []

/-- The target basis row supplies the output functional. -/
@[expose] def RawTorusEntry.weights (a : RawTorusEntry) : List ℕ :=
  a.targetRows.getD a.target []

/-- Reject invalid torus, box, basis-index and comparison guesses before evaluating a summand. -/
@[expose] def RawTorusEntry.accepts (a : RawTorusEntry) : Bool :=
  (decide (a.guess < a.modulus) && decide (a.source < a.sourceRows.length) &&
    decide (a.target < a.targetRows.length)) &&
  (a.axes.all (rawTorusAxisValid a.modulus a.one.length a.digits) &&
    acceptsProjectedModularEval (((a.modulus, a.inputs, a.code), a.weights), a.guess))

private theorem rawTorusAxisValid_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × RawTorusAxis => rawTorusAxisValid q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encNat (encProd encUnary encUnary)) encRawTorusAxis) encBool := by
  let enc := encProd (encProd encNat (encProd encUnary encUnary)) encRawTorusAxis
  have hp : ComputableInPolyTime (fun q => q.1.1) enc encNat := (fst _ _).fst'
  have hpoint : ComputableInPolyTime (fun q => q.2.point) enc (encList encNat) :=
    encRawTorusAxis_point_polyTime (snd _ _)
  have hpower : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × RawTorusAxis => q.2.row.checkedPower)
      enc (Turing.MultiTapeTM.encOption encNat) :=
    computableInPolyTime_entryCoordinateCheckedPower.comp (encRawTorusAxis_row_polyTime (snd _ _))
  have hres := allWith (test := fun r : ℕ × ℕ => decide (r.2 < r.1))
    (binary_lt' (snd _ _) (fst _ _)) hp hpoint
  have hnz := anyWithInput (test := fun _ x => decide (0 < x)) hpoint
    (binary_lt' (const 0) (snd enc encNat))
  unfold rawTorusAxisValid
  exact bool_and' (bool_and' (unary_decide_eq (by fun_prop) (by fun_prop)) hres)
    (bool_and' hnz (bool_and' (optionIsSome hpower)
      (unary_le' (binary_size.comp (optionGetDWithInput hpower (const 0))) (by fun_prop))))

private theorem rawTorusAxisInputs_polyTime :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × RawTorusAxis =>
      rawTorusAxisInputs q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) encRawTorusAxis) (encList encNat) := by
  let enc := encProd (encProd encUnary (encList encNat)) encRawTorusAxis
  have hone : ComputableInPolyTime (fun q => q.1.2) enc (encList encNat) := (fst _ _).snd'
  have hpower : ComputableInPolyTime (fun q : (ℕ × List ℕ) × RawTorusAxis => q.2.row.checkedPower)
      enc (Turing.MultiTapeTM.encOption encNat) :=
    computableInPolyTime_entryCoordinateCheckedPower.comp (encRawTorusAxis_row_polyTime (snd _ _))
  have hdigit := ite
    (binary_testBit ((optionGetDWithInput hpower (const 0)).comp (fst enc encUnary))
      (snd enc encUnary))
    (hone.comp (fst enc encUnary))
    (replicate (((ComputableInPolyTime.length encNat).comp hone).comp (fst enc encUnary)) (const 0))
  exact listAppend' (by fun_prop) ((flatten encNat).comp (mapWithInput (by fun_prop) hdigit))

/-- Raw box checks, basis lookups, powering-digit initialization and modular comparison are
one polynomial-time Boolean computation. -/
theorem computableInPolyTime_RawTorusEntry_accepts :
    ComputableInPolyTime RawTorusEntry.accepts encRawTorusEntry encBool := by
  unfold RawTorusEntry.accepts RawTorusEntry.inputs RawTorusEntry.weights
  have haxes := allWith rawTorusAxisValid_polyTime
    (by fun_prop : ComputableInPolyTime
      (fun a : RawTorusEntry => (a.modulus, a.one.length, a.digits))
      encRawTorusEntry (encProd encNat (encProd encUnary encUnary)))
    (encRawTorusEntry_axes_polyTime id')
  have haxisInputs := mapWithInput (encA := encRawTorusAxis) (encB := encList encNat)
    (f := fun (a : RawTorusEntry) axis => rawTorusAxisInputs a.digits a.one axis)
    (encRawTorusEntry_axes_polyTime id')
    (rawTorusAxisInputs_polyTime.comp
      ((((encRawTorusEntry_digits_polyTime id').prod
        (encRawTorusEntry_one_polyTime id')).comp (fst _ _)).prod (snd _ _)))
  have hinit : ComputableInPolyTime
      (fun a : RawTorusEntry =>
        (a.axes.map (rawTorusAxisInputs a.digits a.one)).flatten ++ a.sourceRows.getD a.source [])
      encRawTorusEntry (encList encNat) :=
    listAppend' ((flatten encNat).comp haxisInputs) (listGetD_binary [] (by fun_prop) (by fun_prop))
  have hweights : ComputableInPolyTime (fun a : RawTorusEntry => a.targetRows.getD a.target [])
      encRawTorusEntry (encList encNat) :=
    listGetD_binary [] (by fun_prop) (by fun_prop)
  have hsCount : ComputableInPolyTime (fun a : RawTorusEntry => a.sourceRows.length)
      encRawTorusEntry encNat := unary_to_binary.comp (by fun_prop)
  have htCount : ComputableInPolyTime (fun a : RawTorusEntry => a.targetRows.length)
      encRawTorusEntry encNat := unary_to_binary.comp (by fun_prop)
  exact bool_and' (bool_and' (bool_and' (by fun_prop) (by fun_prop)) (by fun_prop))
    (bool_and' haxes (computableInPolyTime_acceptsProjectedModularEval.comp (by fun_prop)))


/-- A uniform input length bound gives a fixed scratch reservation and clock.
The window program initializes its own registers and preserves all outside memory. -/
theorem exists_rawTorusEntry_scratch_call :
    ∃ (r : ℕ) (code : Cslib.WordRAM.Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ (a : RawTorusEntry) (U W b : ℕ) (x : Cslib.WordRAM.Data (r + 2)),
        let input := (encRawTorusEntry a).map Bool.toNat
        (encRawTorusEntry a).length ≤ U →
        b + L U ≤ 2 ^ W →
        x.regs Cslib.WordRAM.ExactMemoryWindow.base = b →
        (∀ j < L U, x.mem (b + j) = (Cslib.WordRAM.Data.init input : Cslib.WordRAM.Data r).mem j) →
        ∃ y, Cslib.WordRAM.ExecWithin W code x y (T U) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < b ∨ b + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, code, out, T, L, hT, hL, he⟩ :=
    computableInPolyTime_RawTorusEntry_accepts.exists_exactWordRAM_bool_window
  obtain ⟨c, d, hbound⟩ := polynomiallyBounded_iff_le.mp (hT.max hL)
  let limit := fun n : ℕ => c * (n + 1) ^ d
  have hlimit : PolynomiallyBounded limit := .of_forall_le c d fun _ => le_rfl
  refine ⟨r, code, out, limit, limit, hlimit, hlimit, ?_⟩
  intro a U W b x input hU hfit hbase hmem
  obtain ⟨ht, hl⟩ := max_le_iff.mp ((hbound _).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hU) d)))
  obtain ⟨y, hy, hout, hframe⟩ := he a W b x ((Nat.add_le_add_left hl b).trans hfit)
    hbase (fun j hj => hmem j (hj.trans_le hl))
  exact ⟨y, hy.mono ht, hout, fun j hj =>
    hframe j (hj.imp_right ((Nat.add_le_add_left hl b).trans ·))⟩

/-- A per-axis word passes exactly when it is a canonical nonzero residue vector
and the support check returns an exponent fitting the powering wires. -/
theorem rawTorusAxisValid_iff (p b w : ℕ) (row : EntryCoordinateQuery) (point : List ℕ) :
    rawTorusAxisValid p b w ⟨row, point⟩ = true ↔
      point.length = b ∧ (∀ x ∈ point, x < p) ∧ (∃ x ∈ point, 0 < x) ∧
        ∃ e, row.checkedPower = some e ∧ e < 2 ^ w := by
  simp only [rawTorusAxisValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true]
  cases row.checkedPower <;> simp [Nat.size_le, and_assoc]

end Cslib.Circuits.Arithmetic.ParseTable

end
