/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntry
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Decoding the public bit vectors of a torus entry

The public representation keeps leading zeros and gives each coordinate as a list of
bits in little-endian order. The conversion to ordinary raw naturals runs in polynomial
bit time. The separate raw checker handles invalid values.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow Turing.MultiTapeTM ComputableInPolyTime

/-- The common data for a shifted support test and the public fixed-width words for one axis. -/
structure PublicTorusAxis where
  /-- Frobenius power. -/
  power : ℕ
  /-- Width of the support box. -/
  width : ℕ
  /-- Order of the auxiliary unit group. -/
  unitOrder : ℕ
  /-- Common shift in the stored source and target coordinates. -/
  offset : ℕ
  /-- Source coordinate in little-endian bits. -/
  source : List Bool
  /-- Target coordinate in little-endian bits. -/
  target : List Bool
  /-- Monomial coordinate in little-endian bits. -/
  monomial : List Bool
  /-- One fixed-width public bit word per guessed prime residue. -/
  point : List (List Bool)

/-- This encoding retains every supplied bit, including leading zeros. -/
enc_structure encPublicTorusAxis : PublicTorusAxis where
  power : encNat,
  width : encNat,
  unitOrder : encNat,
  offset : encNat,
  source : encBits,
  target : encBits,
  monomial : encBits,
  point : (encList encBits)

/-- The raw support check and residue words for one axis. -/
@[expose] def PublicTorusAxis.raw (a : PublicTorusAxis) : RawTorusAxis :=
  ⟨⟨a.power, a.width, a.unitOrder, ofBits a.source, ofBits a.target, a.offset,
      ofBits a.monomial⟩, a.point.map ofBits⟩

/-- Public words and shared advice for the raw entry call. -/
structure PublicTorusEntry where
  /-- Prime modulus. -/
  modulus : ℕ
  /-- Number of power digits supplied to the arithmetic code per axis. -/
  digits : ℕ
  /-- The coordinates and guesses in the circuit's axis order. -/
  axes : List PublicTorusAxis
  /-- The prime coordinates of one in the auxiliary basis. -/
  one : List ℕ
  /-- Runtime source basis coordinates. -/
  sourceRows : List (List ℕ)
  /-- Runtime target projection rows. -/
  targetRows : List (List ℕ)
  /-- Source basis index as a fixed-width word. -/
  source : List Bool
  /-- Target basis index as a fixed-width word. -/
  target : List Bool
  /-- Bounded compiled prime-field circuit. -/
  code : List (ArithOp ℕ × List ℕ) × List ℕ
  /-- A fixed-width public comparison guess. -/
  guess : List Bool

/-- The digit count is unary, other natural advice is binary, and public words keep all bits. -/
enc_structure encPublicTorusEntry : PublicTorusEntry where
  modulus : encNat,
  digits : encUnary,
  axes : (encList encPublicTorusAxis),
  one : (encList encNat),
  sourceRows : (encList (encList encNat)),
  targetRows : (encList (encList encNat)),
  source : encBits,
  target : encBits,
  code : (Circuit.encCode (ArithOp.encoding encNat)),
  guess : encBits

/-- Decode the public words to binary naturals for the raw checker.
The advice, including the unary digit count, is unchanged. -/
@[expose] def PublicTorusEntry.raw (a : PublicTorusEntry) : RawTorusEntry :=
  ⟨a.modulus, a.digits, a.axes.map PublicTorusAxis.raw, a.one, a.sourceRows, a.targetRows,
    ofBits a.source, ofBits a.target, a.code, ofBits a.guess⟩

private theorem computableInPolyTime_publicTorusAxis :
    ComputableInPolyTime PublicTorusAxis.raw encPublicTorusAxis encRawTorusAxis := by
  have h := id' (encIn := encPublicTorusAxis)
  have hrow := encEntryCoordinateQuery_mk_polyTime
    (encPublicTorusAxis_power_polyTime h) (encPublicTorusAxis_width_polyTime h)
    (encPublicTorusAxis_unitOrder_polyTime h)
    (bitsToNat.comp (encPublicTorusAxis_source_polyTime h))
    (bitsToNat.comp (encPublicTorusAxis_target_polyTime h))
    (encPublicTorusAxis_offset_polyTime h)
    (bitsToNat.comp (encPublicTorusAxis_monomial_polyTime h))
  exact encRawTorusAxis_mk_polyTime hrow
    ((map bitsToNat).comp (encPublicTorusAxis_point_polyTime h))

/-- The complete raw frame is assembled in polynomial bit time. -/
theorem computableInPolyTime_publicTorusEntry :
    ComputableInPolyTime PublicTorusEntry.raw encPublicTorusEntry encRawTorusEntry := by
  have h := id' (encIn := encPublicTorusEntry)
  exact encRawTorusEntry_mk_polyTime
    (encPublicTorusEntry_modulus_polyTime h) (encPublicTorusEntry_digits_polyTime h)
    ((map computableInPolyTime_publicTorusAxis).comp (encPublicTorusEntry_axes_polyTime h))
    (encPublicTorusEntry_one_polyTime h) (encPublicTorusEntry_sourceRows_polyTime h)
    (encPublicTorusEntry_targetRows_polyTime h)
    (bitsToNat.comp (encPublicTorusEntry_source_polyTime h))
    (bitsToNat.comp (encPublicTorusEntry_target_polyTime h))
    (encPublicTorusEntry_code_polyTime h)
    (bitsToNat.comp (encPublicTorusEntry_guess_polyTime h))

end Cslib.Circuits.Arithmetic.ParseTable
