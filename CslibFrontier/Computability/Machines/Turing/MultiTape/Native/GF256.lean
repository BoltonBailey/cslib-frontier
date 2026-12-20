/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Power
public import CslibFrontier.Foundations.FieldTheory.Finite.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Executable bytes for the degree-eight binary field

`Cslib.GF256.Byte` is the canonical little-endian polynomial-basis byte for
`F₂[X] / (X⁸ + X⁴ + X³ + X + 1)`.  Its operations are executable list algorithms:
addition is byte XOR and multiplication folds the existing `Cslib.modStep` reduction by the
source modulus `0x11b`.  Exponentiation is the little-endian square-and-multiply fold; inversion
is exponentiation by `254`, with `0⁻¹ = 0`, and division inherits that total convention.

The semantic theorems identify every operation with the existing `Cslib.BinaryField 8`.  The
native compiler section retains concrete finite-control transition tables rather than selecting
machines from finite-domain computability.  Binary-operation inputs are exactly the two raw
eight-bit words concatenated; their fixed widths make framing unnecessary.

## Main definitions

* `Cslib.GF256.Byte`, `.encoding`, `.pairEncoding`, `.powEncoding`: canonical raw encodings.
* `Cslib.GF256.add`, `.mul`, `.pow`, `.inv`, `.div`: executable field operations.
* `Cslib.GF256.equivBinaryField`: the existing power-basis equivalence with `BinaryField 8`.
* `Cslib.GF256.Native.binaryCompiler`: a constructive retained table for any binary byte
  operation, with exact static-size, time and workspace coordinates.
* `Cslib.GF256.Native.invCompiler`: the retained fixed-width inversion table.
* `Cslib.GF256.Native.powCompiler`: the retained streaming exponentiation table.

## Main results

* `Cslib.GF256.bits_ofBits`, `.ofBits_bits`: exact-width codec laws.
* `Cslib.GF256.field_add`, `.field_mul`, `.field_pow`, `.field_inv`, `.field_div`: semantic
  refinement to `BinaryField 8`.
* `Cslib.GF256.Native.computesInTimeAndSpace_binaryTable`: the retained table computes its
  operation in 41 steps and zero workspace.
* `Cslib.GF256.Native.computesInTimeAndSpace_unaryTable`: fixed-width unary operations take 25
  steps and zero workspace.
* `Cslib.GF256.Native.computesInTimeAndSpace_powTable`: exponentiation has clock
  `2 * inputLength + 10` and zero workspace.
* `Cslib.GF256.Native.invCompiler_resourceBounds`, `.powCompiler_resourceBounds`: checked tape,
  state, transition-row and whole-program bounds for the retained inversion and exponentiation
  compilers.
* `Cslib.GF256.Native.computableInPolyTime_binary`, `.computableInPolyTime_unary`, and
  `.computableInPolyTime_pow`: the corresponding asymptotic witnesses.
-/

public section

namespace Cslib.GF256

open BitString Polynomial

/-- A polynomial-basis byte, numbered by its eight coefficients least significant first. -/
abbrev Byte := Fin 256

/-- The eight little-endian coefficients of a byte. -/
@[expose] def bits (a : Byte) : List Bool := lowBits 8 a.val

@[simp]
theorem length_bits (a : Byte) : (bits a).length = 8 := by simp [bits]

/-- Read the first eight little-endian coefficients, padding a short word and truncating a long
word. -/
@[expose] def ofBits (word : List Bool) : Byte :=
  BitString.equivFin 8 (BitString.ofList 8 word)

/-- Encoding and then decoding a byte is exact. -/
@[simp]
theorem ofBits_bits (a : Byte) : ofBits (bits a) = a := by
  change BitString.equivFin 8 (BitString.ofList 8 (lowBits 8 a.val)) = a
  rw [lowBits_eq_ofFn_equivFin_symm, BitString.ofList_ofFn, Equiv.apply_symm_apply]

/-- Decoding and re-encoding an exact eight-bit word is exact. -/
theorem bits_ofBits {word : List Bool} (hword : word.length = 8) :
    bits (ofBits word) = word := by
  rw [bits, ofBits, lowBits_eq_ofFn_equivFin_symm, Equiv.symm_apply_apply]
  exact BitString.ofFn_ofList hword

/-- Canonical raw eight-bit encoding of a byte. -/
@[expose] def encoding : Byte ↪ List Bool where
  toFun := bits
  inj' a b h := by
    rw [← ofBits_bits a, ← ofBits_bits b, h]

/-- Two canonical bytes concatenated without a delimiter: bits `0…7` are the left operand and
bits `8…15` are the right operand. -/
def pairBits (input : Byte × Byte) : List Bool := bits input.1 ++ bits input.2

@[simp]
theorem length_pairBits (input : Byte × Byte) : (pairBits input).length = 16 := by
  simp [pairBits]

/-- Canonical raw sixteen-bit encoding of a pair of bytes. -/
@[expose] def pairEncoding : Byte × Byte ↪ List Bool where
  toFun := pairBits
  inj' left right h := by
    obtain ⟨hleft, hright⟩ := List.append_inj h (by simp)
    exact Prod.ext (encoding.injective hleft) (encoding.injective hright)

/-- A byte followed by a little-endian, unframed binary exponent.  The first eight bits are always
the base, so the variable-length suffix is unambiguous. -/
def powBits (input : Byte × ℕ) : List Bool := bits input.1 ++ input.2.bits

@[simp]
theorem length_powBits (input : Byte × ℕ) :
    (powBits input).length = 8 + input.2.bits.length := by
  simp [powBits]

/-- Canonical encoding of a byte and a natural exponent. -/
@[expose] def powEncoding : Byte × ℕ ↪ List Bool where
  toFun := powBits
  inj' left right h := by
    have hleft : bits left.1 = bits right.1 := by
      simpa [powBits] using congrArg (List.take 8) h
    have hright : left.2.bits = right.2.bits := by
      simpa [powBits] using congrArg (List.drop 8) h
    apply Prod.ext (encoding.injective hleft)
    simpa using congrArg lsbValue hright

/-- Coefficients of `X⁸ + X⁴ + X³ + X + 1`, constant term first. -/
@[expose] def modulusBits : List Bool :=
  [true, true, false, true, true, false, false, false, true]

/-- The lower eight coefficients of the source modulus `0x11b`. -/
private def modulusLow : List Bool := [true, true, false, true, true, false, false, false]

/-- Byte addition is coefficient-wise XOR. -/
@[expose] def add (input : Byte × Byte) : Byte :=
  ofBits (List.zipWith xor (bits input.1) (bits input.2))

/-- The byte representation of addition is exactly pointwise XOR. -/
theorem bits_add (input : Byte × Byte) :
    bits (add input) = List.zipWith xor (bits input.1) (bits input.2) := by
  apply bits_ofBits
  simp

/-- Byte multiplication: shift-and-reduce the first operand once for every coefficient of the
second, accumulating the selected powers by XOR. -/
@[expose] def mul (input : Byte × Byte) : Byte :=
  ofBits (modMulBits modulusBits (bits input.1) (bits input.2))

private theorem length_mulWord (input : Byte × Byte) :
    (modMulBits modulusBits (bits input.1) (bits input.2)).length = 8 :=
  length_modMulBits modulusBits (bits input.1) (bits input.2) (by simp [modulusBits])

/-- The byte representation of multiplication is `modMulBits` modulo `modulusBits`. -/
theorem bits_mul (input : Byte × Byte) :
    bits (mul input) = modMulBits modulusBits (bits input.1) (bits input.2) :=
  bits_ofBits (length_mulWord input)

/-- One little-endian square-and-multiply round: square the current power and optionally multiply
it into the accumulator. -/
@[expose] def powStep (state : Byte × Byte) (bit : Bool) : Byte × Byte :=
  BitString.powStep (fun a b => mul (a, b)) state bit

/-- Exponentiation by the little-endian binary digits of the exponent. -/
@[expose] def pow (input : Byte × ℕ) : Byte :=
  (input.2.bits.foldl powStep (input.1, ⟨1, by norm_num⟩)).2

/-- Total inversion, with `inv 0 = 0`, by the finite-field exponent `254`. -/
@[expose] def inv (a : Byte) : Byte := pow (a, 254)

/-- Total division, with division by zero returning zero. -/
@[expose] def div (input : Byte × Byte) : Byte := mul (input.1, inv input.2)

/-! ### The source modulus and semantic field refinement -/

/-- The executable coefficient list is the modulus of `BinaryField 8`. -/
theorem polyOfBits_modulusBits : polyOfBits modulusBits = leastIrreducible 8 := by
  rw [modulusBits, show
      [true, true, false, true, true, false, false, false, true] = lowBits 9 283 by decide,
    polyOfBits_lowBits (by norm_num), ← leastIrreducible_eight]

/-- The existing power-basis numbering of `BinaryField 8` by bytes. -/
@[expose] noncomputable def equivBinaryField : BinaryField 8 ≃ Byte :=
  BinaryField.equivFin (w := 8) (by norm_num)

/-- Interpret a byte as the corresponding element of `BinaryField 8`. -/
@[expose] noncomputable def field (a : Byte) : BinaryField 8 := equivBinaryField.symm a

private theorem field_eq_mk (a : Byte) :
    field a = AdjoinRoot.mk (leastIrreducible 8) (polyOfBits (bits a)) := by
  rw [field, equivBinaryField, BinaryField.equivFin_symm_eq_mk_polyOfCode,
    ← polyOfBits_lowBits (width := 8) (code := a.val) (by omega)]
  rw [bits]

/-- Executable byte addition refines addition in `BinaryField 8`. -/
theorem field_add (input : Byte × Byte) :
    field (add input) = field input.1 + field input.2 := by
  rw [field_eq_mk, bits_add, polyOfBits_zipWith_xor (by simp), field_eq_mk, field_eq_mk,
    map_add]

/-- Executable shift-and-reduce multiplication refines multiplication in `BinaryField 8`. -/
theorem field_mul (input : Byte × Byte) :
    field (mul input) = field input.1 * field input.2 := by
  rw [field_eq_mk, bits_mul, field_eq_mk, field_eq_mk, ← map_mul]
  have h := (modMulBits_spec modulusLow (bits input.1) (bits input.2) (by simp [modulusLow])).2.2
  have hmod : polyOfBits (modulusLow ++ [true]) = leastIrreducible 8 := polyOfBits_modulusBits
  rw [AdjoinRoot.mk_eq_mk] at h ⊢
  rwa [← hmod]

private theorem field_one : field ⟨1, by norm_num⟩ = 1 := by
  rw [field_eq_mk, bits, polyOfBits_lowBits (by norm_num), polyOfCode_one]
  exact map_one _

/-- Executable square-and-multiply exponentiation refines exponentiation in `BinaryField 8`. -/
theorem field_pow (input : Byte × ℕ) :
    field (pow input) = field input.1 ^ input.2 := by
  unfold pow
  delta powStep
  rw [map_foldl_powStep_snd field (fun a b => field_mul (a, b)),
    lsbValue_bits, field_one, one_mul]

/-- Executable exponent-254 inversion refines field inversion, including `0⁻¹ = 0`. -/
theorem field_inv (a : Byte) : field (inv a) = (field a)⁻¹ := by
  rw [inv, field_pow]
  by_cases ha : field a = 0
  · simp [ha]
  · have h := Cslib.ForMathlib.FiniteField.pow_card_sub_two_eq_inv (field a) ha
    rw [BinaryField.card (w := 8) (by norm_num)] at h
    norm_num at h ⊢
    exact h

/-- Executable total division refines field division, with division by zero equal to zero. -/
theorem field_div (input : Byte × Byte) :
    field (div input) = field input.1 / field input.2 := by
  rw [div, field_mul, field_inv, div_eq_mul_inv]

/-! ### Retained native byte machines -/

namespace Native

open Turing MultiTapeTM MultiTapeTM.Internal

/-- Constructive numeric encoding of an eight-bit finite-control word. -/
private def wordStateEncoding : BitString 8 ↪ ℕ :=
  (BitString.equivFin 8).toEmbedding.trans Fin.valEmbedding

/-- The three phases of a fixed-width binary byte operation: read the left word, read the right
word, then emit the result. -/
inductive BinaryControl where
  | left (index : Fin 8) (word : BitString 8)
  | right (left : BitString 8) (index : Fin 8) (word : BitString 8)
  | emit (word : BitString 8) (index : Fin 8)
  deriving Fintype

private def binaryControlView : BinaryControl →
    (Fin 8 × BitString 8) ⊕
      ((BitString 8 × Fin 8 × BitString 8) ⊕ (BitString 8 × Fin 8))
  | .left index word => .inl (index, word)
  | .right left index word => .inr (.inl (left, index, word))
  | .emit word index => .inr (.inr (word, index))

private theorem binaryControlView_injective : Function.Injective binaryControlView := by
  intro left right h
  cases left <;> cases right <;> simp_all [binaryControlView]

/-- Constructive numeric encoding of every fixed-width binary-operation control state. -/
def binaryControlEncoding : BinaryControl ↪ ℕ :=
  (Function.Embedding.mk binaryControlView binaryControlView_injective).trans
    (NativeCompiler.sumStateEncoding
      (NativeCompiler.prodStateEncoding Fin.valEmbedding wordStateEncoding)
      (NativeCompiler.sumStateEncoding
        (NativeCompiler.prodStateEncoding wordStateEncoding
          (NativeCompiler.prodStateEncoding Fin.valEmbedding wordStateEncoding))
        (NativeCompiler.prodStateEncoding wordStateEncoding Fin.valEmbedding)))

/-- Transition table for a fixed-width binary byte operation. -/
private def binaryAction (f : Byte × Byte → Byte) (state : BinaryControl)
    (symbol : Option Bool) : Action 0 Bool BinaryControl :=
  match state with
  | .left index word =>
      let word' := Function.update word index (symbol.getD false)
      if h : index.val + 1 < 8 then
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.left ⟨index.val + 1, h⟩ word') }
      else
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.right word' ⟨0, by omega⟩ (fun _ => false)) }
  | .right left index word =>
      let word' := Function.update word index (symbol.getD false)
      if h : index.val + 1 < 8 then
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.right left ⟨index.val + 1, h⟩ word') }
      else
        let result := (BitString.equivFin 8).symm
          (f (BitString.equivFin 8 left, BitString.equivFin 8 word'))
        { inputTape := 1
          workTapes := Fin.elim0
          output := some (result ⟨0, by omega⟩)
          state := some (.emit result ⟨1, by omega⟩) }
  | .emit word index =>
      if h : index.val + 1 < 8 then
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := some (.emit word ⟨index.val + 1, h⟩) }
      else
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := none }

/-- Direct zero-work-tape table for a fixed-width binary byte operation.  Its transition function
contains the operation at the unique point where both eight-bit operands have been read. -/
private def binaryCoreTable (f : Byte × Byte → Byte) :
    MultiTapeMachine 0 Bool BinaryControl Empty Id :=
  MultiTapeMachine.ofTr (.left ⟨0, by omega⟩ (fun _ => false)) fun state symbol _ =>
    binaryAction f state symbol

/-- Retained tidy table for a fixed-width binary byte operation: execute the direct core, then
return the input head to its canonical starting position. -/
def binaryTable (f : Byte × Byte → Byte) :
    MultiTapeMachine 0 Bool (BinaryControl ⊕ RewindState) Empty Id :=
  (binaryCoreTable f).seq (MultiTapeMachine.rewindInput Bool)

private def zeroTapeCfg {S : Type*} (input : List Bool) (state : Option S)
    (position : Fin (input.length + 2)) (output : List Bool) : Cfg 0 Bool S input :=
  { state := state
    inputPos := position
    workTapes := fun i => Fin.elim0 i
    workTapePos := fun i => Fin.elim0 i
    output := output }

private theorem step_zeroTapeCfg {S : Type*} (q₀ : S)
    (action : S → Option Bool → Action 0 Bool S) (input : List Bool) (state : S)
    (position : Fin (input.length + 2)) (output : List Bool) :
    (MultiTapeMachine.ofTr q₀ (fun s sym _ => action s sym)).toTM.step
        (zeroTapeCfg input (some state) position output) =
      let act := action state (inputAt input position.val)
      zeroTapeCfg input act.state (moveInputPos position act.inputTape)
        (output ++ act.output.toList) := by
  rw [MultiTapeTM.step_of_state rfl, MultiTapeMachine.toTM_ofTr, MultiTapeTM.tr_ofTr,
    Cfg.inputSymbol_eq_inputAt]
  apply Cfg.ext_zero_tapes <;> rfl

/-- Generic tidy-rewind witness for any zero-work-tape core machine that halts at `pos` after
`coreTime` steps. -/
private theorem computesTidily_seq_rewind_of_iterate {S : Type}
    (core : MultiTapeMachine 0 Bool S Empty Id) (q₀ : S) (input output : List Bool)
    (coreTime totalTime : ℕ) (pos : Fin (input.length + 2))
    (hq₀ : core.toTM.q₀ = q₀)
    (hstep : core.toTM.step^[coreTime]
        (zeroTapeCfg input (some q₀) ⟨1, by omega⟩ []) =
      zeroTapeCfg input none pos output)
    (htime : coreTime + (pos.val - 1 + 2) = totalTime) :
    (core.seq (MultiTapeMachine.rewindInput Bool)).toTM.ComputesTidilyInTimeAndSpace
      input output totalTime 0 := by
  let start := core.toTM.initCfg input
  let path := MultiTapeNTM.RunPath.ofDeterministic core.toTM start coreTime
  have hstart : start = zeroTapeCfg input (some q₀) ⟨1, by omega⟩ [] := by
    apply Cfg.ext_zero_tapes
    · exact congrArg some hq₀
    · rfl
    · rfl
  have hlast : path.last = zeroTapeCfg input none pos output := by
    rw [MultiTapeTM.runPath_last_eq_runFrom]
    change core.toTM.step^[coreTime] start = _
    rw [hstart]
    exact hstep
  have htidy := computesTidily_seq_explicitRewind_of_runPath (path := path)
    (show path.head = wordsCfg input (some core.toTM.q₀) (fun _ => []) [] from
      core.toTM.initCfg_eq_wordsCfg input)
    (show path.last.Halted by rw [hlast]; rfl)
  rw [hlast, show path.time = coreTime from rfl] at htidy
  dsimp only [zeroTapeCfg] at htidy
  rw [htime] at htidy
  simpa only [MultiTapeMachine.toTM_seq] using htidy

private theorem step_binaryCfg (f : Byte × Byte → Byte) (input : List Bool)
    (state : BinaryControl) (position : Fin (input.length + 2)) (output : List Bool) :
    (binaryCoreTable f).toTM.step (zeroTapeCfg input (some state) position output) =
      let action := binaryAction f state (inputAt input position.val)
      zeroTapeCfg input action.state (moveInputPos position action.inputTape)
        (output ++ action.output.toList) :=
  step_zeroTapeCfg _ (binaryAction f) input state position output

private abbrev zeroWord : BitString 8 := fun _ => false

private theorem loadedWord_eq (a : Byte) :
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update zeroWord 0 (decide (a.val % 2 = 1)))
                  1 (a.val.testBit 1))
                2 (a.val.testBit 2))
              3 (a.val.testBit 3))
            4 (a.val.testBit 4))
          5 (a.val.testBit 5))
        6 (a.val.testBit 6))
      7 (a.val.testBit 7) = (BitString.equivFin 8).symm a := by
  funext i
  rw [BitString.equivFin_symm_apply]
  fin_cases i <;> simp [Function.update, Nat.testBit_zero]

private theorem readLeft_eight (f : Byte × Byte → Byte) (input : Byte × Byte) :
    (binaryCoreTable f).toTM.step^[8]
        (zeroTapeCfg (pairBits input) (some (.left ⟨0, by omega⟩ zeroWord))
          ⟨1, by simp⟩ []) =
      zeroTapeCfg (pairBits input)
        (some (.right ((BitString.equivFin 8).symm input.1) ⟨0, by omega⟩ zeroWord))
        ⟨9, by simp⟩ [] := by
  norm_num [Function.iterate_succ_apply', step_binaryCfg, binaryAction, pairBits, bits,
    lowBits_eq_ofFn_equivFin_symm, Function.update, inputAt, moveInputPos, zeroWord,
    loadedWord_eq]

private theorem readRight_eight (f : Byte × Byte → Byte) (input : Byte × Byte) :
    let result := (BitString.equivFin 8).symm (f input)
    (binaryCoreTable f).toTM.step^[8]
        (zeroTapeCfg (pairBits input)
          (some (.right ((BitString.equivFin 8).symm input.1) ⟨0, by omega⟩ zeroWord))
          ⟨9, by simp⟩ []) =
      zeroTapeCfg (pairBits input) (some (.emit result ⟨1, by omega⟩)) ⟨17, by simp⟩
        [result ⟨0, by omega⟩] := by
  norm_num [Function.iterate_succ_apply', step_binaryCfg, binaryAction, pairBits, bits,
    lowBits_eq_ofFn_equivFin_symm, Function.update, inputAt, moveInputPos, zeroWord,
    loadedWord_eq]

private theorem emitRemaining_seven (f : Byte × Byte → Byte) (input : Byte × Byte) :
    let result := (BitString.equivFin 8).symm (f input)
    (binaryCoreTable f).toTM.step^[7]
        (zeroTapeCfg (pairBits input) (some (.emit result ⟨1, by omega⟩)) ⟨17, by simp⟩
          [result ⟨0, by omega⟩]) =
      zeroTapeCfg (pairBits input) none ⟨17, by simp⟩ (List.ofFn result) := by
  norm_num [Function.iterate_succ_apply', step_binaryCfg, binaryAction, moveInputPos,
    List.ofFn_succ]

/-- Private tidy witness for the retained binary byte table. -/
private theorem computesTidily_binaryTable (f : Byte × Byte → Byte) (input : Byte × Byte) :
    (binaryTable f).toTM.ComputesTidilyInTimeAndSpace
      (pairBits input) (bits (f input)) 41 0 :=
  computesTidily_seq_rewind_of_iterate (binaryCoreTable f) (.left ⟨0, by omega⟩ zeroWord)
    (pairBits input) (bits (f input)) 23 41 ⟨17, by simp⟩ rfl (by
      rw [show 23 = 7 + (8 + 8) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, readLeft_eight, readRight_eight, emitRemaining_seven]
      simp only [bits, lowBits_eq_ofFn_equivFin_symm]) (by simp)

/-- The retained binary byte table consumes sixteen input bits, emits eight result bits, uses no
work tape and halts within forty-one steps. -/
theorem computesInTimeAndSpace_binaryTable (f : Byte × Byte → Byte) (input : Byte × Byte) :
    (binaryTable f).toTM.ComputesInTimeAndSpace (pairBits input) (bits (f input)) 41 0 :=
  (computesTidily_binaryTable f input).computesInTimeAndSpace

/-- Named compiler retaining the direct fixed-width operation table, its exact state encoding and
the core-plus-rewind table.  In particular, `staticBits` charges the table hardwired by `f`. -/
@[expose] def binaryCompiler (f : Byte × Byte → Byte) :
    NativeCompiler f pairEncoding encoding :=
  { tapeCount := 0
    State := BinaryControl ⊕ RewindState
    table := binaryTable f
    stateEncoding := NativeCompiler.sumStateEncoding binaryControlEncoding
      NativeCompiler.rewindStateEncoding
    time := fun _ => 41
    workspace := fun _ => 0
    computes := fun input => by
      change (binaryTable f).toTM.ComputesTidilyInTimeAndSpace
        (pairBits input) (bits (f input)) 41 0
      exact computesTidily_binaryTable f input }

/-- Every retained fixed-width binary byte compiler gives an asymptotic polynomial-time witness;
the concrete witness remains `binaryCompiler f`, including its exact `staticBits` charge. -/
theorem computableInPolyTime_binary (f : Byte × Byte → Byte) :
    ComputableInPolyTime f pairEncoding encoding := by
  apply ComputableInTimeAndSpace.computableInPolyTime (t := fun _ => 41) (by fun_prop)
  exact (binaryCompiler f).computableInTimeAndSpace

/-- Retained native compiler for executable GF(256) addition. -/
@[expose] def addCompiler : NativeCompiler add pairEncoding encoding :=
  binaryCompiler add

/-- Retained native compiler for executable GF(256) multiplication. -/
@[expose] def mulCompiler : NativeCompiler mul pairEncoding encoding :=
  binaryCompiler mul

/-- Retained native compiler for executable total GF(256) division. -/
@[expose] def divCompiler : NativeCompiler div pairEncoding encoding :=
  binaryCompiler div

/-! ### Retained unary byte operations -/

/-- The two phases of a fixed-width unary byte operation: read its byte, then emit the result. -/
inductive UnaryControl where
  | read (index : Fin 8) (word : BitString 8)
  | emit (word : BitString 8) (index : Fin 8)
  deriving Fintype

/-- The constructor-level representation used by both the unary state encoding and its checked
cardinality. -/
private def unaryControlEquiv : UnaryControl ≃
    (Fin 8 × BitString 8) ⊕ (BitString 8 × Fin 8) :=
  { toFun
      | .read index word => .inl (index, word)
      | .emit word index => .inr (word, index)
    invFun
      | .inl (index, word) => .read index word
      | .inr (word, index) => .emit word index
    left_inv := by intro state; cases state <;> rfl
    right_inv := by
      intro state
      rcases state with state | state <;> rcases state with ⟨_, _⟩ <;> rfl }

/-- Constructive numeric encoding of every unary-operation control state. -/
def unaryControlEncoding : UnaryControl ↪ ℕ :=
  unaryControlEquiv.toEmbedding.trans
    (NativeCompiler.sumStateEncoding
      (NativeCompiler.prodStateEncoding Fin.valEmbedding wordStateEncoding)
      (NativeCompiler.prodStateEncoding wordStateEncoding Fin.valEmbedding))

/-- Transition table for a fixed-width unary byte operation. -/
private def unaryAction (f : Byte → Byte) (state : UnaryControl)
    (symbol : Option Bool) : Action 0 Bool UnaryControl :=
  match state with
  | .read index word =>
      let word' := Function.update word index (symbol.getD false)
      if h : index.val + 1 < 8 then
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.read ⟨index.val + 1, h⟩ word') }
      else
        let result := (BitString.equivFin 8).symm (f (BitString.equivFin 8 word'))
        { inputTape := 1
          workTapes := Fin.elim0
          output := some (result ⟨0, by omega⟩)
          state := some (.emit result ⟨1, by omega⟩) }
  | .emit word index =>
      if h : index.val + 1 < 8 then
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := some (.emit word ⟨index.val + 1, h⟩) }
      else
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := none }

/-- Direct zero-work-tape table for a fixed-width unary byte operation. -/
private def unaryCoreTable (f : Byte → Byte) :
    MultiTapeMachine 0 Bool UnaryControl Empty Id :=
  MultiTapeMachine.ofTr (.read ⟨0, by omega⟩ (fun _ => false)) fun state symbol _ =>
    unaryAction f state symbol

/-- Retained tidy table for a fixed-width unary byte operation. -/
def unaryTable (f : Byte → Byte) :
    MultiTapeMachine 0 Bool (UnaryControl ⊕ RewindState) Empty Id :=
  (unaryCoreTable f).seq (MultiTapeMachine.rewindInput Bool)

private theorem step_unaryCfg (f : Byte → Byte) (input : List Bool)
    (state : UnaryControl) (position : Fin (input.length + 2)) (output : List Bool) :
    (unaryCoreTable f).toTM.step (zeroTapeCfg input (some state) position output) =
      let action := unaryAction f state (inputAt input position.val)
      zeroTapeCfg input action.state (moveInputPos position action.inputTape)
        (output ++ action.output.toList) :=
  step_zeroTapeCfg _ (unaryAction f) input state position output

private theorem unary_read_eight (f : Byte → Byte) (input : Byte) :
    let result := (BitString.equivFin 8).symm (f input)
    (unaryCoreTable f).toTM.step^[8]
        (zeroTapeCfg (bits input) (some (.read ⟨0, by omega⟩ zeroWord))
          ⟨1, by simp⟩ []) =
      zeroTapeCfg (bits input) (some (.emit result ⟨1, by omega⟩)) ⟨9, by simp⟩
        [result ⟨0, by omega⟩] := by
  norm_num [Function.iterate_succ_apply', step_unaryCfg, unaryAction, bits,
    lowBits_eq_ofFn_equivFin_symm, Function.update, inputAt, moveInputPos, zeroWord,
    loadedWord_eq]

private theorem unary_emitRemaining_seven (f : Byte → Byte) (input : Byte) :
    let result := (BitString.equivFin 8).symm (f input)
    (unaryCoreTable f).toTM.step^[7]
        (zeroTapeCfg (bits input) (some (.emit result ⟨1, by omega⟩)) ⟨9, by simp⟩
          [result ⟨0, by omega⟩]) =
      zeroTapeCfg (bits input) none ⟨9, by simp⟩ (List.ofFn result) := by
  norm_num [Function.iterate_succ_apply', step_unaryCfg, unaryAction, moveInputPos,
    List.ofFn_succ]

/-- Private tidy witness for the retained unary byte table. -/
private theorem computesTidily_unaryTable (f : Byte → Byte) (input : Byte) :
    (unaryTable f).toTM.ComputesTidilyInTimeAndSpace (bits input) (bits (f input)) 25 0 :=
  computesTidily_seq_rewind_of_iterate (unaryCoreTable f) (.read ⟨0, by omega⟩ zeroWord)
    (bits input) (bits (f input)) 15 25 ⟨9, by simp⟩ rfl (by
      rw [show 15 = 7 + 8 by omega, Function.iterate_add_apply,
        unary_read_eight, unary_emitRemaining_seven]
      simp only [bits, lowBits_eq_ofFn_equivFin_symm]) (by simp)

/-- A retained unary byte table consumes eight bits, emits eight bits, uses no work tape and
halts within twenty-five steps. -/
theorem computesInTimeAndSpace_unaryTable (f : Byte → Byte) (input : Byte) :
    (unaryTable f).toTM.ComputesInTimeAndSpace (bits input) (bits (f input)) 25 0 :=
  (computesTidily_unaryTable f input).computesInTimeAndSpace

/-- Named compiler retaining a fixed-width unary byte table and its exact resources. -/
@[expose] def unaryCompiler (f : Byte → Byte) : NativeCompiler f encoding encoding :=
  { tapeCount := 0
    State := UnaryControl ⊕ RewindState
    table := unaryTable f
    stateEncoding := NativeCompiler.sumStateEncoding unaryControlEncoding
      NativeCompiler.rewindStateEncoding
    time := fun _ => 25
    workspace := fun _ => 0
    computes := fun input => by
      change (unaryTable f).toTM.ComputesTidilyInTimeAndSpace
        (bits input) (bits (f input)) 25 0
      exact computesTidily_unaryTable f input }

/-- Every retained fixed-width unary byte compiler gives an asymptotic polynomial-time witness;
the concrete witness remains `unaryCompiler f`, including its exact `staticBits` charge. -/
theorem computableInPolyTime_unary (f : Byte → Byte) :
    ComputableInPolyTime f encoding encoding := by
  apply ComputableInTimeAndSpace.computableInPolyTime (t := fun _ => 25) (by fun_prop)
  exact (unaryCompiler f).computableInTimeAndSpace

/-- Retained native compiler for executable total GF(256) inversion, including its concrete clock,
zero workspace bound and exact `staticBits` program-description charge. -/
@[expose] def invCompiler : NativeCompiler inv encoding encoding :=
  unaryCompiler inv

/-! ### Retained streaming exponentiation -/

/-- The phases of streaming exponentiation: read the base, fold exponent bits, then emit. -/
inductive PowControl where
  | base (index : Fin 8) (word : BitString 8)
  | exponent (state : Byte × Byte)
  | emit (word : BitString 8) (index : Fin 8)
  deriving Fintype

/-- The constructor-level representation used by both the exponentiation state encoding and its
checked cardinality. -/
private def powControlEquiv : PowControl ≃
    (Fin 8 × BitString 8) ⊕ ((Byte × Byte) ⊕ (BitString 8 × Fin 8)) :=
  { toFun
      | .base index word => .inl (index, word)
      | .exponent state => .inr (.inl state)
      | .emit word index => .inr (.inr (word, index))
    invFun
      | .inl (index, word) => .base index word
      | .inr (.inl state) => .exponent state
      | .inr (.inr (word, index)) => .emit word index
    left_inv := by intro state; cases state <;> rfl
    right_inv := by
      intro state
      rcases state with state | state
      · rcases state with ⟨_, _⟩; rfl
      · rcases state with state | state <;> rcases state with ⟨_, _⟩ <;> rfl }

/-- Constructive numeric encoding of every streaming-exponentiation control state. -/
def powControlEncoding : PowControl ↪ ℕ :=
  powControlEquiv.toEmbedding.trans
    (NativeCompiler.sumStateEncoding
      (NativeCompiler.prodStateEncoding Fin.valEmbedding wordStateEncoding)
      (NativeCompiler.sumStateEncoding
        (NativeCompiler.prodStateEncoding Fin.valEmbedding Fin.valEmbedding)
        (NativeCompiler.prodStateEncoding wordStateEncoding Fin.valEmbedding)))

/-- Transition table for streaming exponentiation. -/
private def powAction (state : PowControl) (symbol : Option Bool) :
    Action 0 Bool PowControl :=
  match state with
  | .base index word =>
      let word' := Function.update word index (symbol.getD false)
      if h : index.val + 1 < 8 then
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.base ⟨index.val + 1, h⟩ word') }
      else
        { inputTape := 1
          workTapes := Fin.elim0
          output := none
          state := some (.exponent (BitString.equivFin 8 word', ⟨1, by norm_num⟩)) }
  | .exponent foldState =>
      match symbol with
      | some bit =>
          { inputTape := 1
            workTapes := Fin.elim0
            output := none
            state := some (.exponent (powStep foldState bit)) }
      | none =>
          let result := (BitString.equivFin 8).symm foldState.2
          { inputTape := 0
            workTapes := Fin.elim0
            output := some (result ⟨0, by omega⟩)
            state := some (.emit result ⟨1, by omega⟩) }
  | .emit word index =>
      if h : index.val + 1 < 8 then
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := some (.emit word ⟨index.val + 1, h⟩) }
      else
        { inputTape := 0
          workTapes := Fin.elim0
          output := some (word index)
          state := none }

/-- Direct zero-work-tape table for streaming exponentiation. -/
private def powCoreTable : MultiTapeMachine 0 Bool PowControl Empty Id :=
  MultiTapeMachine.ofTr (.base ⟨0, by omega⟩ (fun _ => false)) fun state symbol _ =>
    powAction state symbol

/-- Retained tidy table that reads a raw base byte and streams the little-endian exponent bits. -/
def powTable : MultiTapeMachine 0 Bool (PowControl ⊕ RewindState) Empty Id :=
  powCoreTable.seq (MultiTapeMachine.rewindInput Bool)

private theorem step_powCfg (input : List Bool) (state : PowControl)
    (position : Fin (input.length + 2)) (output : List Bool) :
    powCoreTable.toTM.step (zeroTapeCfg input (some state) position output) =
      let action := powAction state (inputAt input position.val)
      zeroTapeCfg input action.state (moveInputPos position action.inputTape)
        (output ++ action.output.toList) :=
  step_zeroTapeCfg _ powAction input state position output

private theorem pow_readBase_eight (input : Byte × ℕ) :
    powCoreTable.toTM.step^[8]
        (zeroTapeCfg (powBits input) (some (.base ⟨0, by omega⟩ zeroWord))
          ⟨1, by simp⟩ []) =
      zeroTapeCfg (powBits input)
        (some (.exponent (input.1, ⟨1, by norm_num⟩)))
        ⟨9, by rw [length_powBits]; omega⟩ [] := by
  norm_num [Function.iterate_succ_apply', step_powCfg, powAction, powBits, bits,
    lowBits_eq_ofFn_equivFin_symm, Function.update, inputAt, moveInputPos, zeroWord,
    loadedWord_eq]

private theorem pow_scan_prefix (input : Byte × ℕ) (r : ℕ)
    (hr : r ≤ input.2.bits.length) :
    powCoreTable.toTM.step^[r]
        (zeroTapeCfg (powBits input)
          (some (.exponent (input.1, ⟨1, by norm_num⟩)))
          ⟨9, by rw [length_powBits]; omega⟩ []) =
      zeroTapeCfg (powBits input)
        (some (.exponent ((input.2.bits.take r).foldl powStep
          (input.1, ⟨1, by norm_num⟩)))) ⟨9 + r, by simp [powBits]; omega⟩ [] := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hrlt : r < input.2.bits.length := by omega
      rw [Function.iterate_succ_apply', ih (by omega), step_powCfg]
      have hsymbol : inputAt (powBits input) (9 + r) = some input.2.bits[r] := by
        rw [show 9 + r = (8 + r) + 1 by omega, inputAt_succ, powBits,
          List.getElem?_append_right (by simp)]
        simp only [length_bits, Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hrlt
      simp only [powAction, hsymbol, Option.toList_none, List.append_nil]
      rw [List.take_succ_eq_append_getElem hrlt, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      apply congrArg (fun position => zeroTapeCfg (powBits input)
        (some (PowControl.exponent (powStep ((input.2.bits.take r).foldl powStep
          (input.1, ⟨1, by norm_num⟩)) input.2.bits[r]))) position [])
      apply Fin.ext
      rw [val_moveInputPos_eq_moveInputPosNat]
      simp [moveInputPosNat]
      omega

private theorem pow_scan_all (input : Byte × ℕ) :
    powCoreTable.toTM.step^[input.2.bits.length]
        (zeroTapeCfg (powBits input)
          (some (.exponent (input.1, ⟨1, by norm_num⟩)))
          ⟨9, by rw [length_powBits]; omega⟩ []) =
      zeroTapeCfg (powBits input)
        (some (.exponent (input.2.bits.foldl powStep
          (input.1, ⟨1, by norm_num⟩))))
        ⟨(powBits input).length + 1, by omega⟩ [] := by
  convert pow_scan_prefix input input.2.bits.length le_rfl using 1
  rw [List.take_of_length_le le_rfl]
  apply congrArg (fun position => zeroTapeCfg (powBits input)
    (some (PowControl.exponent (input.2.bits.foldl powStep
      (input.1, ⟨1, by norm_num⟩)))) position [])
  apply Fin.ext
  change (powBits input).length + 1 = 9 + input.2.bits.length
  simp only [length_powBits]
  omega

private theorem step_pow_emit (input : List Bool) (result : BitString 8)
    (index : Fin 8) (position : Fin (input.length + 2)) (output : List Bool) :
    powCoreTable.toTM.step (zeroTapeCfg input (some (.emit result index)) position output) =
      if h : index.val + 1 < 8 then
        zeroTapeCfg input (some (.emit result ⟨index.val + 1, h⟩)) position
          (output ++ [result index])
      else
        zeroTapeCfg input none position (output ++ [result index]) := by
  rw [step_powCfg]
  by_cases h : index.val + 1 < 8
  · simp [powAction, h]
  · simp [powAction, h]

private theorem pow_emitFirst_three (input : Byte × ℕ) (result : BitString 8) :
    powCoreTable.toTM.step^[3]
        (zeroTapeCfg (powBits input) (some (.emit result ⟨1, by omega⟩))
          ⟨(powBits input).length + 1, by omega⟩
          [result ⟨0, by omega⟩]) =
      zeroTapeCfg (powBits input) (some (.emit result ⟨4, by omega⟩))
        ⟨(powBits input).length + 1, by omega⟩
        [result ⟨0, by omega⟩, result ⟨1, by omega⟩,
          result ⟨2, by omega⟩, result ⟨3, by omega⟩] := by
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  norm_num

private theorem pow_emitLast_four (input : Byte × ℕ) (result : BitString 8) :
    powCoreTable.toTM.step^[4]
        (zeroTapeCfg (powBits input) (some (.emit result ⟨4, by omega⟩))
          ⟨(powBits input).length + 1, by omega⟩
          [result ⟨0, by omega⟩, result ⟨1, by omega⟩,
            result ⟨2, by omega⟩, result ⟨3, by omega⟩]) =
      zeroTapeCfg (powBits input) none ⟨(powBits input).length + 1, by omega⟩
        (List.ofFn result) := by
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_left (by norm_num)]
  rw [Function.iterate_succ_apply, step_pow_emit, dite_eq_right (by norm_num),
    Function.iterate_zero_apply]
  norm_num [List.ofFn_succ]

private theorem pow_finish_eight (input : Byte × ℕ) :
    let foldState := input.2.bits.foldl powStep (input.1, ⟨1, by norm_num⟩)
    let result := (BitString.equivFin 8).symm foldState.2
    powCoreTable.toTM.step^[8]
        (zeroTapeCfg (powBits input) (some (.exponent foldState))
          ⟨(powBits input).length + 1, by omega⟩ []) =
      zeroTapeCfg (powBits input) none ⟨(powBits input).length + 1, by omega⟩
        (List.ofFn result) := by
  have hblank : inputAt (powBits input) ((powBits input).length + 1) = none :=
    (inputAt_eq_none_iff (powBits input) _).2 (Or.inr (by omega))
  dsimp only
  change powCoreTable.toTM.step^[7 + 1]
      (zeroTapeCfg (powBits input)
        (some (.exponent (input.2.bits.foldl powStep (input.1, ⟨1, by norm_num⟩))))
        ⟨(powBits input).length + 1, by omega⟩ []) = _
  rw [Function.iterate_add_apply, Function.iterate_one, step_powCfg]
  simp only [powAction, hblank, Option.toList_some, List.nil_append, moveInputPos_zero]
  rw [show 7 = 4 + 3 by omega, Function.iterate_add_apply, pow_emitFirst_three,
    pow_emitLast_four]

/-- Private tidy witness for the retained exponentiation table. -/
private theorem computesTidily_powTable (input : Byte × ℕ) :
    powTable.toTM.ComputesTidilyInTimeAndSpace
      (powBits input) (bits (pow input)) (2 * (powBits input).length + 10) 0 :=
  computesTidily_seq_rewind_of_iterate powCoreTable (.base ⟨0, by omega⟩ zeroWord)
    (powBits input) (bits (pow input))
    ((powBits input).length + 8) (2 * (powBits input).length + 10)
    ⟨(powBits input).length + 1, by omega⟩ rfl (by
      rw [show (powBits input).length + 8 = 8 + (input.2.bits.length + 8) by
            simp [length_powBits]; omega,
        Function.iterate_add_apply, Function.iterate_add_apply,
        pow_readBase_eight, pow_scan_all, pow_finish_eight]
      simp only [bits, lowBits_eq_ofFn_equivFin_symm, pow]) (by dsimp; omega)

/-- The retained exponentiation table streams its unframed exponent, emits eight result bits,
uses no work tape and has exact affine time in the encoded input length. -/
theorem computesInTimeAndSpace_powTable (input : Byte × ℕ) :
    powTable.toTM.ComputesInTimeAndSpace
      (powBits input) (bits (pow input)) (2 * (powBits input).length + 10) 0 :=
  (computesTidily_powTable input).computesInTimeAndSpace

/-- Named compiler retaining the streaming exponentiation table and its concrete affine clock,
zero workspace bound and exact `staticBits` program-description charge. -/
@[expose] def powCompiler : NativeCompiler pow powEncoding encoding :=
  { tapeCount := 0
    State := PowControl ⊕ RewindState
    table := powTable
    stateEncoding := NativeCompiler.sumStateEncoding powControlEncoding
      NativeCompiler.rewindStateEncoding
    time := fun input => 2 * (powBits input).length + 10
    workspace := fun _ => 0
    computes := fun input => by
      change powTable.toTM.ComputesTidilyInTimeAndSpace
        (powBits input) (bits (pow input)) (2 * (powBits input).length + 10) 0
      exact computesTidily_powTable input }

private def rewindStateEquiv : RewindState ≃ Bool :=
  { toFun
      | .start => false
      | .walk => true
    invFun
      | false => .start
      | true => .walk
    left_inv := by intro state; cases state <;> rfl
    right_inv := by intro state; cases state <;> rfl }

private theorem card_unaryCompilerState
    (inst : Fintype (UnaryControl ⊕ RewindState)) :
    @Fintype.card (UnaryControl ⊕ RewindState) inst = 4098 := by
  calc
    @Fintype.card (UnaryControl ⊕ RewindState) inst =
        Fintype.card (((Fin 8 × BitString 8) ⊕ (BitString 8 × Fin 8)) ⊕ Bool) :=
      @Fintype.card_congr _ _ inst inferInstance
        (Equiv.sumCongr unaryControlEquiv rewindStateEquiv)
    _ = 4098 := by norm_num

private theorem card_powCompilerState (inst : Fintype (PowControl ⊕ RewindState)) :
    @Fintype.card (PowControl ⊕ RewindState) inst = 69634 := by
  calc
    @Fintype.card (PowControl ⊕ RewindState) inst =
        Fintype.card
          (((Fin 8 × BitString 8) ⊕ ((Byte × Byte) ⊕ (BitString 8 × Fin 8))) ⊕
            Bool) :=
      @Fintype.card_congr _ _ inst inferInstance
        (Equiv.sumCongr powControlEquiv rewindStateEquiv)
    _ = 69634 := by norm_num

/-- The inversion compiler takes 25 steps and zero workspace, has 4,098 states and 12,294
transition rows.  Its final inequality charges the complete encoded program without expanding
the large finite table to a decimal. -/
theorem invCompiler_resourceBounds :
    (∀ input, invCompiler.time input = 25 ∧ invCompiler.workspace input = 0) ∧
      invCompiler.tapeCount = 0 ∧
      Fintype.card (UnaryControl ⊕ RewindState) = 4098 ∧
      invCompiler.description.table.length = 12294 ∧
      invCompiler.staticBits ≤
        2 * invCompiler.tapeCount + 2 * invCompiler.stateBound + 2 +
          12294 * (2 * invCompiler.maxEntryBits + 1) := by
  have hcard : Fintype.card (UnaryControl ⊕ RewindState) = 4098 := by
    exact card_unaryCompilerState inferInstance
  have hcompilerCard :
      @Fintype.card invCompiler.State invCompiler.stateFintype = 4098 := by
    exact card_unaryCompilerState invCompiler.stateFintype
  have htapeCount : invCompiler.tapeCount = 0 := rfl
  have hrows : invCompiler.description.table.length = 12294 := by
    have h := NativeCompiler.description_table_length invCompiler
    rw [hcompilerCard, htapeCount] at h
    norm_num at h
    exact h
  refine ⟨fun _ => ⟨rfl, rfl⟩, htapeCount, hcard, hrows, ?_⟩
  have hstatic := NativeCompiler.staticBits_le invCompiler
  rw [hrows] at hstatic
  exact hstatic

/-- The exponentiation compiler takes twice the encoded input length plus 10 steps and zero
workspace, and has 69,634 states and 208,902 transition rows.  Its final inequality charges the
complete encoded program without expanding the large finite table to a decimal. -/
theorem powCompiler_resourceBounds :
    (∀ input, powCompiler.time input = 2 * (powEncoding input).length + 10 ∧
      powCompiler.workspace input = 0) ∧
      powCompiler.tapeCount = 0 ∧
      Fintype.card (PowControl ⊕ RewindState) = 69634 ∧
      powCompiler.description.table.length = 208902 ∧
      powCompiler.staticBits ≤
        2 * powCompiler.tapeCount + 2 * powCompiler.stateBound + 2 +
          208902 * (2 * powCompiler.maxEntryBits + 1) := by
  have hcard : Fintype.card (PowControl ⊕ RewindState) = 69634 := by
    exact card_powCompilerState inferInstance
  have hcompilerCard :
      @Fintype.card powCompiler.State powCompiler.stateFintype = 69634 := by
    exact card_powCompilerState powCompiler.stateFintype
  have htapeCount : powCompiler.tapeCount = 0 := rfl
  have hrows : powCompiler.description.table.length = 208902 := by
    have h := NativeCompiler.description_table_length powCompiler
    rw [hcompilerCard, htapeCount] at h
    norm_num at h
    exact h
  refine ⟨fun _ => ⟨rfl, rfl⟩, htapeCount, hcard, hrows, ?_⟩
  have hstatic := NativeCompiler.staticBits_le powCompiler
  rw [hrows] at hstatic
  exact hstatic

/-- Streaming GF(256) exponentiation is computable in polynomial time by `powCompiler`. -/
theorem computableInPolyTime_pow : ComputableInPolyTime pow powEncoding encoding := by
  apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2 * n + 10) (by fun_prop)
  exact powCompiler.computableInTimeAndSpace

end Native

end Cslib.GF256
