/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedVertex
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native pin and pair endpoint addresses for the packed graph checkers

A vertex record is packed in groups of `n / 24` after the fixed program header.
The pin routine maps a record ordinal and local field to the processor and word slot.
The pair endpoint routine first decomposes the raw graph port into its vertex and incidence.

## Main definitions

* `address` gives the processor and slot of a record field.
* `endpoint` decodes a raw incidence before computing that address.

## Main results

* `pinCode_exec`: literal pin addresses take five native instructions.
* `endpointCode_exec`: pair endpoint addresses take eight native instructions.
* `endpoint_eq_packedIncidenceSlot`: the native address is the exact physical packed slot.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PackedAddress

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace AddressReg

/-- Raw endpoint number, three incidence positions per graph vertex. -/
abbrev raw : Fin 10 := 0
/-- The number of packed check records per processor. -/
abbrev capacity : Fin 10 := 1
/-- The length of the fixed, delimited checker-program header. -/
abbrev header : Fin 10 := 2
/-- Literal three for unpacking raw graph endpoint addresses. -/
abbrev three : Fin 10 := 3
/-- Literal twelve, the width of a packed vertex record. -/
abbrev twelve : Fin 10 := 4
/-- Literal nine, the first incidence field in a packed record. -/
abbrev nine : Fin 10 := 5
/-- Ordinal of the packed vertex. -/
abbrev vertex : Fin 10 := 6
/-- Position within one packed vertex record. -/
abbrev field : Fin 10 := 7
/-- Output processor ordinal. -/
abbrev processor : Fin 10 := 8
/-- Output word slot. -/
abbrev slot : Fin 10 := 9

end AddressReg

open AddressReg

/-- Native arithmetic for a literal pin in the vertex record, including its truth-table bits
and incidence fields. -/
def pinCode : Code .exact 10 :=
  .seq (.op (.exactBin .div processor vertex capacity)) <|
    .seq (.op (.exactBin .mod slot vertex capacity)) <|
      .seq (.op (.exactBin .mul slot slot twelve)) <|
        .seq (.op (.exactBin .add slot header slot)) (.op (.exactBin .add slot slot field))

private def endpointDecode : Code .exact 10 :=
  .seq (.op (.exactBin .div vertex raw three)) <|
    .seq (.op (.exactBin .mod field raw three)) (.op (.exactBin .add field nine field))

/-- Map an endpoint of an emitted pair to the processor ordinal and bit index of its
packed trivalent check. -/
def endpointCode : Code .exact 10 := .seq endpointDecode pinCode

/-- Lowering an endpoint leaves the raw address and the five packing constants unchanged. -/
theorem endpointCode_preserves : ∀ r : Fin 10, r.val < 6 → endpointCode.Preserves r := by
  decide

/-- Processor ordinal and bit index for a field of an indexed trivalent record. -/
@[expose] def address (n head v f : ℕ) : ℕ × ℕ :=
  (v / (n / 24), head + 12 * (v % (n / 24)) + f)

/-- The processor ordinal of a packed record address. -/
@[simp, scoped grind =]
theorem address_fst (n head v f : ℕ) : (address n head v f).1 = v / (n / 24) := rfl

/-- The bit index within its processor word of a packed record address. -/
@[simp, scoped grind =]
theorem address_snd (n head v f : ℕ) :
    (address n head v f).2 = head + 12 * (v % (n / 24)) + f := rfl

/-- Every field of a packed record lies within the corresponding processor word. -/
theorem address_slot_lt (n head v f : ℕ) (hn : 24 ≤ n) (hh : 2 * (head + 1) ≤ n)
    (hf : f < 12) : (address n head v f).2 < n := by
  have hm := Nat.mod_lt v (show 0 < n / 24 by omega)
  grind

/-- Record ordinal and field can be recovered uniquely from a packed address. -/
theorem address_injective (n head : ℕ) :
    Function.Injective (fun p : ℕ × Fin 12 => address n head p.1 p.2.val) := by
  rintro ⟨u, f⟩ ⟨v, g⟩ h
  have hd : u / (n / 24) = v / (n / 24) := congrArg Prod.fst h
  have he : head + 12 * (u % (n / 24)) + f.val = head + 12 * (v % (n / 24)) + g.val :=
    congrArg Prod.snd h
  have hu := Nat.div_add_mod u (n / 24)
  have hv := Nat.div_add_mod v (n / 24)
  exact Prod.ext (by grind) (Fin.ext (by grind))

/-- Processor ordinal and bit index for an ordered pair endpoint. -/
@[expose] def endpoint (n head a : ℕ) : ℕ × ℕ := address n head (a / 3) (9 + a % 3)

private def packedData (x : Data 10) : Data 10 :=
  let d := x.regs capacity
  let v := x.regs vertex
  (((((x.set processor (v / d)).set slot (v % d)).set slot (v % d * 12)).set slot
    (x.regs header + v % d * 12)).set slot (x.regs header + v % d * 12 + x.regs field))

private theorem packedData_fields (n : ℕ) (x : Data 10) (hc : x.regs capacity = n / 24) :
    (packedData x).regs processor = (address n (x.regs header) (x.regs vertex) (x.regs field)).1 ∧
    (packedData x).regs slot = (address n (x.regs header) (x.regs vertex) (x.regs field)).2 ∧
    (packedData x).mem = x.mem := by
  wram_simp [packedData, address, hc, Nat.mul_comm]

private theorem packed_exec (w n : ℕ) (x : Data 10) (hc : x.regs capacity = n / 24)
    (h12 : x.regs twelve = 12) (hn : 24 ≤ n) (hh : 2 * (x.regs header + 1) ≤ n)
    (hf : x.regs field < 12) (hv : Fits w (x.regs vertex)) (hn' : Fits w n) :
    Exec w pinCode x (packedData x) 5 := by
  have hpos : 0 < n / 24 := by omega
  have hd := hv.of_le (Nat.div_le_self (x.regs vertex) (n / 24))
  have hm := hv.of_le (Nat.mod_le (x.regs vertex) (n / 24))
  have hm' := Nat.mod_lt (x.regs vertex) hpos
  refine WP.Exact.exec ?_
  wram_exec [pinCode, hc, h12, hpos, hd, hm, hn', hf, hh, hm']
  simp only [packedData, hc]

/-- A fixed five-instruction routine computes both coordinates of a literal pin and preserves
memory. A full packed vertex, including its last field, fits within each processor word. -/
theorem pinCode_exec (w n : ℕ) (x : Data 10) (hc : x.regs capacity = n / 24)
    (h12 : x.regs twelve = 12) (hn : 24 ≤ n) (hh : 2 * (x.regs header + 1) ≤ n)
    (hf : x.regs field < 12) (hv : Fits w (x.regs vertex)) (hn' : Fits w n) :
    ∃ y, Exec w pinCode x y 5 ∧
      y.regs processor = (address n (x.regs header) (x.regs vertex) (x.regs field)).1 ∧
      y.regs slot = (address n (x.regs header) (x.regs vertex) (x.regs field)).2 ∧
      y.mem = x.mem :=
  ⟨_, packed_exec w n x hc h12 hn hh hf hv hn', packedData_fields n x hc⟩

private def decodedData (x : Data 10) : Data 10 :=
  (((x.set vertex (x.regs raw / 3)).set field (x.regs raw % 3)).set field (9 + x.regs raw % 3))

private theorem decode_exec (w : ℕ) (x : Data 10) (hthree : x.regs three = 3)
    (hnine : x.regs nine = 9) (hraw : Fits w (x.regs raw)) (h12 : Fits w 12) :
    Exec w endpointDecode x (decodedData x) 3 := by
  have hpos : 0 < 3 := by decide
  have hd := hraw.of_le (Nat.div_le_self (x.regs raw) 3)
  have hm := hraw.of_le (Nat.mod_le (x.regs raw) 3)
  have hlim := Nat.mod_lt (x.regs raw) hpos
  refine WP.Exact.exec ?_
  wram_exec [endpointDecode, hthree, hnine, hpos, hd, hm, h12, hlim]
  rfl

/-- Eight native instructions lower a raw graph incidence to the actual packed address. -/
theorem endpointCode_exec (w n : ℕ) (x : Data 10) (hc : x.regs capacity = n / 24)
    (h3 : x.regs three = 3) (h12 : x.regs twelve = 12) (h9 : x.regs nine = 9)
    (hn : 24 ≤ n) (hh : 2 * (x.regs header + 1) ≤ n)
    (hraw : Fits w (x.regs raw)) (hn' : Fits w n) :
    ∃ y, Exec w endpointCode x y 8 ∧
      y.regs processor = (endpoint n (x.regs header) (x.regs raw)).1 ∧
      y.regs slot = (endpoint n (x.regs header) (x.regs raw)).2 ∧ y.mem = x.mem := by
  let z := decodedData x
  have hzh : z.regs header = x.regs header := by wram_simp [z, decodedData]
  have hzv : z.regs vertex = x.regs raw / 3 := by wram_simp [z, decodedData]
  have hzf : z.regs field = 9 + x.regs raw % 3 := by wram_simp [z, decodedData]
  obtain ⟨y, he, hp, hr, hm⟩ := pinCode_exec w n z (by wram_simp [z, decodedData, hc])
    (by wram_simp [z, decodedData, h12]) hn (hzh ▸ hh)
    (by omega) (hzv ▸ hraw.of_le (Nat.div_le_self _ _)) hn'
  refine ⟨y, (decode_exec w x h3 h9 hraw (by fits)).seq he, ?_, ?_, hm⟩
  · simpa only [endpoint, hzh, hzv, hzf] using hp
  · simpa only [endpoint, hzh, hzv, hzf] using hr

open scoped Nat in
/-- The native endpoint calculation agrees with the physical slots of the packed checkers. -/
theorem endpoint_eq_packedIncidenceSlot (program : Desc) (n count : ℕ) (hn : 24 ≤ n)
    (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n) (v : Fin count) (j : Fin 3) :
    endpoint n (delimit (eDesc program)).length (3 * v.val + j.val) =
      (((packedIncidenceSlot program n count hn hfit (v, j)).1.val),
        ((packedIncidenceSlot program n count hn hfit (v, j)).2.val)) := by
  exact Prod.ext (by grind [endpoint]) (by grind [endpoint])

end Cslib.WordRAM.RegisterTrace.Jobs.PackedAddress
