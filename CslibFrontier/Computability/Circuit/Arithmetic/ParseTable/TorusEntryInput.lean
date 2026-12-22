/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BoundaryDescription
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrame
import Mathlib.Data.List.GetD

/-!
# Pack the caller inputs of a native Cartier entry

The shared prefix holds a little-endian basis index for each of the two boundary
rows and the three little-endian words of each axis. It is populated from the
already checked boxed source row, target row, and monomial exponent words.

## Main results

* `install_pins` realizes the packed input by copying bits from memory.
* `boxed_ready` supplies the native entry reader with the two boxed rows and monomial.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM

/-- The boxed words supplied by a caller of the packed native entry routine. -/
@[expose] def TorusEntryAddresses.Ready {c I M A r : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (x : Data r) : Prop :=
  ∃ read : ℕ → Bool, addr.Reads axis fixed read ∧
    ∀ z, GuessFrame.Pin.read z ∈ (addr.layout axis b k).nativePins fixed torusReadOrDraw →
      x.mem z = (read z).toNat

namespace TorusEntryInput

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.BitString Cslib.WordRAM CartierRow

/-- The shared words in the same axis order as the native entry template. -/
structure Fields (c : ℕ) (α : Type*) where
  /-- Basis index of the source row. -/
  sourceBasis : α
  /-- Basis index of the target row. -/
  targetBasis : α
  /-- Shifted source coordinate. -/
  source : Fin c → α
  /-- Shifted target coordinate. -/
  target : Fin c → α
  /-- Monomial coordinate. -/
  monomial : Fin c → α

/-- Number of bit cells in the caller prefix. -/
@[expose] def span (c I M A : ℕ) : ℕ := 2 * A + c * (2 * I + M)

private def select {c : ℕ} {α β : Type*} (I M A : ℕ) (f : Fields c α)
    (digit : α → ℕ → β) (default : β) (x : ℕ) : β :=
  if x < A then digit f.sourceBasis x
  else if x < 2 * A then digit f.targetBasis (x - A)
  else
    let stride := 2 * I + M
    let row := (x - 2 * A) / stride
    let j := (x - 2 * A) % stride
    if h : row < c then
      if j < I then digit (f.source ⟨row, h⟩) j
      else if j < 2 * I then digit (f.target ⟨row, h⟩) (j - I)
      else digit (f.monomial ⟨row, h⟩) (j - 2 * I)
    else default

private theorem select_axis {c I M A : ℕ} {α β : Type*} (f : Fields c α)
    (digit : α → ℕ → β) (default : β) (l : Fin c) {j : ℕ} (hj : j < 2 * I + M) :
    select I M A f digit default (2 * A + l.val * (2 * I + M) + j) =
      if j < I then digit (f.source l) j
      else if j < 2 * I then digit (f.target l) (j - I)
      else digit (f.monomial l) (j - 2 * I) := by
  have hup : 0 < 2 * I + M := by omega
  have h1 : ¬ (2 * A + l.val * (2 * I + M) + j < A) := by omega
  have h2 : ¬ (2 * A + l.val * (2 * I + M) + j < 2 * A) := by omega
  have h3 : 2 * A + l.val * (2 * I + M) + j - 2 * A = (2 * I + M) * l.val + j := by
    rw [Nat.mul_comm (2 * I + M) l.val]
    omega
  simp only [select, ite_eq_right h1, ite_eq_right h2, h3, Nat.mul_add_div hup, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, dite_eq_left l.isLt, Fin.eta]

/-- Read a bit at a packed address. Only addresses in the installed prefix are used. -/
private def read {c : ℕ} (base I M A : ℕ) (f : Fields c ℕ) (address : ℕ) : Bool :=
  select I M A f Nat.testBit false (address - base)

/-- Install the shared input prefix, retaining memory outside the prefix. -/
def install {c : ℕ} (mem : ℕ → ℕ) (base I M A : ℕ) (f : Fields c ℕ) : ℕ → ℕ :=
  ScratchInput.installPrefix mem
    (fun z => (select I M A f Nat.testBit false z).toNat) base (span c I M A)

/-- The installed shared bits satisfy the entry reader whenever they are the five boxed
values used by its fixed template. -/
private theorem reads {c I M A : ℕ} (base : ℕ) (f : Fields c ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry)
    (hSB : fixed.source = lowBits A f.sourceBasis) (hTB : fixed.target = lowBits A f.targetBasis)
    (hS : ∀ l, (axis l).source = lowBits I (f.source l))
    (hT : ∀ l, (axis l).target = lowBits I (f.target l))
    (hM : ∀ l, (axis l).monomial = lowBits M (f.monomial l)) :
    (TorusEntryAddresses.packed c I M A base).Reads axis fixed (read base I M A f) := by
  have ofBits {m x : ℕ} {addr : Fin m → ℕ} {g : List Bool} (hg : g = lowBits m x)
      (h : ∀ j : Fin m, select I M A f Nat.testBit false (addr j - base) = x.testBit j.val) :
      List.ofFn (read base I M A f ∘ addr) = g :=
    (congrArg List.ofFn (funext h)).trans (hg.trans (lowBits_eq_ofFn m x)).symm
  refine ⟨ofBits hSB fun j => by
      simp only [TorusEntryAddresses.packed, Nat.add_sub_cancel_left, select, ite_eq_left j.isLt],
    ofBits hTB fun j => by
      have := j.isLt
      simp only [TorusEntryAddresses.packed, Nat.add_assoc, Nat.add_sub_cancel_left, select,
        ite_eq_right (show ¬ A + j.val < A by omega),
        ite_eq_left (show A + j.val < 2 * A by omega)],
    fun l => ofBits (hS l) fun j => by
      have := j.isLt
      simpa only [TorusEntryAddresses.packed, Nat.add_assoc base, Nat.add_sub_cancel_left,
        ite_eq_left j.isLt] using
        select_axis (A := A) f Nat.testBit false l (show j.val < 2 * I + M by omega),
    fun l => ofBits (hT l) fun j => by
      have := j.isLt
      simpa only [TorusEntryAddresses.packed, Nat.add_assoc base,
        Nat.add_assoc (2 * A + l.val * (2 * I + M)), Nat.add_sub_cancel_left,
        ite_eq_right (show ¬ I + j.val < I by omega),
        ite_eq_left (show I + j.val < 2 * I by omega)] using
        select_axis (A := A) f Nat.testBit false l (show I + j.val < 2 * I + M by omega),
    fun l => ofBits (hM l) fun j => by
      have := j.isLt
      simpa only [TorusEntryAddresses.packed, Nat.add_assoc base,
        Nat.add_assoc (2 * A + l.val * (2 * I + M)), Nat.add_sub_cancel_left,
        ite_eq_right (show ¬ 2 * I + j.val < I by omega),
        ite_eq_right (show ¬ 2 * I + j.val < 2 * I by omega)] using
        select_axis (A := A) f Nat.testBit false l (show 2 * I + j.val < 2 * I + M by omega)⟩

/-- The exact caller state can be supplied at any word width admitting a Boolean cell. -/
private theorem ready {c I M A r : ℕ} (base : ℕ) (x : Data r) (f : Fields c ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ)
    (hr : (TorusEntryAddresses.packed c I M A base).Reads axis fixed (read base I M A f)) :
    (TorusEntryAddresses.packed c I M A base).Ready axis fixed b k
      (⟨x.regs, install x.mem base I M A f⟩ : Data r) := by
  refine ⟨read base I M A f, hr, ?_⟩
  intro z hz
  obtain ⟨hl, hu⟩ := TorusEntryAddresses.packed_read_bounds base z axis fixed hz
  have h := ScratchInput.installPrefix_read (mem := x.mem)
    (input := fun a => (select I M A f Nat.testBit false a).toNat)
    (base := base) (n := span c I M A) (j := z - base) (by unfold span; omega)
  simpa only [Nat.add_sub_of_le hl, install, read] using h

/-- Each source word either occupies a caller address or is the distinguished zero exponent. -/
@[expose] def Fields.load {c : ℕ} (f : Fields c (Option ℕ))
    (mem : ℕ → ℕ) : Fields c ℕ where
  sourceBasis := f.sourceBasis.elim 0 mem
  targetBasis := f.targetBasis.elim 0 mem
  source l := (f.source l).elim 0 mem
  target l := (f.target l).elim 0 mem
  monomial l := (f.monomial l).elim 0 mem

/-- The source addresses are strictly below the destination prefix. -/
structure Fields.Below {c : ℕ} (f : Fields c (Option ℕ)) (base : ℕ) : Prop where
  /-- Source basis address. -/
  sourceBasis : ∀ a ∈ f.sourceBasis, a < base
  /-- Target basis address. -/
  targetBasis : ∀ a ∈ f.targetBasis, a < base
  /-- Source coordinate addresses. -/
  source : ∀ l a, a ∈ f.source l → a < base
  /-- Target coordinate addresses. -/
  target : ∀ l a, a ∈ f.target l → a < base
  /-- Monomial coordinate addresses. -/
  monomial : ∀ l a, a ∈ f.monomial l → a < base

private def wordBit (source : Option ℕ) (j : ℕ) : BitFrame.Source :=
  source.elim (.literal false) (fun a => .bit a j)

private theorem value_wordBit (mem : ℕ → ℕ) (word : Option ℕ) (j : ℕ) :
    (wordBit word j).value mem = (word.elim 0 mem).testBit j := by
  cases word <;> simp [wordBit, BitFrame.Source.value]

private theorem value_select {c I M A : ℕ} (f : Fields c (Option ℕ))
    (mem : ℕ → ℕ) (j : ℕ) :
    (select I M A f wordBit (.literal false) j).value mem =
      select I M A (f.load mem) Nat.testBit false j := by
  unfold select
  dsimp only
  simp only [apply_ite (BitFrame.Source.value mem), apply_dite (BitFrame.Source.value mem),
    value_wordBit, Fields.load]
  rfl

private theorem wordBit_bounds {source : Option ℕ} {j a i base : ℕ}
    (h : wordBit source j = .bit a i) (hmem : ∀ q ∈ source, q < base) :
    a < base ∧ i = j := by
  cases source with
  | none => cases h
  | some q =>
    obtain ⟨rfl, rfl⟩ := BitFrame.Source.bit.inj h
    exact ⟨hmem q rfl, rfl⟩

private theorem select_bounds {c I M A base : ℕ} (f : Fields c (Option ℕ))
    (hf : f.Below base) {j a i : ℕ} (hin : j < span c I M A)
    (h : select I M A f wordBit (.literal false) j = .bit a i) :
    a < base ∧ i < max A (max I M) := by
  unfold select at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain ⟨ha, rfl⟩ := wordBit_bounds h hf.sourceBasis
    exact ⟨ha, by omega⟩
  · obtain ⟨ha, rfl⟩ := wordBit_bounds h hf.targetBasis
    exact ⟨ha, by omega⟩
  · obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.source _)
    exact ⟨ha, by omega⟩
  · obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.target _)
    exact ⟨ha, by omega⟩
  · obtain ⟨ha, rfl⟩ := wordBit_bounds h (hf.monomial _)
    have hblock : 0 < 2 * I + M := by
      by_contra! hzero
      rw [span, show 2 * I + M = 0 by omega, Nat.mul_zero, Nat.add_zero] at hin
      omega
    have := Nat.mod_lt (j - 2 * A) hblock
    exact ⟨ha, by omega⟩

/-- In memory order, the bit sources for the two basis indices and all axis triples.
The fixed loop and the unrolled writer use exactly this same list. -/
def pins {c : ℕ} (I M A : ℕ) (f : Fields c (Option ℕ)) : List BitFrame.Source :=
  List.ofFn fun j : Fin (span c I M A) => select I M A f wordBit (.literal false) j.val

theorem pins_length {c I M A : ℕ} (f : Fields c (Option ℕ)) :
    (pins I M A f).length = span c I M A := List.length_ofFn

/-- Every pin reading a word uses a source below the destination and a bit within
one of the three advertised widths. -/
theorem bit_mem_pins {c I M A base a i : ℕ} {f : Fields c (Option ℕ)}
    (hf : f.Below base) (ha : BitFrame.Source.bit a i ∈ pins I M A f) :
    a < base ∧ i < max A (max I M) := by
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha
  exact select_bounds f hf j.isLt hj

/-- Writing the pin values realizes the shared input layout at every address. -/
theorem install_pins {c I M A : ℕ} (base : ℕ) (f : Fields c (Option ℕ)) (mem : ℕ → ℕ) :
    ScratchInput.installPrefix mem
      (((pins I M A f).map (Bool.toNat ∘ BitFrame.Source.value mem)).getD · 0)
      base (span c I M A) = install mem base I M A (f.load mem) := by
  funext a
  by_cases ha : base ≤ a ∧ a < base + span c I M A
  · simp only [install, ScratchInput.installPrefix, ite_eq_left ha]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, pins_length]; omega)]
    simp only [pins, List.getElem_map, List.getElem_ofFn, Function.comp_apply, value_select]
  · simp only [install, ScratchInput.installPrefix, ite_eq_right ha]

/-- Bases of the two checked boundary rows and the bounded exponent vector. -/
structure Layout where
  /-- Base of the source row in `CartierRow.indexWords` order. -/
  source : ℕ
  /-- Base of the target row in `CartierRow.indexWords` order. -/
  target : ℕ
  /-- Base of the exponent vector in parameter order. -/
  exponent : ℕ

section Boxed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h a H c : ℕ}

private def axisWord (param : ι ≃ Fin h) : Option ι → Fin (h + 2)
  | none => 0
  | some t => (param t).succ.succ

/-- Select the source words from the existing boundary and exponent storage. The distinguished
axis has monomial exponent zero. -/
def addresses (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (L : Layout) :
    Fields c (Option ℕ) where
  sourceBasis := some (L.source + (0 : Fin (h + 1)).succ.val)
  targetBasis := some (L.target + (0 : Fin (h + 1)).succ.val)
  source l := some (L.source + (axisWord param (axes.symm l)).val)
  target l := some (L.target + (axisWord param (axes.symm l)).val)
  monomial l := (axes.symm l).map fun t => L.exponent + (param t).val

/-- The source and target rectangles match the actual words of the boxed indices.
The exponent words use the same parameter enumeration. -/
structure Boxed (L : Layout) (param : ι ≃ Fin h) (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Source row word image. -/
  source : ∀ t : Fin (h + 2), mem (L.source + t.val) = indexWords param (Equiv.refl _) i t
  /-- Target row word image. -/
  target : ∀ t : Fin (h + 2), mem (L.target + t.val) = indexWords param (Equiv.refl _) j t
  /-- Checked exponent word image. -/
  exponent : ∀ t : ι, mem (L.exponent + (param t).val) = m t

/-- Frame a boxed input below a single scratch boundary. -/
theorem Boxed.of_agree_below {L : Layout} {param : ι ≃ Fin h} {i j : Index ι (Fin a) H}
    {m : ι → ℕ} {mem out : ℕ → ℕ} {top : ℕ} (hb : Boxed L param i j m mem)
    (hs : L.source + (h + 2) ≤ top) (ht : L.target + (h + 2) ≤ top)
    (he : L.exponent + h ≤ top) (same : ∀ q < top, out q = mem q) :
    Boxed L param i j m out :=
  ⟨fun q => (same _ ((Nat.add_lt_add_left q.isLt _).trans_le hs)).trans (hb.source q),
    fun q => (same _ ((Nat.add_lt_add_left q.isLt _).trans_le ht)).trans (hb.target q),
    fun q => (same _ ((Nat.add_lt_add_left (param q).isLt _).trans_le he)).trans (hb.exponent q)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The original rows and exponent addresses are read-only below the new prefix. -/
theorem addresses_below (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (L : Layout)
    (base : ℕ)
    (hs : L.source + (h + 2) ≤ base) (ht : L.target + (h + 2) ≤ base)
    (hm : L.exponent + h ≤ base) : (addresses param axes L).Below base := by
  have ofSome {x : ℕ} (hx : x < base) : ∀ z ∈ some x, z < base :=
    fun _ hz => Option.some.inj hz ▸ hx
  refine ⟨ofSome (by omega), ofSome (by omega),
    fun l => ofSome ((Nat.add_lt_add_left (axisWord param (axes.symm l)).isLt _).trans_le hs),
    fun l => ofSome ((Nat.add_lt_add_left (axisWord param (axes.symm l)).isLt _).trans_le ht),
    fun l z hz => ?_⟩
  cases he : axes.symm l with
  | none => simp [addresses, he] at hz
  | some t =>
    exact ofSome ((Nat.add_lt_add_left (param t).isLt _).trans_le hm) z
      (by simpa only [addresses, he, Option.map_some] using hz)

private theorem indexWords_axis (param : ι ≃ Fin h) (i : Index ι (Fin a) H) (l : Option ι) :
    indexWords param (Equiv.refl _) i (axisWord param l) =
      (i.1.val l + (l.elim H (fun _ => 0) : ℕ)).toNat := by
  cases l with
  | none => rfl
  | some t => simp only [axisWord, indexWords, Fin.cons_succ, Equiv.symm_apply_apply,
      Option.elim_some, Nat.cast_zero, Int.add_zero]

variable {k : Type*} [Field k] [Finite k] {p b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The concrete packed memory image is ready for the exact native graph entry template. -/
theorem boxed_ready {r : ℕ} (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c)
    (L : Layout) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M base : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ) (x : Data r)
    (hx : Boxed L param i j m x.mem) :
    let μ := fun l : Option ι => l.elim 0 m
    let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) base
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    let f := (addresses param axes L).load x.mem
    addr.Ready axis fixed b (Nat.clog 2 p)
      (⟨x.regs, install x.mem base I M (Nat.clog 2 a) f⟩ : Data r) := by
  intro μ addr axis fixed f
  refine ready base x f axis fixed b (Nat.clog 2 p) (reads base f axis fixed ?_ ?_ ?_ ?_ ?_)
  · exact congrArg (lowBits _) (hx.source 1).symm
  · exact congrArg (lowBits _) (hx.target 1).symm
  all_goals
    intro l
    simp only [axis, torusEntryAxis, publicTorusAxisOfBits, entryCoordinateOfIndices, f,
      Fields.load, addresses, Option.elim_some, hx.source, hx.target, indexWords_axis, μ]
  cases axes.symm l with
  | none => rfl
  | some t => simp only [Option.elim_some, Option.map_some, hx.exponent]

end Boxed

end TorusEntryInput

end Cslib.Circuits.Arithmetic.ParseTable

end
