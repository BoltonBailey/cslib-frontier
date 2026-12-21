/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsFlatten
public import CslibFrontier.Languages.Digital.CellNetlist
import Mathlib.Data.List.Basic

/-!
# Cell netlists extracted from a layout, checked

The last step of a layout extraction: from the flattened shapes of a layout, the placements of
library cells in its top structure, and the pin shapes of each library cell, produce a cell
netlist (`Cslib.Digital.CellNetlist`) whose cells are wired by the nets of the layout.

An untrusted extractor proposes a certificate (`Cslib.Layout.Extraction`): a net label for every
flattened shape, the net of every pin of every placed cell, the nets of the primary inputs, and
an order of the combinational cells. The checker `Cslib.Layout.extract`

* flattens the top structure (`Cslib.Layout.Gds.flatten`) and requires the labelled shapes to be
  exactly the flattened shapes;
* places the pin shapes of each cell instance by the instance's transformation and labels them
  with the certificate's pin nets;
* checks the labels of shapes and pins together with the two checks of
  `Cslib.Layout.label_eq_iff_connected` (no short over any contact, no open over conducting
  contacts) for a layer stack `join`;
* numbers the nets driven by inputs, flip-flop outputs and cell outputs (each net driven once,
  every pin read is driven), and outputs the cell netlist, which must be well formed (its cells
  in topological order).

Its soundness is in terms of the geometry. For an accepted certificate
(`Cslib.Layout.Extraction.checked_of_extract`):

* the labelled shapes are the denotation of the top structure
  (`Cslib.Layout.Extraction.labels_eq_denote`);
* two labelled shapes, layout shapes or placed pin shapes, carry the same net exactly when
  they are connected (`Cslib.Layout.Extraction.label_eq_iff_connected`), and, for shapes on
  driven nets, exactly when they have the same signal number
  (`Cslib.Layout.Extraction.signal_eq_iff`);
* every pin used by a placed cell's function has a placed, labelled shape
  (`Cslib.Layout.Extraction.exists_pin_shape`) on a driven net
  (`Cslib.Layout.Extraction.net_mem_driven`);
* the netlist's signals are those numbers: input `m` is signal `m`
  (`Cslib.Layout.Extraction.signal_input`), the `r`-th flip-flop's output is signal
  `inputs + r` and its next state reads its data net (`Cslib.Layout.Extraction.signal_dff`),
  and the `j`-th combinational cell is cell `j`, with its output signal and its input
  signals (`Cslib.Layout.Extraction.signal_comb`, `Cslib.Layout.Extraction.mem_order_of_comb`).

Cells are placed by the references of the top structure only (one level of hierarchy, as in
a placed and routed design). A reference to a structure that is not a library cell (a via, for
example) contributes shapes but no pins.

## Main definitions

* `Cslib.Layout.CellFunction`, `Cslib.Layout.LibCell`: library cells with pin shapes and their
  function (a Boolean expression of input pins, a flip-flop, or no logic).
* `Cslib.Layout.Extraction`, `Cslib.Layout.extract`: the certificate and the checker.

## Main results

* `Cslib.Layout.Extraction.labels_eq_denote`, `Cslib.Layout.Extraction.label_eq_iff_connected`,
  `Cslib.Layout.Extraction.signal_eq_iff`, `Cslib.Layout.Extraction.exists_pin_shape`,
  `Cslib.Layout.Extraction.net_mem_driven`, `Cslib.Layout.Extraction.signal_input`,
  `Cslib.Layout.Extraction.signal_dff`, `Cslib.Layout.Extraction.signal_comb`.

## Implementation notes

The module is an `@[expose] public section`: `extract` and the definitions it runs are evaluated
on concrete layouts by `decide +kernel`, also from other modules, as `Cslib.Layout.Gds.decode`
and `Cslib.Layout.Gds.flatten` are.
-/

@[expose] public section

namespace Cslib.Layout

open Cslib.Digital

/-- What a library cell computes, on the positions of its pins. -/
inductive CellFunction where
  /-- A combinational cell: output pin `out` is `f` of the input pins `ins` (variable `k` of
  `f` is pin `ins[k]`). -/
  | comb (f : BoolExpr) (ins : List Nat) (out : Nat)
  /-- A D flip-flop with data pin `d` and output pin `q`. -/
  | dff (d q : Nat)
  /-- No logic (a filler, a tap, a decoupling cell). -/
  | passive
  deriving DecidableEq, Repr

/-- A library cell: the name of its structure, the shapes of each pin (in the cell's
coordinates) and its function. -/
structure LibCell where
  /-- The structure name. -/
  name : List UInt8
  /-- The shapes of each pin. -/
  pins : List (List LayerRect)
  /-- The function. -/
  fn : CellFunction
  deriving DecidableEq, Repr

/-- The certificate of an extraction, proposed by an untrusted extractor. -/
structure Extraction where
  /-- Every flattened shape of the top structure with its net, in the order of flattening. -/
  labels : List (LayerRect × Nat)
  /-- For each reference of the top structure, the net of each pin of its cell. -/
  pinNets : List (List Nat)
  /-- The nets of the primary inputs. -/
  inputs : List Nat
  /-- The positions (among the references of the top structure) of the combinational cells,
  in topological order. -/
  order : List Nat
  deriving DecidableEq, Repr

/-- The pins a cell function uses: its output and inputs, or a flip-flop's data and output. -/
def CellFunction.pins : CellFunction → List Nat
  | .comb _ ins out => out :: ins
  | .dff d q => [d, q]
  | .passive => []

/-- The library cell of a structure name. -/
def libFind (lib : List LibCell) (name : List UInt8) : Option LibCell :=
  lib.find? (·.name == name)

/-- The references of the top structure. -/
def topRefs (cells : List Gds.Cell) (top : List UInt8) : List Gds.Ref :=
  ((cells.find? (·.name == top)).map (·.refs)).getD []

/-- The pin shapes of each reference, placed by its transformation (none for a structure that
is not a library cell). -/
def placedPins (lib : List LibCell) (refs : List Gds.Ref) : List (List (List LayerRect)) :=
  refs.map fun r => match libFind lib r.name with
    | some c => c.pins.map (·.map r.trans.shape)
    | none => []

/-- Pin shapes labelled with their nets. -/
def pinLabels (pins : List (List (List LayerRect))) (nets : List (List Nat)) :
    List (LayerRect × Nat) :=
  (List.zipWith (fun ps ns => (List.zipWith (fun ss n => ss.map (·, n)) ps ns).flatten)
    pins nets).flatten

namespace Extraction

variable (join : Nat → Nat → Bool) (lib : List LibCell) (cells : List Gds.Cell)
  (top : List UInt8) (x : Extraction)

/-- All labelled shapes: the flattened shapes, then the placed pin shapes. -/
def labelled : List (LayerRect × Nat) :=
  x.labels ++ pinLabels (placedPins lib (topRefs cells top)) x.pinNets

/-- The net on pin `k` of reference `i`. -/
def net (i k : Nat) : Nat := (x.pinNets.getD i []).getD k 0

/-- The function of reference `i`. -/
def fnAt (i : Nat) : CellFunction :=
  match (topRefs cells top)[i]? with
  | some r => match libFind lib r.name with
    | some c => c.fn
    | none => .passive
  | none => .passive

/-- The positions of the flip-flops among the references. -/
def dffs : List Nat :=
  (List.range (topRefs cells top).length).filter fun i =>
    match fnAt lib cells top i with
    | .dff _ _ => true
    | _ => false

/-- The net on the output of the flip-flop at reference `i`. -/
def qNet (i : Nat) : Nat :=
  match fnAt lib cells top i with
  | .dff _ q => x.net i q
  | _ => 0

/-- The net on the output of the combinational cell at reference `i`. -/
def outNet (i : Nat) : Nat :=
  match fnAt lib cells top i with
  | .comb _ _ o => x.net i o
  | _ => 0

/-- The nets with a driver, in signal order: inputs, flip-flop outputs, cell outputs. -/
def driven : List Nat :=
  x.inputs ++ (dffs lib cells top).map (x.qNet lib cells top) ++
    x.order.map (x.outNet lib cells top)

/-- The signal number of a net: its position among the driven nets. -/
def signal (n : Nat) : Nat := (driven lib cells top x).idxOf n

/-- The extracted cell netlist. -/
def netlist : CellNetlist where
  inputs := x.inputs.length
  next := (dffs lib cells top).map fun i => match fnAt lib cells top i with
    | .dff d _ => signal lib cells top x (x.net i d)
    | _ => 0
  cells := x.order.map fun i => match fnAt lib cells top i with
    | .comb f ins _ => (f, ins.map fun k => signal lib cells top x (x.net i k))
    | _ => (.const false, [])

/-- The nets read by cells and flip-flops. -/
def readNets : List Nat :=
  ((List.range (topRefs cells top).length).map fun i => match fnAt lib cells top i with
    | .comb _ ins _ => ins.map (x.net i)
    | .dff d _ => [x.net i d]
    | .passive => []).flatten

/-- The pin nets match the pins: one list per reference, one net per pin. -/
def pinNetsOk : Bool :=
  (placedPins lib (topRefs cells top)).length == x.pinNets.length &&
    (List.zipWith (fun ps ns => ps.length == ns.length) (placedPins lib (topRefs cells top))
      x.pinNets).all id

/-- Every pin that the function of a placed library cell uses exists and has a shape. -/
def pinsOk : Bool :=
  (topRefs cells top).all fun r => match libFind lib r.name with
    | some c => c.fn.pins.all fun k => match c.pins[k]? with
      | some ss => !ss.isEmpty
      | none => false
    | none => true

/-- The combinational cells are listed in `order` once each, and nothing else is. -/
def orderOk : Bool :=
  let isComb := fun i => match fnAt lib cells top i with
    | .comb _ _ _ => true
    | _ => false
  decide x.order.Nodup && x.order.all isComb &&
    (List.range (topRefs cells top).length).all fun i => !isComb i || x.order.contains i

/-- The first check that fails, given the flattened shapes `flat`. -/
def problem (flat : List LayerRect) : Option String :=
  if x.labels.map (·.1) ≠ flat then some "the labelled shapes are not the flattened shapes"
  else if !x.pinNetsOk lib cells top then some "the pin nets do not match the pins"
  else if !pinsOk lib cells top then some "a cell function uses a pin without shapes"
  else if ¬NoShort (LayerRect.contact join) (x.labelled lib cells top) then
    some "a short: shapes of two nets touch"
  else if !connCheck (LayerRect.link join) [] (x.labelled lib cells top) then
    some "an open: a net is not connected"
  else if !x.orderOk lib cells top then
    some "the order does not list each combinational cell once"
  else if ¬(x.driven lib cells top).Nodup then some "a net has two drivers"
  else if !(x.readNets lib cells top).all (x.driven lib cells top).contains then
    some "a pin reads a net without a driver"
  else if !(x.netlist lib cells top).WellFormed then
    some "the cells are not in topological order"
  else none

end Extraction

/-- **The checker**: the extracted cell netlist, if the certificate checks. -/
def extract (join : Nat → Nat → Bool) (lib : List LibCell) (cells : List Gds.Cell)
    (top : List UInt8) (x : Extraction) : Except String CellNetlist :=
  match Gds.flatten cells top with
  | .error e => .error e
  | .ok flat =>
    match x.problem join lib cells top flat with
    | some m => .error m
    | none => .ok (x.netlist lib cells top)

namespace Extraction

/-- What an accepted certificate satisfies: every check of `Cslib.Layout.extract`. -/
structure Checked (join : Nat → Nat → Bool) (lib : List LibCell) (cells : List Gds.Cell)
    (top : List UInt8) (x : Extraction) : Prop where
  /-- The labelled shapes are the flattened shapes. -/
  flat : Gds.flatten cells top = .ok (x.labels.map (·.1))
  /-- One net per pin. -/
  pinNets : x.pinNetsOk lib cells top = true
  /-- Used pins exist and have shapes. -/
  pins : pinsOk lib cells top = true
  /-- No short. -/
  noShort : NoShort (LayerRect.contact join) (x.labelled lib cells top)
  /-- No open. -/
  connected : connCheck (LayerRect.link join) [] (x.labelled lib cells top) = true
  /-- The order lists the combinational cells. -/
  order : x.orderOk lib cells top = true
  /-- Each driven net has one driver. -/
  nodup : (x.driven lib cells top).Nodup
  /-- Every net read is driven. -/
  readDriven : ∀ n ∈ x.readNets lib cells top, n ∈ x.driven lib cells top
  /-- The netlist is well formed. -/
  wellFormed : (x.netlist lib cells top).WellFormed = true

variable {join : Nat → Nat → Bool} {lib : List LibCell} {cells : List Gds.Cell}
  {top : List UInt8} {x : Extraction} {C : CellNetlist}

/-- An accepted certificate passed every check, and the netlist is the extracted one. -/
theorem checked_of_extract (h : extract join lib cells top x = .ok C) :
    Checked join lib cells top x ∧ C = x.netlist lib cells top := by
  unfold extract at h
  split at h
  · cases h
  · rename_i flat hf
    split at h
    · cases h
    · rename_i hp
      simp only [Except.ok.injEq] at h
      unfold problem at hp
      split_ifs at hp with h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp only [ne_eq, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false,
        List.all_eq_true, List.contains_iff_mem] at h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact ⟨⟨h1 ▸ hf, h2, h3, h4, h5, h6, h7, h8, h9⟩, h.symm⟩

/-- **The labelled shapes are the layout**: for every fuel at least the number of structures,
they are the denotation of the top structure (`Cslib.Layout.Gds.denote`). -/
theorem labels_eq_denote (h : extract join lib cells top x = .ok C) {fuel : Nat}
    (hf : cells.length ≤ fuel) : x.labels.map (·.1) = Gds.denote cells fuel top .id := by
  rw [Gds.denote_of_flatten (checked_of_extract h).1.flat hf .id]
  simp [Trans.shape_id]

/-- **Labels are the connected components**: two labelled shapes (layout shapes or placed pin
shapes) carry the same net exactly when a chain of conducting contacts joins them. -/
theorem label_eq_iff_connected (h : extract join lib cells top x = .ok C)
    {p q : LayerRect × Nat} (hp : p ∈ x.labelled lib cells top)
    (hq : q ∈ x.labelled lib cells top) :
    p.2 = q.2 ↔
      Relation.ReflTransGen (Linked (LayerRect.link join) (x.labelled lib cells top)) p q :=
  Cslib.Layout.label_eq_iff_connected (fun _ _ => LayerRect.contact_of_link)
    (checked_of_extract h).1.noShort (checked_of_extract h).1.connected hp hq

/-- **Same signal exactly when connected**: for a labelled shape on a driven net, another
labelled shape has the same signal number exactly when the two are connected. -/
theorem signal_eq_iff (h : extract join lib cells top x = .ok C) {p q : LayerRect × Nat}
    (hp : p ∈ x.labelled lib cells top) (hq : q ∈ x.labelled lib cells top)
    (hpd : p.2 ∈ x.driven lib cells top) :
    x.signal lib cells top p.2 = x.signal lib cells top q.2 ↔
      Relation.ReflTransGen (Linked (LayerRect.link join) (x.labelled lib cells top)) p q := by
  rw [signal, signal, List.idxOf_inj hpd]
  exact label_eq_iff_connected h hp hq

/-! ### Pins -/

private theorem pinNetsOk_spec (h : x.pinNetsOk lib cells top = true) :
    (placedPins lib (topRefs cells top)).length = x.pinNets.length ∧
      ∀ i (h1 : i < (placedPins lib (topRefs cells top)).length) (h2 : i < x.pinNets.length),
        (placedPins lib (topRefs cells top))[i].length = x.pinNets[i].length := by
  simp only [pinNetsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id] at h
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := h.2 _ (List.getElem_mem (l := List.zipWith (fun ps ns => ps.length == ns.length)
    (placedPins lib (topRefs cells top)) x.pinNets) (n := i) (by simp [h1, h2]))
  simpa [List.getElem_zipWith] using this

private theorem mem_pinLabels {pins : List (List (List LayerRect))} {nets : List (List Nat)}
    {i k : Nat} (hi : i < pins.length) (hi' : i < nets.length) (hk : k < pins[i].length)
    (hk' : k < nets[i].length) {s : LayerRect} (hs : s ∈ pins[i][k]) :
    (s, (nets.getD i []).getD k 0) ∈ pinLabels pins nets := by
  unfold pinLabels
  rw [List.mem_flatten]
  refine ⟨_, List.getElem_mem (l := List.zipWith (fun ps ns =>
    (List.zipWith (fun ss n => ss.map (·, n)) ps ns).flatten) pins nets) (n := i)
    (by simp [hi, hi']),
    ?_⟩
  rw [List.getElem_zipWith, List.mem_flatten]
  refine ⟨_, List.getElem_mem (l := List.zipWith (fun ss n => ss.map (·, n)) pins[i] nets[i])
    (n := k) (by simp [hk, hk']), ?_⟩
  rw [List.getElem_zipWith, List.mem_map]
  exact ⟨s, hs, by simp [List.getD_eq_getElem?_getD, hi', hk']⟩

private theorem fnAt_eq {i : Nat} (hi : i < (topRefs cells top).length) {c : LibCell}
    (hc : libFind lib (topRefs cells top)[i].name = some c) : fnAt lib cells top i = c.fn := by
  simp [fnAt, hi, hc]

/-- **Every used pin is on the layout**: each pin that the function of a placed library cell
uses has a shape, placed by the cell's reference and labelled with the pin's net. -/
theorem exists_pin_shape (h : extract join lib cells top x = .ok C) {i : Nat}
    (hi : i < (topRefs cells top).length) {c : LibCell}
    (hc : libFind lib (topRefs cells top)[i].name = some c) {k : Nat} (hk : k ∈ c.fn.pins) :
    ∃ s ∈ c.pins.getD k [], ((topRefs cells top)[i].trans.shape s, x.net i k) ∈
      pinLabels (placedPins lib (topRefs cells top)) x.pinNets := by
  obtain ⟨hck, -⟩ := checked_of_extract h
  have hpins := hck.pins
  simp only [pinsOk, List.all_eq_true] at hpins
  have hr := hpins _ (List.getElem_mem hi)
  rw [hc] at hr
  simp only [List.all_eq_true] at hr
  have hk' := hr k hk
  split at hk'
  · rename_i ss hss
    obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.1 hss
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq] at hk'
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hk'
    obtain ⟨hlen, hlen'⟩ := pinNetsOk_spec hck.pinNets
    have hpi : i < (placedPins lib (topRefs cells top)).length := by simp [placedPins, hi]
    have hpl : (placedPins lib (topRefs cells top))[i] = c.pins.map (·.map
        (topRefs cells top)[i].trans.shape) := by simp [placedPins, hc]
    have hni : i < x.pinNets.length := hlen ▸ hpi
    have hkp : k < (placedPins lib (topRefs cells top))[i].length := by simp [hpl, hkl]
    refine ⟨s, by simp [List.getD_eq_getElem?_getD, hkl, hs], ?_⟩
    refine mem_pinLabels hpi hni hkp ((hlen' i hpi hni) ▸ hkp) ?_
    simp only [hpl, List.getElem_map]
    exact List.mem_map_of_mem hs
  · cases hk'

/-- **Every used pin is on a driven net**: inputs are read nets (checked to be driven), outputs
are driven by their cell. -/
theorem net_mem_driven (h : extract join lib cells top x = .ok C) {i : Nat}
    (hi : i < (topRefs cells top).length) {c : LibCell}
    (hc : libFind lib (topRefs cells top)[i].name = some c) {k : Nat} (hk : k ∈ c.fn.pins) :
    x.net i k ∈ x.driven lib cells top := by
  obtain ⟨hck, -⟩ := checked_of_extract h
  have hf := fnAt_eq hi hc
  have hread : ∀ n, n ∈ (match c.fn with
      | .comb _ ins _ => ins.map (x.net i)
      | .dff d _ => [x.net i d]
      | .passive => []) → n ∈ x.driven lib cells top := by
    intro n hn
    refine hck.readDriven n ?_
    simp only [readNets, List.mem_flatten, List.mem_map, List.mem_range]
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    rw [hf]
    exact hn
  revert hk
  cases hcf : c.fn with
  | comb f ins o =>
    intro hk
    simp only [CellFunction.pins, List.mem_cons] at hk
    rcases hk with rfl | hk
    · have ho := hck.order
      simp only [orderOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.contains_iff_mem, List.mem_range] at ho
      have hmem : i ∈ x.order := by
        rcases ho.2 i hi with h' | h'
        · simp [hf, hcf] at h'
        · exact h'
      simp only [driven, List.mem_append, List.mem_map]
      exact .inr ⟨i, hmem, by simp [outNet, hf, hcf]⟩
    · exact hread _ (by rw [hcf]; exact List.mem_map_of_mem hk)
  | dff d q =>
    intro hk
    simp only [CellFunction.pins, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl
    · exact hread _ (by simp [hcf])
    · simp only [driven, List.mem_append, List.mem_map]
      refine .inl (.inr ⟨i, ?_, by simp [qNet, hf, hcf]⟩)
      simp [dffs, hi, hf, hcf]
  | passive => intro hk; simp [CellFunction.pins] at hk

/-! ### Signals of the netlist -/

private theorem idxOf_left {A B D : List Nat} (hn : (A ++ B ++ D).Nodup) {m : Nat}
    (hm : m < A.length) : (A ++ B ++ D).idxOf A[m] = m := by
  have := hn.idxOf_getElem m (by simp; omega)
  rwa [List.getElem_append_left (by simp; omega), List.getElem_append_left hm] at this

private theorem idxOf_mid {A B D : List Nat} (hn : (A ++ B ++ D).Nodup) {r : Nat}
    (hr : r < B.length) : (A ++ B ++ D).idxOf B[r] = A.length + r := by
  have := hn.idxOf_getElem (A.length + r) (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at this
  simpa using this

private theorem idxOf_right {A B D : List Nat} (hn : (A ++ B ++ D).Nodup) {j : Nat}
    (hj : j < D.length) : (A ++ B ++ D).idxOf D[j] = A.length + B.length + j := by
  have := hn.idxOf_getElem (A.length + B.length + j) (by simp; omega)
  rw [List.getElem_append_right (by simp)] at this
  simpa using this

/-- **Inputs**: primary input `m` is signal `m`. -/
theorem signal_input (h : extract join lib cells top x = .ok C) {m : Nat}
    (hm : m < x.inputs.length) : x.signal lib cells top x.inputs[m] = m :=
  idxOf_left (checked_of_extract h).1.nodup hm

/-- **Flip-flops**: the `r`-th flip-flop, at reference `(dffs lib cells top)[r]`, drives signal
`C.inputs + r` on its output net, and its next state reads the signal of its data net, a signal
of `C`. -/
theorem signal_dff (h : extract join lib cells top x = .ok C) {r : Nat}
    (hr : r < (dffs lib cells top).length) {d q : Nat}
    (hf : fnAt lib cells top (dffs lib cells top)[r] = .dff d q) :
    x.signal lib cells top (x.net (dffs lib cells top)[r] q) = C.inputs + r ∧
      C.next.getD r 0 = x.signal lib cells top (x.net (dffs lib cells top)[r] d) ∧
      x.signal lib cells top (x.net (dffs lib cells top)[r] d) < C.stable + C.cells.length := by
  obtain ⟨hck, rfl⟩ := checked_of_extract h
  refine ⟨?_, ?_, ?_⟩
  · have := idxOf_mid (A := x.inputs) (D := x.order.map (x.outNet lib cells top)) hck.nodup
      (B := (dffs lib cells top).map (x.qNet lib cells top)) (r := r) (by simpa using hr)
    simp only [List.getElem_map, qNet, hf] at this
    exact this
  · simp [netlist, List.getD_eq_getElem?_getD, hr, hf]
  · have hmem : x.net (dffs lib cells top)[r] d ∈ x.driven lib cells top := by
      refine hck.readDriven _ ?_
      have hi : (dffs lib cells top)[r] < (topRefs cells top).length := by
        have := List.getElem_mem hr
        simp only [dffs, List.mem_filter, List.mem_range] at this
        exact this.1
      simp only [readNets, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨_, ⟨_, hi, by rw [hf]⟩, by simp⟩
    have := List.idxOf_lt_length_of_mem hmem
    simpa [signal, driven, netlist, CellNetlist.stable, CellNetlist.regs, Nat.add_assoc]
      using this

/-- **Cells**: the `j`-th cell of `x.order`, at reference `x.order[j]`, is cell `j` of `C`: its
output net is signal `C.stable + j`, and its pins read the signals of its input nets. -/
theorem signal_comb (h : extract join lib cells top x = .ok C) {j : Nat}
    (hj : j < x.order.length) {f : BoolExpr} {ins : List Nat} {o : Nat}
    (hf : fnAt lib cells top x.order[j] = .comb f ins o) :
    x.signal lib cells top (x.net x.order[j] o) = C.stable + j ∧
      C.cells.getD j (.const false, []) =
        (f, ins.map fun k => x.signal lib cells top (x.net x.order[j] k)) := by
  obtain ⟨hck, rfl⟩ := checked_of_extract h
  refine ⟨?_, ?_⟩
  · have := idxOf_right (A := x.inputs) (B := (dffs lib cells top).map (x.qNet lib cells top))
      (D := x.order.map (x.outNet lib cells top)) hck.nodup (j := j) (by simpa using hj)
    simp only [List.getElem_map, outNet, hf, List.length_map] at this
    simpa [signal, driven, netlist, CellNetlist.stable, CellNetlist.regs, Nat.add_assoc]
      using this
  · simp [netlist, List.getD_eq_getElem?_getD, hj, hf]

/-- **Each combinational cell is in the netlist once**: it appears in `x.order`, which has no
repetition. -/
theorem mem_order_of_comb (h : extract join lib cells top x = .ok C) {i : Nat}
    {f : BoolExpr} {ins : List Nat} {o : Nat}
    (hf : fnAt lib cells top i = .comb f ins o) : i ∈ x.order ∧ x.order.Nodup := by
  have hi : i < (topRefs cells top).length := by
    by_contra hlt
    simp [fnAt, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hf
  have ho := (checked_of_extract h).1.order
  simp only [orderOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, List.mem_range, decide_eq_true_eq] at ho
  refine ⟨?_, ho.1.1⟩
  rcases ho.2 i hi with h' | h'
  · simp [hf] at h'
  · exact h'

end Extraction

/-! ### Example: two inverters, from bytes to a cell netlist -/

section Example

/-- The bytes of a layout with two structures. `INV` has two pin rectangles on layer 1:
`A` at `[0, 2] × [0, 2]` and `Y` at `[8, 10] × [0, 2]`. `TOP` places `INV` at the origin and,
mirrored, at `(30, 2)`, and wires them on layer 1 with three paths of width 2: input to the first
`A`, first `Y` to second `A`, second `Y` out, where a via (layer 2) joins a layer-3 rectangle. -/
private def invBytes : List UInt8 :=
  [0, 6, 0, 2, 2, 88, 0, 28, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 2, 6, 76, 73, 66, 0, 0, 20, 3, 5, 62, 65,
    137, 55, 75, 198, 167, 240, 57, 68, 184, 47, 160, 155, 90, 84, 0, 28,
    5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 6, 73, 78,
    86, 0, 0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2,
    0, 0, 0, 44, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    17, 0, 0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2,
    0, 0, 0, 44, 16, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0,
    0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 2, 0, 0,
    0, 8, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4,
    17, 0, 0, 4, 7, 0, 0, 28, 5, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 6, 6, 84, 79, 80, 0, 0, 4, 10, 0, 0, 8,
    18, 6, 73, 78, 86, 0, 0, 12, 16, 3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 17, 0, 0, 4, 10, 0, 0, 8, 18, 6, 73, 78,
    86, 0, 0, 6, 26, 1, 128, 0, 0, 12, 16, 3, 0, 0, 0, 30,
    0, 0, 0, 2, 0, 4, 17, 0, 0, 4, 9, 0, 0, 6, 13, 2,
    0, 1, 0, 6, 14, 2, 0, 0, 0, 6, 33, 2, 0, 0, 0, 8,
    15, 3, 0, 0, 0, 2, 0, 20, 16, 3, 255, 255, 255, 246, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 17, 0, 0, 4,
    9, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0, 0, 6,
    33, 2, 0, 0, 0, 8, 15, 3, 0, 0, 0, 2, 0, 20, 16, 3,
    0, 0, 0, 10, 0, 0, 0, 1, 0, 0, 0, 30, 0, 0, 0, 1,
    0, 4, 17, 0, 0, 4, 9, 0, 0, 6, 13, 2, 0, 1, 0, 6,
    14, 2, 0, 0, 0, 6, 33, 2, 0, 0, 0, 8, 15, 3, 0, 0,
    0, 2, 0, 20, 16, 3, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0,
    0, 50, 0, 0, 0, 1, 0, 4, 17, 0, 0, 4, 8, 0, 0, 6,
    13, 2, 0, 2, 0, 6, 14, 2, 0, 0, 0, 44, 16, 3, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0,
    0, 48, 0, 0, 0, 2, 0, 0, 0, 46, 0, 0, 0, 2, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 4, 17, 0, 0, 4, 8, 0, 0, 6,
    13, 2, 0, 3, 0, 6, 14, 2, 0, 0, 0, 44, 16, 3, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0,
    0, 48, 0, 0, 0, 10, 0, 0, 0, 46, 0, 0, 0, 10, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 4, 17, 0, 0, 4, 7, 0, 0, 4,
    4, 0]

/-- Layers 1 and 3 conduct; layer 2 is the cut between them. -/
private def join (a b : Nat) : Bool :=
  let m1 := Gds.layerKey 1 0; let v := Gds.layerKey 2 0; let m2 := Gds.layerKey 3 0
  a == b || (a == v && (b == m1 || b == m2)) || (b == v && (a == m1 || a == m2))

/-- The inverter: pin `0` is `A`, pin `1` is `Y`, and `Y = ¬A`. -/
private def invCell : LibCell :=
  ⟨[0x49, 0x4E, 0x56], [[⟨Gds.layerKey 1 0, ⟨0, 0, 2, 2⟩⟩], [⟨Gds.layerKey 1 0, ⟨8, 0, 10, 2⟩⟩]],
    .comb (.not (.var 0)) [0] 1⟩

/-- The library: the inverter. -/
private def lib : List LibCell := [invCell]

private def m1 (x0 y0 x1 y1 : Int) : LayerRect := ⟨Gds.layerKey 1 0, ⟨x0, y0, x1, y1⟩⟩

/-- The extractor's certificate: nets `0` (input), `1` (between the inverters), `2` (output). -/
private def cert : Extraction where
  labels := [(m1 (-10) 0 0 2, 0), (m1 10 0 30 2, 1), (m1 40 0 50 2, 2),
    (⟨Gds.layerKey 2 0, ⟨46, 0, 48, 2⟩⟩, 2), (⟨Gds.layerKey 3 0, ⟨46, 0, 48, 10⟩⟩, 2),
    (m1 0 0 2 2, 0), (m1 8 0 10 2, 1), (m1 30 0 32 2, 1), (m1 38 0 40 2, 2)]
  pinNets := [[0, 1], [1, 2]]
  inputs := [0]
  order := [0, 1]

/-- The two inverters in a chain: signal `0` is the input, `1` and `2` the inverter outputs. -/
private def invChain : CellNetlist := ⟨1, [], [(.not (.var 0), [0]), (.not (.var 0), [1])]⟩

/-- **End to end**: the bytes read as records, decode to a library, and the certificate checks
against its top structure, giving the hand-written netlist. -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join lib l.cells [0x54, 0x4F, 0x50] cert).toOption) = some invChain := by
  decide +kernel

/-- Labelling the middle wire with the output net is rejected (it touches shapes of net `1`). -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join lib l.cells [0x54, 0x4F, 0x50]
          { cert with labels := cert.labels.set 1 (m1 10 0 30 2, 2) }).toOption) = none := by
  decide +kernel

/-- The same layout read as two flip-flops (pin `0` is `D`, pin `1` is `Q`): no cells, and the
second flip-flop reads the output of the first. -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join [{ invCell with fn := .dff 0 1 }] l.cells [0x54, 0x4F, 0x50]
          { cert with order := [] }).toOption) = some ⟨1, [0, 1], []⟩ := by
  decide +kernel

/-- Rejected: a cell function that uses a pin the cell does not have, and one that uses a pin
without shapes. -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join [{ invCell with fn := .comb (.not (.var 0)) [0] 5 }] l.cells
          [0x54, 0x4F, 0x50] cert).toOption) = none ∧
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join [{ invCell with pins := [[⟨Gds.layerKey 1 0, ⟨0, 0, 2, 2⟩⟩], []] }] l.cells
          [0x54, 0x4F, 0x50] cert).toOption) = none := by
  decide +kernel

end Example

end Cslib.Layout
