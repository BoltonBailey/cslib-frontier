/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds
public import CslibFrontier.Foundations.Data.BitString.Counter

/-!
# Local recipes for one prepared terminal contraction

A local recipe is a small concrete description of the private check at one terminal
position. Every bit it reads is a source: a bit of the guessed hidden word, a bit of the
received input, or a constant. A recipe lists

* the width of the hidden word;
* the prepared fields, each a fixed list of sources;
* the selector maps, each decoded by one fixed list interpreter;
* the old assignments handed to the owners of the preceding stage.

`Represents` relates a recipe to a `PreparedContraction` at a position. It states the
observables of the contraction (hidden word, prepared words, map admission, the label
histogram, and the old assignments), so recipes of consecutive stages compose.

The identity recipe represents the depth-zero contraction. A two-copy example below
checks variable-width slices, labels and rejection at each admission test.

## Main definitions

* `Recipe.Src`, `Recipe.Src.read`, `Recipe.Src.readAll`: sources and their values.
* `Recipe.SelectorMap`: one selector map with its admission check and decoded labels.
* `Recipe.LocalRecipe`: hidden width, fields, maps and old outputs.
* `Recipe.Represents`: a recipe describes a prepared contraction at one position.

All interpreter functions are total list functions: `take`, `drop`, `getD`, `all`, `sum`,
`flatMap` and `count`. Selector and key words are numbered least significant bit first by
`BitString.lsbValue`, matching `BitString.equivFin` (`BitString.lsbValue_ofFn`).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- One bit read by the local check: a hidden bit, a received bit, or a constant. -/
inductive Src
  /-- Bit `i` of the guessed hidden word. -/
  | hid (i : ℕ)
  /-- Bit `i` of the received input. -/
  | recv (i : ℕ)
  /-- A fixed constant bit. -/
  | const (b : Bool)
  deriving DecidableEq, Repr

/-- The values available to a local check: the hidden word and the received bits. -/
abbrev Env := List Bool × List Bool

/-- Read one source. Bits beyond the end of a word read as `false`. -/
def Src.read (env : Env) : Src → Bool
  | .hid i => env.1.getD i false
  | .recv i => env.2.getD i false
  | .const b => b

/-- Read a list of sources in order. -/
def Src.readAll (env : Env) (s : List Src) : List Bool :=
  s.map (Src.read env)

@[simp] theorem Src.length_readAll (env : Env) (s : List Src) :
    (Src.readAll env s).length = s.length :=
  List.length_map ..

/-- One selector map.

Each incident supply field consists of `copies` selectors of `headerBits` bits followed by a
payload. The headers of all incident fields must agree with the one on field `anchor`. The
selector of copy `i` is read from that header and must be below `selectors`. Each check
`(row, payload)` requires `∑ i, row[selector i] = payload`. On incident field `e` the payload
slice of copy `i` has width `widths[e][selector i]` and starts after the earlier copies. The
key of copy `i` is the concatenation of its slices in incident order followed by the output
chunk `demand[i]`, and its label is `table[selector i][lsbValue key]`. -/
structure SelectorMap where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The incident header and payload fields, in incident order. -/
  supply : List (List Src)
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The output chunk of each copy, already padded. -/
  demand : List (List Src)
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)

namespace SelectorMap

variable (d : SelectorMap) (env : Env)

/-- The physical bits of each incident supply field. -/
def supplyBits : List (List Bool) :=
  d.supply.map (Src.readAll env)

/-- The number of header bits at the front of each supply field. -/
def headerLength : ℕ :=
  d.copies * d.headerBits

/-- The header read on the anchor field. -/
def anchorHeader : List Bool :=
  ((d.supplyBits env).getD d.anchor []).take d.headerLength

/-- The selector of each copy, read least significant bit first from the anchor header. -/
def selectorNumbers : List ℕ :=
  (List.range d.copies).map fun i =>
    BitString.lsbValue (((d.anchorHeader env).drop (i * d.headerBits)).take d.headerBits)

/-- The headers agree, every selector is admitted, and every announced payload total holds. -/
def admit : Bool :=
  (d.supplyBits env).all (fun bits => bits.take d.headerLength == d.anchorHeader env) &&
    (d.selectorNumbers env).all (· < d.selectors) &&
    d.checks.all fun check =>
      ((d.selectorNumbers env).map (check.1.getD · 0)).sum == check.2

/-- The payload slice of copy `i` on incident field `e`: its offset is the prefix sum of the
widths of the earlier copies. -/
def slice (e i : ℕ) : List Bool :=
  let row := d.widths.getD e []
  let offset := (((d.selectorNumbers env).take i).map (row.getD · 0)).sum
  (((d.supplyBits env).getD e []).drop (d.headerLength + offset)).take
    (row.getD ((d.selectorNumbers env).getD i 0) 0)

/-- The key of copy `i`: its slices in incident order followed by its output chunk. -/
def key (i : ℕ) : List Bool :=
  (List.range d.supply.length).flatMap (fun e => d.slice env e i) ++
    Src.readAll env (d.demand.getD i [])

/-- The scalar number of each copy, in copy order. Total, also on rejected inputs. -/
def labels : List ℕ :=
  (List.range d.copies).map fun i =>
    (d.table.getD ((d.selectorNumbers env).getD i 0) []).getD (BitString.lsbValue (d.key env i)) 0

@[simp] theorem length_selectorNumbers : (d.selectorNumbers env).length = d.copies := by
  simp [selectorNumbers]

@[simp] theorem length_labels : (d.labels env).length = d.copies := by
  simp [labels]

-- Two copies select widths one and two on the first field and zero on the second.
-- The two headers are read independently from the hidden and received bits.
private def twoCopies : SelectorMap where
  copies := 2
  headerBits := 1
  selectors := 2
  anchor := 0
  supply := [[.hid 0, .hid 1, .const true, .const false, .const true], [.recv 0, .recv 1]]
  widths := [[1, 2], [0, 0]]
  checks := [([1, 2], 3)]
  demand := [[], []]
  table := [[0, 7], [0, 0, 9]]

example :
    let x : Env := ([false, true], [false, true])
    twoCopies.admit x = true ∧ twoCopies.slice x 0 0 = [true] ∧
      twoCopies.slice x 0 1 = [false, true] ∧ twoCopies.labels x = [7, 9] := by
  decide

example : twoCopies.admit ([false, true], [true, false]) = false := by decide

example : { twoCopies with selectors := 1 }.admit ([false, true], [false, true]) = false := by
  decide

example : twoCopies.admit ([true, true], [true, true]) = false := by decide

end SelectorMap

/-- A local recipe: the hidden width, the prepared fields, the selector maps and the old
assignments handed to the owners of the preceding stage. -/
structure LocalRecipe where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The prepared fields, in address order. -/
  fields : List (List Src)
  /-- The selector maps. -/
  maps : List SelectorMap
  /-- The received bits of each owner of the preceding stage, in owner order. -/
  oldOut : List (List Src)

namespace LocalRecipe

variable (R : LocalRecipe) (env : Env)

/-- Every selector map admits. -/
def admit : Bool :=
  R.maps.all (·.admit env)

/-- The labels of all maps, map after map. -/
def labels : List ℕ :=
  R.maps.flatMap (·.labels env)

/-- The recipe of the contraction of depth zero with `fields` addresses at a position whose
received bits have `width` bits: no hidden bit, empty fields, no map, and one owner receiving
the received bits. -/
def identity (fields width : ℕ) : LocalRecipe where
  hidden := 0
  fields := List.replicate fields []
  maps := []
  oldOut := [(List.range width).map .recv]

@[simp] theorem length_identity_fields (fields width : ℕ) :
    (identity fields width).fields.length = fields :=
  List.length_replicate ..

@[simp] theorem length_identity_oldOut (fields width : ℕ) :
    (identity fields width).oldOut.length = 1 :=
  rfl

end LocalRecipe

/-- A recipe describes a prepared contraction at the terminal position `v`.

* `word` numbers the hidden choices by words of `R.hidden` bits.
* `field`: the prepared word at each address is read by the field of that address.
* `admit`: the recipe admits exactly when every local map selects its parameters.
* `count`: on admission, the label histogram is the dense claim in the scalar bank `bank`.
* `old`: the received bits of each owner of the preceding stage, on its old assignment, are
  read by its old output.

The received bits are `recOf bits` at this stage and `lowerRec u` at the owner `u`. -/
structure Represents {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {k : ℕ} {scalar : Fin k → K}
    (R : LocalRecipe) (eval : PreparedContraction N M place A) (v : W)
    (bank : eval.ScalarBank v scalar)
    (recOf : ((e : F) → BitString (M.width e)) → List Bool)
    (lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool)
    (order : A v ≃ Fin R.fields.length)
    (owners : {u : V // place u = v} ≃ Fin R.oldOut.length) where
  /-- The hidden choices are exactly the words of `R.hidden` bits. -/
  word : eval.Hidden v ≃ BitString R.hidden
  /-- The prepared word at each address is read by its field. -/
  field : ∀ z bits a, List.ofFn (eval.sourceWord v z bits a).2 =
    Src.readAll (List.ofFn (word z), recOf bits) R.fields[order a]
  /-- The recipe admits exactly when every local map selects its parameters. -/
  admit : ∀ z bits, R.admit (List.ofFn (word z), recOf bits) = true ↔
    ∀ m, (eval.selectParameters v z bits m).isSome
  /-- On admission, each scalar occurs among the labels as often as the dense claim says. -/
  count : ∀ z bits, R.admit (List.ofFn (word z), recOf bits) = true → ∀ j : Fin k,
    (R.labels (List.ofFn (word z), recOf bits)).count j.val = eval.claim v bank z bits j
  /-- Each owner's received bits on its old assignment are read by its old output. -/
  old : ∀ z bits u, lowerRec u (eval.oldAssignment v z bits u) =
    Src.readAll (List.ofFn (word z), recOf bits) R.oldOut[owners u]

/-- On a represented hidden choice, checking the histogram of a list of exponents
amounts to admission and equality with the prepared claim at every bank index. -/
theorem Represents.checks_iff {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {k : ℕ} {scalar : Fin k → K}
    {R : LocalRecipe} {eval : PreparedContraction N M place A} {v : W}
    {bank : eval.ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {order : A v ≃ Fin R.fields.length} {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (rep : Represents R eval v bank recOf lowerRec order owners)
    (z : eval.Hidden v) (bits : (e : F) → BitString (M.width e))
    (claim : List ℕ) (len : claim.length = k) :
    (R.admit (List.ofFn (rep.word z), recOf bits) &&
      (List.range claim.length).all (fun j =>
        (R.labels (List.ofFn (rep.word z), recOf bits)).count j == claim.getD j 0)) = true ↔
      (∀ m, (eval.selectParameters v z bits m).isSome) ∧
        ∀ j, eval.claim v bank z bits j = claim.getD j.val 0 := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, len, beq_iff_eq]
  constructor
  · rintro ⟨admit, counts⟩
    exact ⟨(rep.admit z bits).mp admit, fun j =>
      (rep.count z bits admit j).symm.trans (counts j.val j.isLt)⟩
  · rintro ⟨maps, claims⟩
    have admit := (rep.admit z bits).mpr maps
    exact ⟨admit, fun j hj => (rep.count z bits admit ⟨j, hj⟩).trans (claims ⟨j, hj⟩)⟩

section

variable {V E K : Type} [Finite V] [CommSemiring K] {src dst : E → V}
  {N : WidthNetwork src dst K} {k : ℕ} {scalar : Fin k → K}

/-- **The recipe of the identity contraction.** The single owner receives the received bits,
which have a fixed width. -/
def Represents.identity (A : V → Type) (v : V)
    (bank : (PreparedContraction.identity N A).ScalarBank v scalar)
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {fields width : ℕ} (hlen : ∀ bits, (recOf bits).length = width)
    (hrec : ∀ u bits, lowerRec u bits = recOf bits)
    (order : A v ≃ Fin (LocalRecipe.identity fields width).fields.length)
    (owners : {u : V // id u = v} ≃ Fin (LocalRecipe.identity fields width).oldOut.length) :
    Represents (LocalRecipe.identity fields width) (PreparedContraction.identity N A) v bank
      recOf lowerRec order owners where
  word := Equiv.ofUnique Unit (BitString 0)
  field z bits a := by
    have hget : (LocalRecipe.identity fields width).fields[order a] = [] := by
      simp [LocalRecipe.identity]
    rw [hget]
    rfl
  «admit» z bits := by
    simp only [LocalRecipe.admit, LocalRecipe.identity, List.all_nil, true_iff]
    intro m
    exact m.elim
  count z bits _ j := by
    simp only [LocalRecipe.labels, LocalRecipe.identity, List.flatMap_nil, List.count_nil,
      PreparedContraction.claim]
    have : IsEmpty ((PreparedContraction.identity N A).Map v) := inferInstanceAs (IsEmpty Empty)
    exact (Finset.sum_of_isEmpty _).symm
  old z bits u := by
    have hget : ∀ i : Fin (LocalRecipe.identity fields width).oldOut.length,
        (LocalRecipe.identity fields width).oldOut[i] = (List.range width).map .recv := by
      rintro ⟨i, hi⟩
      obtain rfl : i = 0 := by
        simp only [LocalRecipe.length_identity_oldOut] at hi
        omega
      rfl
    rw [hget (owners u)]
    rw [hrec]
    change recOf bits = Src.readAll _ _
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [Src.readAll, List.getElem_map, List.getElem_range, Src.read,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

end

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
