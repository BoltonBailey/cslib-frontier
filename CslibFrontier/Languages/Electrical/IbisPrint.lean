/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.IbisText
public import CslibFrontier.Languages.Electrical.NetlistPrint
import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Foundations.Data.List.Append

/-!
# Printing IBIS files, with a round-trip theorem

A printer `Cslib.Electrical.Ibis.print` for the data read by `Cslib.Electrical.Ibis.parse`, and
the theorem that the reader reads back what the printer writes, with no notes:
`parse (print F) = .ok ⟨F, []⟩` for every `F` in the printable form
(`Cslib.Electrical.Ibis.parse_print`). This is one direction only: it is not proved that every
file the reader returns is printable, so the theorem applies to a file once `isPrintable` is
checked (it is decidable). For such a file the reader drops out of the trusted base of a result
stated about its printed text: what remains is this printer, which writes one line per keyword
and per row.

**The text.** `print F` writes `[IBIS Ver]` with the version, then for each component the lines
`[Component] name`, `[Package]` with the rows `R_pkg`, `L_pkg`, `C_pkg`, and `[Pin] signal_name
model_name R_pin L_pin C_pin` with a row per pin; for each model the line `[Model] name`, the rows
`Model_type` and `C_comp`, then the keywords present among `[Voltage Range]`, `[Pulldown]`,
`[Pullup]`, `[GND Clamp]`, `[POWER Clamp]` and `[Ramp]`, in this order, and its waveforms; and
`[End]`. Rows are indented by a space, words are separated by single spaces, and values are
written by `Cslib.Electrical.Text.printValue` (an integer, then `e-k`), without scaling factors;
`NA` stands for a missing value. Ignored keywords are not printed; in particular the `[Copyright]`
text, which IBIS 8.0 §4 (p. 33) requires to be kept verbatim in derivative models, is not written,
so a printed file is not a derivative model in that sense.

**The printable form** (`Cslib.Electrical.Ibis.IbisFile.isPrintable`): the version is one of
`Cslib.Electrical.Ibis.versions`; names are words of printable ASCII characters other than `|`
(a component name: such words separated by single spaces); every value has a decimal expansion
(`Cslib.Electrical.Text.isDecimal`); and every waveform's fixture is as §6.1 requires
(`Cslib.Electrical.Ibis.fixtureOk`).

## Implementation notes

The printer (`print`) is structured in two stages: `toBlocks` translates an `IbisFile` into the
parser's intermediate `Block` representation, and `blockLines` renders each block as a keyword line
followed by space-indented rows. The round-trip proof (`parse_print`) inverts the parser pipeline
in reverse order:

1. **Values and rows**: decimal rationals (`isDecimal`), corners, table rows, and ramp slopes are
   read back by `value?`, `corners`, `tableRow`, and `slopeCorners`.
2. **Lexing and grouping**: the `Prop`-valued invariants `Good`, `LineOk`, `RowWordsOk`, and
   `BlockOk` track the word, line, row, and block conditions needed for `lines`, `lex`, and `group`
   to recover `toBlocks F`.
3. **Sections and file assembly**: `untilEnd`, `sectionize`, `readSection`, and `readBlocks`
   invert `toBlocks`, discharging keyword and subparameter lookups via finite `decide` checks.

## Main definitions

* `Cslib.Electrical.Ibis.print`, `Cslib.Electrical.Ibis.IbisFile.isPrintable`.

## Main statements

* `Cslib.Electrical.Ibis.parse_print`: the round trip.
-/

@[expose] public section

namespace Cslib.Electrical.Ibis

/-- The words of a component name. -/
def nameWords (n : List Char) : List (List Char) := Text.splitBy (· == ' ') n

end Cslib.Electrical.Ibis

end

/-! The printer's definitions are public but not exposed: only `print` and the printable form
are interfaces, so the helpers that only `print` uses are private. -/

public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (printValue isDecimal)

/-! ### The printer -/

/-- The text of an entry: `NA` or the value. -/
private def printCell : Option ℚ → List Char
  | none => "NA".toList
  | some q => printValue q

/-- The text of a ramp rate, `dv/dt`. -/
private def printSlope (s : Slope) : List Char := printValue s.dv ++ '/' :: printValue s.dt

/-- The text of a ramp rate or `NA`. -/
private def printSlopeCell : Option Slope → List Char
  | none => "NA".toList
  | some s => printSlope s

/-- The words `typ min max`. -/
private def cornersWords (c : Corners) : List (List Char) :=
  [printValue c.typ, printCell c.min, printCell c.max]

/-- The words of a table row. -/
private def rowWords (r : TableRow) : List (List Char) :=
  [printValue r.x, printCell r.typ, printCell r.min, printCell r.max]

/-- The words of ramp rates `typ min max`. -/
private def slopeWords (s : SlopeCorners) : List (List Char) :=
  [printSlope s.typ, printSlopeCell s.min, printSlopeCell s.max]

/-- The row named `n` with the words `f a`, if `a` is present. -/
private def optRow {α : Type} (n : String) (f : α → List (List Char)) :
    Option α → List (List (List Char))
  | none => []
  | some a => [n.toList :: f a]

/-- The rows of `[Ramp]`. -/
private def rampRows (r : Ramp) : List (List (List Char)) :=
  optRow "dV/dt_r" slopeWords r.rise ++ optRow "dV/dt_f" slopeWords r.fall ++
    optRow "R_load" (fun q => [printValue q]) r.rLoad

/-- The words of a fixture row. -/
private def fixtureWords (f : FixtureValue) : List (List Char) :=
  [f.param.name.toList, printValue f.value]

/-- The block of a waveform. -/
private def waveformBlock (w : Waveform) : Block :=
  ⟨if w.rising then .risingWaveform else .fallingWaveform, [],
    w.fixture.map fixtureWords ++ w.table.map rowWords⟩

/-- The block of a table. -/
private def tableBlock (k : Kw) (t : List TableRow) : Block := ⟨k, [], t.map rowWords⟩

/-- The first block of a model: `[Model] name` with the rows `Model_type` and `C_comp`. -/
private def modelHead (m : Model) : Block :=
  ⟨.model, [m.name], [["Model_type".toList, m.modelType.name.toList],
    "C_comp".toList :: cornersWords m.cComp]⟩

/-- The blocks of a model's keywords other than its waveforms. -/
private def modelTables (m : Model) : List Block :=
  (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)).toList ++
    (m.pulldown.map (tableBlock .pulldown)).toList ++ (m.pullup.map (tableBlock .pullup)).toList ++
    (m.gndClamp.map (tableBlock .gndClamp)).toList ++
    (m.powerClamp.map (tableBlock .powerClamp)).toList ++
    (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).toList

/-- The other blocks of a model. -/
private def modelSubs (m : Model) : List Block := modelTables m ++ m.waveforms.map waveformBlock

/-- The words of a pin row. -/
private def pinWords (p : Pin) : List (List Char) :=
  [p.name, p.signal, p.model] ++ match p.package with
    | none => []
    | some pp => [printCell pp.r, printCell pp.l, printCell pp.c]

/-- The columns of `[Pin]`, as printed. -/
private def pinHeader : List (List Char) :=
  ["signal_name".toList, "model_name".toList, "R_pin".toList, "L_pin".toList, "C_pin".toList]

/-- The first block of a component, `[Component] name`. -/
private def componentHead (c : Component) : Block := ⟨.component, nameWords c.name, []⟩

/-- The other blocks of a component: `[Package]` and `[Pin]`. -/
private def componentSubs (c : Component) : List Block :=
  [⟨.package, [], ["R_pkg".toList :: cornersWords c.package.r,
      "L_pkg".toList :: cornersWords c.package.l, "C_pkg".toList :: cornersWords c.package.c]⟩,
    ⟨.pin, pinHeader, c.pins.map pinWords⟩]

/-- The first block of a section. -/
private def sectionHead : Section → Block
  | .component c => componentHead c
  | .model m => modelHead m

/-- The other blocks of a section. -/
private def sectionSubs : Section → List Block
  | .component c => componentSubs c
  | .model m => modelSubs m

/-- The blocks of a section. -/
private def sectionBlocks (s : Section) : List Block := sectionHead s :: sectionSubs s

/-- The blocks of a file. -/
private def toBlocks (F : IbisFile) : List Block :=
  ⟨.ibisVer, [F.version], []⟩ :: (F.sections.flatMap sectionBlocks ++ [⟨.end_, [], []⟩])

/-- The lines of a block: the keyword with its arguments, then its rows, indented. -/
private def blockLines (b : Block) : List (List Char) :=
  ('[' :: b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args) ::
    b.rows.map fun r => ' ' :: [' '].intercalate r

/-- **The printer.** -/
def print (F : IbisFile) : String :=
  String.ofList (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n']))

end Cslib.Electrical.Ibis

end

@[expose] public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (printValue isDecimal)

/-! ### The printable form -/

/-- Whether a word is printed as itself: nonempty, of printable ASCII characters other than the
space and `|`. -/
def wordOk (w : List Char) : Bool :=
  !w.isEmpty && w.all fun c => isAsciiChar c && !Text.isBlank c && c != '\n' && c != '|'

/-- Whether an entry is printable. -/
def cellOk : Option ℚ → Bool
  | none => true
  | some q => isDecimal q

/-- Whether a quantity is printable. -/
def cornersOk (c : Corners) : Bool := isDecimal c.typ && cellOk c.min && cellOk c.max

/-- Whether a table row is printable. -/
def rowOk (r : TableRow) : Bool := isDecimal r.x && cellOk r.typ && cellOk r.min && cellOk r.max

/-- Whether a ramp rate is printable. -/
def slopeOk (s : Slope) : Bool := isDecimal s.dv && isDecimal s.dt

/-- Whether ramp rates are printable. -/
def slopeCornersOk (s : SlopeCorners) : Bool :=
  slopeOk s.typ && s.min.all slopeOk && s.max.all slopeOk

/-- Whether ramp data are printable. -/
def rampOk (r : Ramp) : Bool := r.rise.all slopeCornersOk && r.fall.all slopeCornersOk &&
  r.rLoad.all isDecimal

/-- Whether a waveform is printable. -/
def waveformOk (w : Waveform) : Bool :=
  fixtureOk w.fixture && w.fixture.all (isDecimal ·.value) && w.table.all rowOk

/-- Whether a model is printable. -/
def Model.isPrintable (m : Model) : Bool :=
  wordOk m.name && cornersOk m.cComp && m.voltageRange.all cornersOk &&
    m.pulldown.all (·.all rowOk) && m.pullup.all (·.all rowOk) &&
    m.gndClamp.all (·.all rowOk) && m.powerClamp.all (·.all rowOk) && m.ramp.all rampOk &&
    m.waveforms.all waveformOk

/-- Whether a pin is printable. -/
def pinOk (p : Pin) : Bool :=
  wordOk p.name && wordOk p.signal && wordOk p.model &&
    p.package.all fun pp => cellOk pp.r && cellOk pp.l && cellOk pp.c

/-- Whether a component is printable. -/
def Component.isPrintable (c : Component) : Bool :=
  (nameWords c.name).all wordOk && cornersOk c.package.r && cornersOk c.package.l &&
    cornersOk c.package.c && c.pins.all pinOk

/-- Whether a section is printable. -/
def Section.isPrintable : Section → Bool
  | .component c => c.isPrintable
  | .model m => m.isPrintable

/-- **The printable form**: see the module documentation. -/
def IbisFile.isPrintable (F : IbisFile) : Bool :=
  versions.contains F.version && F.sections.all Section.isPrintable

/-! ### Values are read back -/

section RoundTrip

open Cslib.Electrical.Text (IsWord words_line printValue_chars isWord_printValue lines_flatMap
  splitBy_eq_splitOnP isBlank words lines splitBy isNumChar)

/-- A character that is not a digit, `-` or `e` does not occur in a printed value. -/
private theorem not_mem_printValue {c : Char} (h : c.isDigit = false ∧ c ≠ '-' ∧ c ≠ 'e')
    (q : ℚ) : c ∉ printValue q := fun hc => by
  rcases printValue_chars c hc with h' | h' | h' <;> simp_all

/-- **Values are read back.** -/
theorem value?_printValue {q : ℚ} (hq : isDecimal q = true) : value? (printValue q) = some q := by
  have h : ∀ c ∈ printValue q, isNumChar c = true := fun c hc => by
    rcases printValue_chars c hc with h' | rfl | rfl <;> simp_all [isNumChar]
  simp [value?, List.takeWhile_eq_self_iff.2 h, List.dropWhile_eq_nil_iff.2 h,
    Text.value?_printValue hq, unitScale?]

private theorem val_printValue {q : ℚ} (hq : isDecimal q = true) : val (printValue q) = .ok q := by
  simp [val, value?_printValue hq]

private theorem isNA_of {w : List Char} (hN : 'N' ∉ w) (hn : 'n' ∉ w) : isNA w = false := by
  simp only [isNA, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> first | exact hN (by decide) | exact hn (by decide)

private theorem cell_printCell {o : Option ℚ} (h : cellOk o = true) :
    cell (printCell o) = .ok o := by
  cases o with
  | none => rfl
  | some q =>
    simp [cell, printCell, isNA_of (not_mem_printValue (by decide) q)
      (not_mem_printValue (by decide) q), val_printValue h]

private theorem not_mem_printSlope {c : Char} (h : c.isDigit = false ∧ c ≠ '-' ∧ c ≠ 'e')
    (h' : c ≠ '/') (s : Slope) : c ∉ printSlope s := by
  simp [printSlope, not_mem_printValue h, h']

private theorem slope_printSlope {s : Slope} (h : slopeOk s = true) :
    slope (printSlope s) = .ok s := by
  simp only [slopeOk, Bool.and_eq_true] at h
  have hsep (q) : ∀ x ∈ printValue q, (x == '/') = false := fun x hx =>
    beq_eq_false_iff_ne.2 fun h' => not_mem_printValue (c := '/') (by decide) q (h' ▸ hx)
  have hs : splitBy (· == '/') (printSlope s) = [printValue s.dv, printValue s.dt] := by
    rw [splitBy_eq_splitOnP, printSlope,
      List.splitOnP_append_cons_of_forall_mem (hsep s.dv) _ (by decide)]
    simpa using List.splitOnP_eq_singleton (hsep s.dt)
  simp [slope, hs, val_printValue h.1, val_printValue h.2]

private theorem slopeCell_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    slopeCell (printSlopeCell o) = .ok o := by
  cases o with
  | none => rfl
  | some s =>
    simp [slopeCell, printSlopeCell, isNA_of (not_mem_printSlope (by decide) (by decide) s)
      (not_mem_printSlope (by decide) (by decide) s), slope_printSlope h]

private theorem corners_cornersWords {c : Corners} (h : cornersOk c = true) :
    corners (cornersWords c) = .ok c := by
  simp only [cornersOk, Bool.and_eq_true] at h
  simp [corners, cornersWords, val_printValue h.1.1, cell_printCell h.1.2, cell_printCell h.2]

private theorem tableRow_rowWords {r : TableRow} (h : rowOk r = true) :
    tableRow (rowWords r) = .ok r := by
  simp only [rowOk, Bool.and_eq_true] at h
  simp [tableRow, rowWords, val_printValue h.1.1.1, cell_printCell h.1.1.2,
    cell_printCell h.1.2, cell_printCell h.2]

private theorem slopeCorners_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    slopeCorners (slopeWords s) = .ok s := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  simp [slopeCorners, slopeWords, slope_printSlope h.1.1, slopeCell_printSlopeCell h.1.2,
    slopeCell_printSlopeCell h.2]

private theorem dropEq_cons {w : List Char} (h : w ≠ ['=']) (ws : List (List Char)) :
    dropEq (w :: ws) = w :: ws := by
  simp [dropEq, h]

private theorem printValue_ne_eq (q : ℚ) : printValue q ≠ ['='] := fun h =>
  not_mem_printValue (c := '=') (by decide) q (h ▸ List.mem_singleton_self _)

private theorem printSlope_ne_eq (s : Slope) : printSlope s ≠ ['='] := fun h =>
  not_mem_printSlope (c := '=') (by decide) (by decide) s (h ▸ List.mem_singleton_self _)

/-! ### Lines and words -/

/-- A word that the printer writes and the reader reads back. -/
private structure Good (w : List Char) : Prop where
  /-- The word is non-empty. -/
  ne_nil : w ≠ []
  /-- Every character is valid IBIS ASCII, non-blank, and not `\n` or `|`. -/
  chars : ∀ c ∈ w, isAsciiChar c = true ∧ isBlank c = false ∧ c ≠ '\n' ∧ c ≠ '|'

private theorem good_of_wordOk {w : List Char} (h : wordOk w = true) : Good w := by
  simp only [wordOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, bne_iff_ne, ne_eq, and_assoc] at h
  exact ⟨h.1, h.2⟩

private theorem digit_ascii {c : Char} (h : c.isDigit = true) :
    isAsciiChar c = true ∧ isBlank c = false ∧ c ≠ '\n' ∧ c ≠ '|' := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlo, hhi⟩ : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := h
  have hne (d : Char) (hd : d.val.toNat < 48 ∨ 57 < d.val.toNat) : c ≠ d := by
    rintro rfl
    omega
  simp [isAsciiChar, isBlank, show ' ' ≤ c from show 32 ≤ c.val.toNat by omega,
    show c ≤ '~' from show c.val.toNat ≤ 126 by omega,
    hne ' ' (by decide), hne '\t' (by decide), hne '\r' (by decide),
    hne '\n' (by decide), hne '|' (by decide)]

private theorem good_printValue {q : ℚ} (hq : isDecimal q = true) : Good (printValue q) :=
  ⟨(isWord_printValue hq).1, fun c hc => by
    rcases printValue_chars c hc with h | rfl | rfl
    · exact digit_ascii h
    · decide
    · decide⟩

private theorem good_printCell {o : Option ℚ} (h : cellOk o = true) : Good (printCell o) := by
  cases o with
  | none => exact good_of_wordOk (by decide)
  | some q => exact good_printValue h

private theorem good_printSlope {s : Slope} (h : slopeOk s = true) : Good (printSlope s) := by
  simp only [slopeOk, Bool.and_eq_true] at h
  refine ⟨by simp [printSlope], fun c hc => ?_⟩
  simp only [printSlope, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact (good_printValue h.1).chars c hc
  · decide
  · exact (good_printValue h.2).chars c hc

private theorem good_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    Good (printSlopeCell o) := by
  cases o with
  | none => exact good_of_wordOk (by decide)
  | some s => exact good_printSlope h

/-- A line the printer writes: ASCII, without `|` and line breaks. -/
private structure LineOk (l : List Char) : Prop where
  /-- Every character on the line is valid IBIS ASCII. -/
  ascii : ∀ c ∈ l, isAsciiChar c = true
  /-- No line feed appears inside the line. -/
  ne_newline : ∀ c ∈ l, c ≠ '\n'
  /-- No `|` comment delimiter appears on the line. -/
  ne_bar : ∀ c ∈ l, c ≠ '|'

private theorem LineOk.of_forall {l : List Char}
    (h : ∀ c ∈ l, isAsciiChar c = true ∧ c ≠ '\n' ∧ c ≠ '|') : LineOk l :=
  ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2.1, fun c hc => (h c hc).2.2⟩

private theorem lineOk_intercalate {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    LineOk (' ' :: [' '].intercalate ws) :=
  LineOk.of_forall fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    rcases Cslib.ForMathlib.List.mem_intercalate_singleton hc with rfl | ⟨w, hw, hcw⟩
    · decide
    · obtain ⟨ha, -, hnl, hbar⟩ := (h w hw).chars c hcw
      exact ⟨ha, hnl, hbar⟩

/-- The words of a printed row or argument list. -/
private theorem words_blank_line {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    words (' ' :: [' '].intercalate ws) = ws := by
  have : words (' ' :: [' '].intercalate ws) = words ([' '].intercalate ws) := by
    simp [words, splitBy, isBlank]
  rw [this, words_line fun w hw =>
    ⟨(h w hw).ne_nil, fun c hc => ⟨((h w hw).chars c hc).2.1, ((h w hw).chars c hc).2.2.1⟩⟩]

private theorem kw_name_ok (k : Kw) :
    (k.name.toList.all fun c => isAsciiChar c && c != '\n' && c != '|' && c != ']') = true ∧
      (normKw k.name.toList == "comment char".toList) = false ∧
      Kw.ofName? k.name.toList = some k := by
  cases k <;> decide

private theorem kw_char (k : Kw) {c : Char} (hc : c ∈ k.name.toList) :
    isAsciiChar c = true ∧ c ≠ '\n' ∧ c ≠ '|' ∧ c ≠ ']' := by
  simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] using
    List.all_eq_true.1 (kw_name_ok k).1 c hc

/-- A non-empty row whose words are all printable. -/
private structure RowWordsOk (r : List (List Char)) : Prop where
  /-- The row has at least one word. -/
  ne_nil : r ≠ []
  /-- Every word in the row is printable. -/
  word_ok : ∀ w ∈ r, Good w

/-- A block whose lines the reader reads back. -/
private structure BlockOk (b : Block) : Prop where
  /-- Every argument word on the keyword line is printable. -/
  args_ok : ∀ a ∈ b.args, Good a
  /-- Every body row is non-empty and made of printable words. -/
  rows_ok : ∀ r ∈ b.rows, RowWordsOk r

private theorem lineOk_blockLines {b : Block} (hb : BlockOk b) :
    ∀ l ∈ blockLines b, LineOk l := by
  simp only [blockLines, List.mem_cons, List.mem_map]
  rintro l (rfl | ⟨r, hr, rfl⟩)
  · have hargs := lineOk_intercalate hb.args_ok
    refine LineOk.of_forall fun c hc => ?_
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | rfl | hc
    · decide
    · exact ⟨(kw_char b.kw hc).1, (kw_char b.kw hc).2.1, (kw_char b.kw hc).2.2.1⟩
    · decide
    · exact ⟨hargs.ascii c (List.mem_cons.2 hc), hargs.ne_newline c (List.mem_cons.2 hc),
        hargs.ne_bar c (List.mem_cons.2 hc)⟩
  · exact lineOk_intercalate (hb.rows_ok r hr).word_ok

private theorem stripComment_of {l : List Char} (h : LineOk l) : stripComment '|' l = l :=
  List.takeWhile_eq_self_iff.2 fun c hc => bne_iff_ne.2 (h.ne_bar c hc)

private theorem bracket?_kwLine (k : Kw) (r : List Char) :
    bracket? ('[' :: (k.name.toList ++ ']' :: r)) = some (k.name.toList, r) := by
  have hp : ∀ c ∈ k.name.toList, (c != ']') = true := fun c hc =>
    bne_iff_ne.2 (kw_char k hc).2.2.2
  simp [bracket?, List.dropWhile_append_of_pos hp, List.takeWhile_append_of_pos hp]

/-- The items of a block. -/
private def blockItems (b : Block) : List Item := .kw b.kw b.args :: b.rows.map .row

private theorem lex_rows (seen ended : Bool) (rest : List (List Char)) :
    ∀ {rows : List (List (List Char))}, (∀ r ∈ rows, RowWordsOk r) →
      lex '|' seen ended ((rows.map fun r => ' ' :: [' '].intercalate r) ++ rest) =
        (lex '|' seen ended rest >>= fun is => .ok (rows.map .row ++ is))
  | [], _ => by simp
  | r :: rows, h => by
    have hr := h r List.mem_cons_self
    obtain ⟨w, r', rfl⟩ := List.exists_cons_of_ne_nil hr.ne_nil
    simp only [List.map_cons, List.cons_append, lex, bracket?,
      stripComment_of (lineOk_intercalate hr.word_ok), words_blank_line hr.word_ok, List.head?_cons,
      lex_rows seen ended rest fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]
    cases lex '|' seen ended rest <;> rfl

private theorem lex_blocks : ∀ {bs : List Block}, (∀ b ∈ bs, BlockOk b) → ∀ seen ended : Bool,
    lex '|' seen ended (bs.flatMap blockLines ++ [[]]) = .ok (bs.flatMap blockItems)
  | [], _, _, _ => rfl
  | b :: bs, h, seen, ended => by
    have hb := h b List.mem_cons_self
    have hl : LineOk ('[' :: (b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args)) := by
      simpa only [List.cons_append] using lineOk_blockLines hb _ List.mem_cons_self
    simp only [List.flatMap_cons, blockLines, List.cons_append, List.append_assoc, lex,
      stripComment_of hl, bracket?_kwLine, (kw_name_ok b.kw).2.1, (kw_name_ok b.kw).2.2, kwOf,
      lex_rows true _ _ hb.rows_ok,
      lex_blocks (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) true _,
      Bool.false_eq_true, ↓reduceIte, blockItems]
    simp [words_blank_line hb.args_ok]

private theorem group_rows (is : List Item) :
    ∀ rows : List (List (List Char)),
      group (rows.map .row ++ is) = (rows ++ (group is).1, (group is).2)
  | [] => rfl
  | r :: rows => by
    simp only [List.map_cons, List.cons_append, group, group_rows is rows]

private theorem group_blocks : ∀ bs : List Block, group (bs.flatMap blockItems) = ([], bs)
  | [] => rfl
  | ⟨k, a, rows⟩ :: bs => by
    simp only [List.flatMap_cons, blockItems, List.cons_append, group, group_rows,
      group_blocks bs, List.append_nil]

/-! ### Blocks -/

private theorem untilEnd_append : ∀ {bs : List Block}, (∀ b ∈ bs, b.kw ≠ .end_) →
    untilEnd (bs ++ [⟨.end_, [], []⟩]) = .ok bs
  | [], _ => rfl
  | b :: bs, h => by
    simp [untilEnd, beq_eq_false_iff_ne.2 (h b List.mem_cons_self),
      untilEnd_append fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]

private theorem sectionize_subs (rest : List Block) :
    ∀ {subs : List Block}, (∀ b ∈ subs, b.kw.opens = false) →
      sectionize (subs ++ rest) = (subs ++ (sectionize rest).1, (sectionize rest).2)
  | [], _ => rfl
  | b :: subs, h => by
    simp [sectionize, sectionize_subs rest fun b' hb' => h b' (List.mem_cons_of_mem _ hb'),
      h b List.mem_cons_self]

private theorem modelSubs_kw {m : Model} {b : Block} (hb : b ∈ modelSubs m) :
    b.kw.isModelData = true := by
  simp only [modelSubs, modelTables, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff, List.mem_map] at hb
  rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨w, -, rfl⟩ <;> try rfl
  cases h : w.rising <;> simp [waveformBlock, h, Kw.isModelData]

private theorem sectionSubs_kw (s : Section) :
    ∀ b ∈ sectionSubs s, b.kw.opens = false ∧ b.kw ≠ .end_ ∧ b.kw ≠ .ibisVer := by
  cases s with
  | component c =>
    simp only [sectionSubs, componentSubs, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl) <;> simp [Kw.opens]
  | model m =>
    intro b hb
    have h := modelSubs_kw hb
    cases hkw : b.kw <;> simp_all [Kw.isModelData, Kw.opens]

private theorem sectionize_sections : ∀ ss : List Section,
    sectionize (ss.flatMap sectionBlocks) = ([], ss.map fun s => (sectionHead s, sectionSubs s))
  | [] => rfl
  | s :: ss => by
    have ho : (sectionHead s).kw.opens = true := by cases s <;> rfl
    simp [sectionBlocks, sectionize,
      sectionize_subs (ss.flatMap sectionBlocks) fun b hb => (sectionSubs_kw s b hb).1,
      sectionize_sections ss, ho]

/-! ### Components -/

private theorem dropEq_cornersWords (c : Corners) : dropEq (cornersWords c) = cornersWords c :=
  dropEq_cons (printValue_ne_eq _) _

private theorem package_print {p : Package}
    (hr : cornersOk p.r = true) (hl : cornersOk p.l = true) (hc : cornersOk p.c = true) :
    package ⟨.package, [], ["R_pkg".toList :: cornersWords p.r,
      "L_pkg".toList :: cornersWords p.l, "C_pkg".toList :: cornersWords p.c]⟩ = .ok p := by
  simp +decide [package, noArgs, rowNotes, rowNote, needRow, rowArgs, dropEq_cornersWords,
    corners_cornersWords hr, corners_cornersWords hl, corners_cornersWords hc]

private theorem pinRow_pinWords {p : Pin} (h : pinOk p = true) :
    pinRow ["R_pin".toList, "L_pin".toList, "C_pin".toList] (pinWords p) = .ok p := by
  rcases p with ⟨n, s, m, _ | ⟨r, l, c⟩⟩
  · rfl
  · simp only [pinOk, Bool.and_eq_true, Option.all_some] at h
    simp +decide [pinRow, pinWords, pinPackage, cell_printCell h.2.1.1, cell_printCell h.2.1.2,
      cell_printCell h.2.2]

private theorem pins_print {ps : List Pin} (h : ∀ p ∈ ps, pinOk p = true) :
    pins ⟨.pin, pinHeader, ps.map pinWords⟩ = .ok ps := by
  simpa +decide [pins, pinHeader] using
    Except.mapM_eq_ok_map (g := id)
      (f := pinRow ["R_pin".toList, "L_pin".toList, "C_pin".toList] ∘ pinWords)
      fun p hp => pinRow_pinWords (h p hp)

private theorem intercalate_nameWords (n : List Char) : [' '].intercalate (nameWords n) = n := by
  rw [nameWords, splitBy_eq_splitOnP, ← List.splitOn_eq_splitOnP]
  exact List.intercalate_splitOn ' '

private theorem readSection_component {c : Component} (h : c.isPrintable = true) :
    readSection (componentHead c, componentSubs c) = .ok (.component c, []) := by
  simp only [Component.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  have hne : (nameWords c.name).isEmpty = false := by
    simp [nameWords, splitBy_eq_splitOnP, List.splitOnP_ne_nil]
  have hpk := package_print h.1.1.1.2 h.1.1.2 h.1.2
  simp only [String.reduceToList] at hpk
  simp +decide [readSection, componentHead, componentSubs, readComponent, hne,
    checkBlocks, rowNotes, once, hpk, pins_print h.2, intercalate_nameWords, blockNotes]

/-! ### Models -/

private theorem modelType_ok (t : ModelType) :
    t.name.toList ≠ ['='] ∧ ModelType.ofName? t.name.toList = some t ∧ wordOk t.name.toList := by
  cases t <;> decide

private theorem fixtureParam_ok (p : FixtureParam) :
    FixtureParam.ofName? p.name.toList = some p ∧ '_' ∈ p.name.toList ∧
      wordOk p.name.toList := by
  cases p <;> decide

private theorem ofName?_printValue (q : ℚ) : FixtureParam.ofName? (printValue q) = none :=
  List.find?_eq_none.2 fun p _ hp =>
    not_mem_printValue (c := '_') (by decide) q (beq_iff_eq.1 hp ▸ (fixtureParam_ok p).2.1)

private theorem table_print {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    table (tableBlock k t) = .ok t := by
  simpa [table, tableBlock, noArgs] using
    Except.mapM_eq_ok_map (g := id) (f := tableRow ∘ rowWords)
      fun r hr => tableRow_rowWords (List.all_eq_true.1 h r hr)

private theorem ramp_print {r : Ramp} (h : rampOk r = true) :
    ramp ⟨.ramp, [], rampRows r⟩ = .ok r := by
  have hds (s : SlopeCorners) : dropEq (slopeWords s) = slopeWords s :=
    dropEq_cons (printSlope_ne_eq _) _
  rcases r with ⟨_ | a, _ | b, _ | c⟩ <;>
    simp only [rampOk, Bool.and_eq_true, Option.all_some, Option.all_none, Bool.true_and,
      Bool.and_true] at h <;>
    simp +decide [ramp, noArgs, rampRows, optRow, rowNotes, rowNote, rowArgs,
      dropEq_cons (printValue_ne_eq _), single, *, slopeCorners_slopeWords, val_printValue]

private theorem waveformOf_print {w : Waveform} (h : waveformOk w = true) :
    waveformOf (waveformBlock w) = .ok (some w) := by
  rcases w with ⟨rising, fs, tb⟩
  simp only [waveformOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hf, hv⟩, ht⟩ := h
  have h₁ : ∀ r ∈ fs.map fixtureWords, isFixtureRow r = true := by
    simp [isFixtureRow, fixtureWords, (fixtureParam_ok _).1]
  have hsplit : (fs.map fixtureWords ++ tb.map rowWords).takeWhile isFixtureRow =
        fs.map fixtureWords ∧
      (fs.map fixtureWords ++ tb.map rowWords).dropWhile isFixtureRow = tb.map rowWords := by
    cases tb <;> simp [List.takeWhile_append_of_pos h₁, List.dropWhile_append_of_pos h₁,
      List.takeWhile_eq_self_iff.2 h₁, List.dropWhile_eq_nil_iff.2 h₁,
      isFixtureRow, rowWords, ofName?_printValue]
  have hfm : (fs.map fixtureWords).mapM fixtureRow = .ok fs := by
    simpa [List.mapM_map] using Except.mapM_eq_ok_map (g := id) fun f hf' => by
      simp [fixtureRow, fixtureWords, (fixtureParam_ok _).1,
        dropEq_cons (printValue_ne_eq _), single, val_printValue (hv f hf')]
  have htm : (tb.map rowWords).mapM tableRow = .ok tb := by
    simpa [List.mapM_map, Function.comp_def] using
      Except.mapM_eq_ok_map (g := id) fun r hr => tableRow_rowWords (ht r hr)
  cases rising <;>
    simp [waveformOf, waveformBlock, waveform, noArgs, hsplit.1, hsplit.2, hfm, htm, hf]

private theorem modelSubs_filter (m : Model) {k : Kw}
    (hk : k ≠ .risingWaveform ∧ k ≠ .fallingWaveform) :
    (m.waveforms.map waveformBlock).filter (·.kw == k) = [] := by
  rw [List.filter_eq_nil_iff]
  rintro b hb
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hb
  cases hw : w.rising <;> simp [waveformBlock, hw, Ne.symm hk.1, Ne.symm hk.2]

private theorem once_of_filter {k : Kw} {bs : List Block} {o : Option Block}
    (h : bs.filter (·.kw == k) = o.toList) : once k bs = .ok o := by
  cases o <;> simp [once, h]

private theorem waveforms_print {m : Model} (h : m.waveforms.all waveformOk = true) :
    (modelSubs m).mapM waveformOf =
      .ok ((modelTables m).map (fun _ => none) ++ m.waveforms.map some) := by
  have h₁ : (modelTables m).mapM waveformOf = .ok ((modelTables m).map fun _ => none) :=
    Except.mapM_eq_ok_map fun b hb => by
      simp only [modelTables, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hb
      rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
        ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> rfl
  have h₂ : (m.waveforms.map waveformBlock).mapM waveformOf = .ok (m.waveforms.map some) := by
    simpa [List.mapM_map, Function.comp_def] using Except.mapM_eq_ok_map fun w hw =>
      waveformOf_print (List.all_eq_true.1 h w hw)
  simp [modelSubs, List.mapM_append, h₁, h₂]

private theorem filter_seg {α : Type} (k' : Kw) (a : α → List (List Char))
    (r : α → List (List (List Char))) (k : Kw) (o : Option α) :
    (o.map fun x => (⟨k', a x, r x⟩ : Block)).toList.filter (·.kw == k) =
      if k' = k then (o.map fun x => (⟨k', a x, r x⟩ : Block)).toList else [] := by
  cases o with
  | none => simp
  | some x => by_cases hk : k' = k <;> simp [hk]

private theorem readSection_model {m : Model} (h : m.isPrintable = true) :
    readSection (modelHead m, modelSubs m) = .ok (.model m, []) := by
  simp only [Model.isPrintable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
  have hchk : checkBlocks (modelSubs m) (fun k => k.isModelData || k.isModelNote || k.isText)
      "in a [Model]" = .ok () := by
    rw [checkBlocks, List.find?_eq_none.2 fun b hb => by simp [modelSubs_kw hb]]
  have hnotes : blockNotes (modelSubs m) (fun k => k.isModelNote || k.isText) = [] :=
    List.map_eq_nil_iff.2 <| List.filter_eq_nil_iff.2 fun b hb => by
      have hk := modelSubs_kw hb
      cases hkw : b.kw <;> simp_all [Kw.isModelData, Kw.isModelNote, Kw.isText]
  obtain ⟨hvr', hpd', hpu', hgc', hpc', hrp'⟩ : once .voltageRange (modelSubs m) =
        .ok (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)) ∧
      once .pulldown (modelSubs m) = .ok (m.pulldown.map (tableBlock .pulldown)) ∧
      once .pullup (modelSubs m) = .ok (m.pullup.map (tableBlock .pullup)) ∧
      once .gndClamp (modelSubs m) = .ok (m.gndClamp.map (tableBlock .gndClamp)) ∧
      once .powerClamp (modelSubs m) = .ok (m.powerClamp.map (tableBlock .powerClamp)) ∧
      once .ramp (modelSubs m) = .ok (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact once_of_filter (by
        simp [modelSubs, modelTables,
          show ∀ k, tableBlock k = fun t => ⟨k, [], t.map rowWords⟩ from fun _ => rfl,
          filter_seg, modelSubs_filter])
  have optMapM {α : Type} {p : α → Bool} {f : α → Block} {g : Block → Except String α}
      {o : Option α} (ho : o.all p = true) (hg : ∀ x, p x = true → g (f x) = .ok x) :
      (o.map f).mapM g = .ok o := by
    cases o <;> simp_all
  simp +decide [readSection, modelHead, readModel, hchk, rowNotes, rowNote, needRow, rowArgs,
    hvr', hpd', hpu', hgc', hpc', hrp',
    optMapM (f := fun c => ⟨.voltageRange, cornersWords c, []⟩) (g := voltageRange) hvr
      fun c hc => by simp [voltageRange, corners_cornersWords hc],
    optMapM hpd fun _ => table_print, optMapM hpu fun _ => table_print,
    optMapM hgc fun _ => table_print, optMapM hpc fun _ => table_print,
    optMapM hrp fun _ => ramp_print,
    waveforms_print hwf, hnotes, dropEq_cornersWords, corners_cornersWords hc,
    dropEq_cons (modelType_ok m.modelType).1, (modelType_ok m.modelType).2.1,
    modelIgnoredRows, List.reduceOption]

/-! ### The round trip -/

private theorem good_cornersWords {c : Corners} (h : cornersOk c = true) :
    ∀ w ∈ cornersWords c, Good w := by
  simp only [cornersOk, Bool.and_eq_true] at h
  simpa [cornersWords] using ⟨good_printValue h.1.1, good_printCell h.1.2, good_printCell h.2⟩

private theorem good_rowWords {r : TableRow} (h : rowOk r = true) : ∀ w ∈ rowWords r, Good w := by
  simp only [rowOk, Bool.and_eq_true] at h
  simpa [rowWords] using
    ⟨good_printValue h.1.1.1, good_printCell h.1.1.2, good_printCell h.1.2, good_printCell h.2⟩

private theorem good_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    ∀ w ∈ slopeWords s, Good w := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  simpa [slopeWords] using
    ⟨good_printSlope h.1.1, good_printSlopeCell h.1.2, good_printSlopeCell h.2⟩

private theorem rowWordsOk_cons {w : List Char} (hw : wordOk w = true) {ws : List (List Char)}
    (h : ∀ v ∈ ws, Good v) : RowWordsOk (w :: ws) :=
  ⟨List.cons_ne_nil _ _, List.forall_mem_cons.2 ⟨good_of_wordOk hw, h⟩⟩

private theorem rowWordsOk_optRow {α : Type} {n : String} {p : α → Bool}
    (hn : wordOk n.toList = true) {f : α → List (List Char)} {o : Option α} (ho : o.all p = true)
    (hf : ∀ a, p a = true → ∀ w ∈ f a, Good w) {row : List (List Char)} (h : row ∈ optRow n f o) :
    RowWordsOk row := by
  cases o with
  | none => simp [optRow] at h
  | some a => exact List.mem_singleton.1 h ▸ rowWordsOk_cons hn (hf a ho)

private theorem blockOk_table {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    BlockOk (tableBlock k t) :=
  ⟨by simp [tableBlock], fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact ⟨by simp [rowWords], good_rowWords (List.all_eq_true.1 h x hx)⟩⟩

private theorem blockOk_componentBlocks {c : Component}
    (h : (Section.component c).isPrintable = true) :
    ∀ b ∈ sectionBlocks (.component c), BlockOk b := by
  simp only [Section.isPrintable, Component.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hr⟩, hl⟩, hc⟩, hp⟩ := h
  simpa [sectionBlocks, sectionHead, sectionSubs, componentHead, componentSubs] using
    ⟨⟨fun a ha => good_of_wordOk (hn a ha), by simp⟩,
      ⟨by simp, by simpa using ⟨rowWordsOk_cons (by decide) (good_cornersWords hr),
        rowWordsOk_cons (by decide) (good_cornersWords hl),
        rowWordsOk_cons (by decide) (good_cornersWords hc)⟩⟩,
      ⟨fun a ha => good_of_wordOk (List.all_eq_true.1 (by decide : pinHeader.all wordOk) a ha),
        fun r hr => by
          obtain ⟨⟨pn, ps, pm, pkg⟩, hp', rfl⟩ := List.mem_map.1 hr
          have hpi := hp _ hp'
          simp only [pinOk, Bool.and_eq_true] at hpi
          refine ⟨by simp [pinWords], ?_⟩
          cases pkg with
          | none =>
            simpa [pinWords] using
              ⟨good_of_wordOk hpi.1.1.1, good_of_wordOk hpi.1.1.2, good_of_wordOk hpi.1.2⟩
          | some pp =>
            simp only [Option.all_some, Bool.and_eq_true] at hpi
            simpa [pinWords] using ⟨good_of_wordOk hpi.1.1.1, good_of_wordOk hpi.1.1.2,
              good_of_wordOk hpi.1.2, good_printCell hpi.2.1.1, good_printCell hpi.2.1.2,
              good_printCell hpi.2.2⟩⟩⟩

private theorem blockOk_modelBlocks {m : Model} (h : (Section.model m).isPrintable = true) :
    ∀ b ∈ sectionBlocks (.model m), BlockOk b := by
  simp only [Section.isPrintable, Model.isPrintable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
  intro b hb
  simp only [sectionBlocks, sectionHead, sectionSubs, List.mem_cons, modelSubs, modelTables,
    List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map] at hb
  rcases hb with rfl | (((((⟨c, hc', rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
    ⟨t, ht, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨w, hw, rfl⟩
  · exact ⟨List.forall_mem_singleton.2 (good_of_wordOk hn), by
      simpa [modelHead] using ⟨rowWordsOk_cons (by decide)
          (List.forall_mem_singleton.2 (good_of_wordOk (modelType_ok m.modelType).2.2)),
        rowWordsOk_cons (by decide) (good_cornersWords hc)⟩⟩
  · exact ⟨good_cornersWords (by simpa [hc'] using hvr), by simp⟩
  · exact blockOk_table (by simpa [ht] using hpd)
  · exact blockOk_table (by simpa [ht] using hpu)
  · exact blockOk_table (by simpa [ht] using hgc)
  · exact blockOk_table (by simpa [ht] using hpc)
  · have hr' : rampOk r = true := by simpa [hr] using hrp
    simp only [rampOk, Bool.and_eq_true] at hr'
    refine ⟨by simp, fun row hrow => ?_⟩
    simp only [rampRows, List.mem_append] at hrow
    rcases hrow with (hrow | hrow) | hrow
    · exact rowWordsOk_optRow (by decide) hr'.1.1 (fun _ => good_slopeWords) hrow
    · exact rowWordsOk_optRow (by decide) hr'.1.2 (fun _ => good_slopeWords) hrow
    · exact rowWordsOk_optRow (by decide) hr'.2
        (fun _ hq => List.forall_mem_singleton.2 (good_printValue hq)) hrow
  · have hw' := List.all_eq_true.1 hwf w hw
    simp only [waveformOk, Bool.and_eq_true, List.all_eq_true] at hw'
    refine ⟨by simp [waveformBlock], fun row hrow => ?_⟩
    simp only [waveformBlock, List.mem_append, List.mem_map] at hrow
    rcases hrow with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨by simp [fixtureWords], by
        simpa [fixtureWords] using
          ⟨good_of_wordOk (fixtureParam_ok f.param).2.2, good_printValue (hw'.1.2 f hf)⟩⟩
    · exact ⟨by simp [rowWords], good_rowWords (hw'.2 x hx)⟩

private theorem blockOk_toBlocks {F : IbisFile} (h : F.isPrintable = true) :
    ∀ b ∈ toBlocks F, BlockOk b := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  simpa [toBlocks, or_imp, forall_and] using
    ⟨⟨List.forall_mem_singleton.2 (good_of_wordOk
        (List.all_eq_true.1 (by decide : versions.all wordOk) _ (List.contains_iff_mem.1 h.1))),
      by simp⟩,
      fun b s hs hb => by
        cases s with
        | component c => exact blockOk_componentBlocks (h.2 _ hs) b hb
        | model m => exact blockOk_modelBlocks (h.2 _ hs) b hb,
      ⟨by simp, by simp⟩⟩

private theorem readBlocks_toBlocks {F : IbisFile} (h : F.isPrintable = true) :
    readBlocks (toBlocks F) = .ok ⟨F, []⟩ := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  have hend : ∀ b ∈ F.sections.flatMap sectionBlocks, b.kw ≠ .end_ := by
    simp only [List.mem_flatMap, sectionBlocks, List.mem_cons]
    rintro b ⟨s, -, rfl | hb⟩
    · cases s <;> simp [sectionHead, componentHead, modelHead]
    · exact (sectionSubs_kw s b hb).2.1
  have hsec : (F.sections.map fun s => (sectionHead s, sectionSubs s)).mapM readSection =
      .ok (F.sections.map fun s => ((s, []) : Section × List String)) := by
    simpa [List.mapM_map, Function.comp_def] using Except.mapM_eq_ok_map fun s hs => by
      cases s with
      | component c => exact readSection_component (h.2 _ hs)
      | model m => exact readSection_model (h.2 _ hs)
  simp [readBlocks, toBlocks, List.contains_iff_mem.1 h.1, untilEnd_append hend,
    sectionize_sections, checkBlocks, blockNotes, hsec, Function.comp_def]

/-- **The round trip**: the reader reads back the printed text of every printable file, with no
notes. -/
theorem parse_print {F : IbisFile} (h : F.isPrintable = true) : parse (print F) = .ok ⟨F, []⟩ := by
  have hbs := blockOk_toBlocks h
  have hls : ∀ l ∈ (toBlocks F).flatMap blockLines, LineOk l := by
    simpa [List.mem_flatMap] using fun l b hb hl => lineOk_blockLines (hbs b hb) l hl
  have hascii : (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n'])).all isAsciiChar := by
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_append, List.mem_singleton]
    rintro c ⟨l, ⟨b, hb, hl⟩, hc | rfl⟩
    · exact (lineOk_blockLines (hbs b hb) l hl).ascii c hc
    · rfl
  have hlines : lines (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n'])) =
      (toBlocks F).flatMap blockLines ++ [[]] := by
    simpa [lines, splitBy] using lines_flatMap [] (ls := (toBlocks F).flatMap blockLines)
      fun l hl c hc => beq_eq_false_iff_ne.2 ((hls l hl).ne_newline c hc)
  simp [parse, print, hascii, hlines, lex_blocks hbs, group_blocks, readBlocks_toBlocks h]

end RoundTrip

end Cslib.Electrical.Ibis
