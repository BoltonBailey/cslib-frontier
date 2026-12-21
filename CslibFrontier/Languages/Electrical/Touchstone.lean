/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistPrint
public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Data.List.Append

/-!
# Touchstone files: a reader for version 1.0 scattering data, a printer and a round trip

A reader `Cslib.Electrical.Touchstone.parse` for scattering-parameter files in the Touchstone
format, version 1.0, as defined in the Touchstone File Format Specification, version 2.0, of the
IBIS Open Forum [IBIS2009], which also specifies version 1.0 files; a printer
`Cslib.Electrical.Touchstone.print`; and the round trip `parse F.ports (print F) = .ok F` for every
file in the printable form (`Cslib.Electrical.Touchstone.parse_print`).

## The subset read

The number of ports `n ≥ 1` is an argument of the reader, as it is given by the file name
(`.s2p`) in version 1.0 (p. 4, rule 4).

* **Lines and comments.** Lines are separated by `\n` (a `\r` before it is a blank). A comment
  starts with `!` and runs to the end of its line (p. 4, rule 3; p. 6); blank lines are
  allowed (p. 4, rule 9).
* **The option line** `# [unit] [parameter] [format] [R n]` is the first line that is not blank
  after its comment is removed (p. 7, rules for version 1.0). Its parameters may appear in any
  order and in either case, and missing ones take the defaults `GHz`, `S`, `MA` and `R 50`
  (pp. 6–7). The units are `Hz`, `kHz`, `MHz` and `GHz`; the formats `RI`, `MA` and `DB`; `R` is
  followed by a positive number. **Only `S`** is accepted as the parameter: `Y`, `Z`, `H` and `G`
  are rejected. A parameter given twice is rejected. A second option line is rejected (the
  specification says it is ignored, p. 6).
* **Network data** follow: for each frequency, the frequency and `n²` pairs of numbers. The
  pairs are in the order `N11 N21 N12 N22` for `n = 2` and in row-major order otherwise
  (pp. 13, 15–17). The reader reads the numbers as one sequence and ignores where the lines
  break: it accepts every file with the layout of version 1.0 (one line per point for `n ≤ 2`, a new
  line for each matrix row and at most four pairs per line otherwise; p. 13, rule 1; p. 15;
  p. 17), and also files whose lines break elsewhere, which the specification does not allow in
  version 1.0 but does in version 2.0 (p. 13).
* The frequencies must be **nonnegative and strictly increasing** (p. 13, rule 4 asks for
  increasing order).
* **Numbers** are decimals with an optional sign, an optional fractional part and an optional
  exponent: `[sign] digits [. digits] [e [sign] digits]` or `[sign] . digits [e …]`, in either
  case for `e` (p. 4, rule 6, allows scientific notation; the grammar is this reader's). They
  are read as exact rationals, with the value reader `Cslib.Electrical.Text.value?` of the
  netlist text. `1.` (a dot without digits after it) is rejected.
* **Rejected**: version 2.0 keywords (`[Version]`, …), noise data, any other text. Nothing is
  silently skipped except comments and blank lines.

## Meaning of the data

`Cslib.Electrical.Touchstone.File.sParam F k` is the scattering matrix at point `k` over `ℂ`:
the pair `(a, b)` is `a + b i` for `RI`, `a e^{i b π / 180}` for `MA` and
`10^{a / 20} e^{i b π / 180}` for `DB` (decibel = `20 log₁₀ |magnitude|`, angles in degrees,
pp. 4, 6). For an `RI` file the entries are Gaussian rationals, and
`Cslib.Electrical.Touchstone.File.riMatrix` computes them exactly
(`Cslib.Electrical.Touchstone.File.map_riMatrix`), so the checks of
`CslibFrontier.Languages.Electrical.ScatteringChecks` apply to it directly. `MA` and `DB` points
need enclosures of `cos`, `sin` and `10^x`, which are not provided here. The reference
resistance is `F.z0` ohms for all ports, and the frequency of point `k` is
`F.points[k].freq` in the file's unit (`Cslib.Electrical.Touchstone.FreqUnit.scale`). Past the
last point (`k ≥ F.points.length`), and for an entry missing from a point, the pair read is
`(0, 0)`: `sParam` is then `0` for `RI` and `MA`, and `1` for `DB` (`10 ^ (0 / 20) = 1`).

## The printer

`print F` writes the option line `# <unit> S <format> R <z0>` and then, for each point, one line
for `n ≤ 2`, or for `n ≥ 3` each matrix row on its own lines, at most four pairs per line
(p. 17), with the frequency at the start of the first line. Numbers are written by
`Cslib.Electrical.Text.printValue`, so a printable file has decimal values.

## Main definitions

* `Cslib.Electrical.Touchstone.File`, `Cslib.Electrical.Touchstone.parse`,
  `Cslib.Electrical.Touchstone.print`, `Cslib.Electrical.Touchstone.File.isPrintable`.
* `Cslib.Electrical.Touchstone.File.sParam`, `Cslib.Electrical.Touchstone.File.riMatrix`.

## Main results

* `Cslib.Electrical.Touchstone.number?_printValue`: numbers are read back.
* `Cslib.Electrical.Touchstone.parse_print`: the round trip.
* `Cslib.Electrical.Touchstone.File.map_riMatrix`: exact values of an `RI` file.

## References

* [IBIS2009]: IBIS Open Forum, *Touchstone File Format Specification*, Version 2.0, ratified
  April 24, 2009. The page numbers above were read in that document.
-/

public section

namespace Cslib.Electrical.Touchstone

open Cslib.Electrical.Text

/-! ### Numbers -/

/-- A `0` before a leading `.` (after an optional sign), so that `.95` reads as `0.95`. -/
@[expose] def leadZero : List Char → List Char
  | '+' :: '.' :: cs => '+' :: '0' :: '.' :: cs
  | '-' :: '.' :: cs => '-' :: '0' :: '.' :: cs
  | '.' :: cs => '0' :: '.' :: cs
  | cs => cs

/-- **A number**: a word of number characters, read by the value reader of the netlist text
after `leadZero`. On such words that reader accepts no scale suffix (every suffix contains a
letter other than `e`), so the accepted words are `[sign] digits [. digits] [e [sign] digits]`
and `[sign] . digits [e [sign] digits]`. -/
@[expose] def number? (w : List Char) : Option ℚ :=
  if w.all isNumChar then value? (leadZero w) else none

/-! ### Files -/

/-- The data format of a file: real and imaginary parts, magnitude and angle, or decibels and
angle. -/
inductive Format where
  /-- Real and imaginary parts. -/
  | ri
  /-- Magnitude and angle in degrees. -/
  | ma
  /-- Decibels (`20 log₁₀ |magnitude|`) and angle in degrees. -/
  | db

/-- The frequency unit of a file. -/
inductive FreqUnit where
  /-- Hertz. -/
  | hz
  /-- Kilohertz. -/
  | khz
  /-- Megahertz. -/
  | mhz
  /-- Gigahertz. -/
  | ghz

@[expose] section

deriving instance DecidableEq for Format, FreqUnit

end

/-- The unit in hertz. -/
@[expose] def FreqUnit.scale : FreqUnit → ℚ
  | .hz => 1
  | .khz => 1000
  | .mhz => 1000000
  | .ghz => 1000000000

/-- One frequency point: the frequency, in the file's unit, and the `2 n²` numbers of its data
pairs in the order of the file. -/
structure Point where
  /-- The frequency, in the file's unit. -/
  freq : ℚ
  /-- The numbers of the data pairs, in the order of the file. -/
  values : List ℚ

/-- A Touchstone version 1.0 file of scattering parameters. -/
structure File where
  /-- The number of ports. -/
  ports : ℕ
  /-- The frequency unit. -/
  unit : FreqUnit
  /-- The data format. -/
  format : Format
  /-- The reference resistance, in ohms, common to all ports. -/
  z0 : ℚ
  /-- The frequency points, in increasing order of frequency. -/
  points : List Point

@[expose] section

deriving instance DecidableEq for Point, File

end

/-! ### The option line -/

/-- The parameters of the option line read so far. -/
structure Options where
  /-- The frequency unit, if given. -/
  unit : Option FreqUnit := none
  /-- Whether the parameter `S` was given. -/
  param : Bool := false
  /-- The format, if given. -/
  format : Option Format := none
  /-- The reference resistance, if given. -/
  z0 : Option ℚ := none
  /-- Whether the last word was `R`, whose value comes next. -/
  awaitR : Bool := false

/-- The unit named by a word (lower case). -/
@[expose] def unitOf? : List Char → Option FreqUnit
  | ['h', 'z'] => some .hz
  | ['k', 'h', 'z'] => some .khz
  | ['m', 'h', 'z'] => some .mhz
  | ['g', 'h', 'z'] => some .ghz
  | _ => none

/-- The format named by a word (lower case). -/
@[expose] def formatOf? : List Char → Option Format
  | ['r', 'i'] => some .ri
  | ['m', 'a'] => some .ma
  | ['d', 'b'] => some .db
  | _ => none

/-- The words of the option line after `#`. -/
@[expose] def optionWords : List (List Char) → Options → Except String Options
  | [], o => .ok o
  | w :: ws, o =>
    if o.awaitR then
      match number? w with
      | some z => if 0 < z then optionWords ws { o with z0 := some z, awaitR := false }
          else .error "nonpositive reference resistance"
      | none => .error "malformed reference resistance"
    else
      match unitOf? (lower w), formatOf? (lower w) with
      | some u, _ => if o.unit.isSome then .error "repeated frequency unit"
          else optionWords ws { o with unit := some u }
      | none, some f => if o.format.isSome then .error "repeated format"
          else optionWords ws { o with format := some f }
      | none, none =>
        if lower w = ['s'] then
          if o.param then .error "repeated parameter" else optionWords ws { o with param := true }
        else if lower w = ['r'] then
          if o.z0.isSome then .error "repeated reference resistance"
          else optionWords ws { o with awaitR := true }
        else .error ("unsupported option: " ++ String.ofList w)

/-! ### The data -/

/-- The points of a sequence of numbers, each the frequency and `m` numbers (`fuel` bounds the
number of points). -/
@[expose] def pointsOf (m : ℕ) : ℕ → List ℚ → Option (List Point)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, x :: xs =>
    if (xs.take m).length = m then (pointsOf m k (xs.drop m)).map (⟨x, xs.take m⟩ :: ·)
    else none

/-- Whether a list is strictly increasing. -/
@[expose] def increasing : List ℚ → Bool
  | a :: b :: r => decide (a < b) && increasing (b :: r)
  | _ => true

/-- Whether the frequencies are nonnegative and strictly increasing. -/
@[expose] def freqOk (ps : List Point) : Bool :=
  ps.all (fun p => decide (0 ≤ p.freq)) && increasing (ps.map (·.freq))

/-- A line without its comment. -/
@[expose] def stripComment (l : List Char) : List Char := l.takeWhile (· != '!')

/-- **The reader**: the file of `n` ports described by a text, or the reason it is rejected. -/
@[expose] def parse (n : ℕ) (s : String) : Except String File :=
  if n = 0 then .error "no ports" else
  match ((lines s.toList).map fun l => words (stripComment l)).dropWhile List.isEmpty with
  | [] | [] :: _ => .error "missing option line"
  | (w :: ws) :: rest =>
    if w.head? != some '#' then .error "the first line must be the option line" else
    match optionWords (if w.tail.isEmpty then ws else w.tail :: ws) {} with
    | .error e => .error e
    | .ok o =>
      if o.awaitR then .error "missing reference resistance" else
      match rest.flatten.mapM number? with
      | none => .error "malformed number"
      | some xs =>
        match pointsOf (2 * n * n) xs.length xs with
        | none => .error "incomplete frequency point"
        | some ps =>
          if freqOk ps then
            .ok { ports := n, unit := o.unit.getD .ghz, format := o.format.getD .ma,
                  z0 := o.z0.getD 50, points := ps }
          else .error "frequencies not nonnegative and increasing"

/-! ### Meaning -/

/-- The position in the file order of the pair of entry `(i, j)` of an `n`-port: `N11 N21 N12
N22` for `n = 2`, row-major otherwise. -/
@[expose] def entryIndex (n i j : ℕ) : ℕ := if n = 2 then j * 2 + i else i * n + j

/-- The complex number of a data pair `(a, b)` in a format. -/
@[expose] noncomputable def Format.value : Format → ℚ → ℚ → ℂ
  | .ri, a, b => (a : ℂ) + (b : ℂ) * Complex.I
  | .ma, a, b => (a : ℂ) * Complex.exp (((b : ℝ) * Real.pi / 180 : ℝ) * Complex.I)
  | .db, a, b => (((10 : ℝ) ^ ((a : ℝ) / 20) : ℝ) : ℂ) *
      Complex.exp (((b : ℝ) * Real.pi / 180 : ℝ) * Complex.I)

/-- The two numbers of entry `(i, j)` of a point. -/
@[expose] def Point.pair (p : Point) (n i j : ℕ) : ℚ × ℚ :=
  (p.values.getD (2 * entryIndex n i j) 0, p.values.getD (2 * entryIndex n i j + 1) 0)

/-- **The scattering matrix of point `k`**, over `ℂ`. Past the last point, and for missing
entries, the pair read is `(0, 0)`, so the entries are `0` for `RI` and `MA` and `1` for `DB`. -/
@[expose] noncomputable def File.sParam (F : File) (k : ℕ) :
    Matrix (Fin F.ports) (Fin F.ports) ℂ :=
  Matrix.of fun i j =>
    let q := (F.points.getD k ⟨0, []⟩).pair F.ports i j
    F.format.value q.1 q.2

/-- The entries of point `k` as Gaussian rationals `a + b i`, the exact values of an `RI` file. -/
@[expose] def File.riMatrix (F : File) (k : ℕ) :
    Matrix (Fin F.ports) (Fin F.ports) (QuadraticAlgebra ℚ (-1) 0) :=
  Matrix.of fun i j =>
    let q := (F.points.getD k ⟨0, []⟩).pair F.ports i j
    ⟨q.1, q.2⟩

/-- **The exact values of an `RI` file**: the image in `ℂ` of `riMatrix` is `sParam`. -/
theorem File.map_riMatrix {F : File} (h : F.format = .ri) (k : ℕ) :
    (F.riMatrix k).map Cslib.LinearAlgebra.toComplex = F.sParam k := by
  ext i j
  simp [File.riMatrix, File.sParam, h, Format.value, Cslib.LinearAlgebra.toComplex_apply]

/-! ### The printer -/

/-- The word of a unit. -/
@[expose] def unitWord : FreqUnit → List Char
  | .hz => ['H', 'z']
  | .khz => ['k', 'H', 'z']
  | .mhz => ['M', 'H', 'z']
  | .ghz => ['G', 'H', 'z']

/-- The word of a format. -/
@[expose] def formatWord : Format → List Char
  | .ri => ['R', 'I']
  | .ma => ['M', 'A']
  | .db => ['D', 'B']

/-- The pieces of at most `k` entries of a list (`fuel` bounds their number). -/
@[expose] def chunks {α : Type*} (k : ℕ) : ℕ → List α → List (List α)
  | _, [] => []
  | 0, a :: l => [a :: l]
  | f + 1, a :: l => (a :: l).take k :: chunks k f ((a :: l).drop k)

/-- The numbers of each line of a point: one line for `n ≤ 2`; for `n ≥ 3`, each row of `2 n`
numbers on lines of at most `8` numbers, with the frequency in front of the first. -/
@[expose] def pointRows (n : ℕ) (p : Point) : List (List ℚ) :=
  if n ≤ 2 then [p.freq :: p.values] else
    match (chunks (2 * n) p.values.length p.values).flatMap
        (fun r => chunks 8 r.length r) with
    | [] => [[p.freq]]
    | l :: ls => (p.freq :: l) :: ls

/-- The option line. -/
@[expose] def optionLine (F : File) : List (List Char) :=
  [['#'], unitWord F.unit, ['S'], formatWord F.format, ['R'], printValue F.z0]

/-- The words of the printed lines: the option line, then the lines of each point. -/
@[expose] def printedWords (F : File) : List (List (List Char)) :=
  optionLine F :: F.points.flatMap fun p =>
    (pointRows F.ports p).map (fun r : List ℚ => r.map printValue)

/-- **The printer.** -/
@[expose] def print (F : File) : String := String.ofList ((printedWords F).flatMap line)

/-- **The printable form**: at least one port, a positive decimal reference resistance,
decimal frequencies and values, `2 n²` values per point, and nonnegative, strictly increasing
frequencies. -/
@[expose] def File.isPrintable (F : File) : Bool :=
  F.ports != 0 && decide (0 < F.z0) && isDecimal F.z0 &&
    F.points.all (fun p => isDecimal p.freq && p.values.all isDecimal &&
      p.values.length == 2 * F.ports * F.ports) &&
    freqOk F.points

/-! ### The round trip -/

section RoundTrip

private theorem leadZero_of_not_mem {w : List Char} (h : '.' ∉ w) : leadZero w = w := by
  unfold leadZero
  split <;> simp_all

/-- **Numbers are read back.** -/
theorem number?_printValue {q : ℚ} (hq : isDecimal q = true) : number? (printValue q) = some q := by
  have hc := @printValue_chars q
  have hall : (printValue q).all isNumChar = true := by
    refine List.all_eq_true.2 fun c hc' => ?_
    rcases hc c hc' with h | rfl | rfl
    · simp [isNumChar, h]
    all_goals decide
  have hdot : '.' ∉ printValue q := fun h => by
    rcases hc '.' h with h | h | h <;> revert h <;> decide
  rw [number?]
  simp only [hall, ↓reduceIte]
  rw [leadZero_of_not_mem hdot, value?_printValue hq]

/-- A word of the printer without `!`. -/
private def PWord (w : List Char) : Prop := IsWord w ∧ '!' ∉ w

private theorem pword_lit {w : List Char} (hne : w ≠ [])
    (h : w.all (fun c => !isBlank c && c != '\n' && c != '!') = true) : PWord w := by
  refine ⟨isWord_lit hne (List.all_eq_true.2 fun c hc => ?_), fun h' => ?_⟩
  · have := List.all_eq_true.1 h c hc
    simp only [Bool.and_eq_true] at this ⊢
    exact this.1
  · have := List.all_eq_true.1 h '!' h'
    simp at this

private theorem pword_printValue {q : ℚ} (hq : isDecimal q = true) : PWord (printValue q) := by
  refine ⟨isWord_printValue hq, fun h => ?_⟩
  rcases printValue_chars '!' h with h | h | h <;> revert h <;> decide

private theorem words_strip_line {ws : List (List Char)} (hw : ∀ w ∈ ws, PWord w) :
    words (stripComment ([' '].intercalate ws)) = ws := by
  rw [stripComment, List.takeWhile_eq_self_iff.2, words_line fun w h => (hw w h).1]
  intro c hc
  rcases Cslib.ForMathlib.List.mem_intercalate_singleton hc with rfl | ⟨w, hw', hc⟩
  · decide
  · have : c ≠ '!' := fun e => (hw w hw').2 (e ▸ hc)
    simpa using this

private theorem flatten_chunks {α : Type*} (k : ℕ) :
    ∀ (f : ℕ) (l : List α), (chunks k f l).flatten = l
  | f, [] => by cases f <;> rfl
  | 0, a :: l => by simp [chunks]
  | f + 1, a :: l => by
    rw [chunks, List.flatten_cons, flatten_chunks k f, List.take_append_drop]

private theorem flatten_pointRows (n : ℕ) (p : Point) :
    (pointRows n p).flatten = p.freq :: p.values := by
  unfold pointRows
  split_ifs
  · simp
  · have hrows : ((chunks (2 * n) p.values.length p.values).flatMap
        (fun r => chunks 8 r.length r)).flatten = p.values := by
      have : ∀ r : List ℚ, (chunks 8 r.length r).flatten = r := fun r =>
        flatten_chunks 8 _ _
      simp only [List.flatMap_def, List.flatten_flatten, List.map_map, Function.comp_def, this,
        List.map_id']
      exact flatten_chunks _ _ _
    split
    · next h => rw [h] at hrows; simp [← hrows]
    · next l ls h => rw [h] at hrows; simp [← hrows]

private theorem mapM_number? :
    ∀ {xs : List ℚ}, (∀ x ∈ xs, isDecimal x = true) → (xs.map printValue).mapM number? = some xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.mapM_cons, number?_printValue (h x List.mem_cons_self),
      mapM_number? fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

private theorem lines_print {F : File} (hw : ∀ ws ∈ printedWords F, ∀ w ∈ ws, PWord w) :
    lines (print F).toList = (printedWords F).map ([' '].intercalate ·) ++ [[]] := by
  have e : (print F).toList =
      ((printedWords F).map ([' '].intercalate ·)).flatMap (· ++ ['\n']) ++ [] := by
    rw [print, String.toList_ofList, List.append_nil, List.flatMap_map]
    rfl
  rw [e, lines_flatMap]
  · rfl
  · intro l hl
    obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 hl
    exact newline_not_mem_line fun w h => (hw ws hws w h).1

private theorem unitOf?_unitWord (u : FreqUnit) : unitOf? (lower (unitWord u)) = some u := by
  cases u <;> rfl

private theorem unitOf?_formatWord (f : Format) : unitOf? (lower (formatWord f)) = none := by
  cases f <;> rfl

private theorem formatOf?_formatWord (f : Format) : formatOf? (lower (formatWord f)) = some f := by
  cases f <;> rfl

private theorem optionWords_print {u : FreqUnit} {f : Format} {z : ℚ} (hz : 0 < z)
    (hd : isDecimal z = true) :
    optionWords [unitWord u, ['S'], formatWord f, ['R'], printValue z] {} =
      .ok { unit := some u, param := true, format := some f, z0 := some z, awaitR := false } := by
  have h1 : unitOf? ['s'] = none := rfl
  have h2 : formatOf? ['s'] = none := rfl
  have h3 : unitOf? ['r'] = none := rfl
  have h4 : formatOf? ['r'] = none := rfl
  have h5 : lower ['S'] = ['s'] := rfl
  have h6 : lower ['R'] = ['r'] := rfl
  simp [optionWords, unitOf?_unitWord, formatOf?_formatWord, unitOf?_formatWord, h1, h2, h3, h4,
    h5, h6, number?_printValue hd, hz]

private theorem flatten_printedRows (n : ℕ) :
    ∀ ps : List Point,
      (ps.flatMap fun p => (pointRows n p).map (fun r : List ℚ => r.map printValue)).flatten =
      (ps.flatMap fun p => p.freq :: p.values).map printValue
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.flatten_append, flatten_printedRows n ps, List.flatMap_cons,
      List.map_append, ← List.map_flatten, flatten_pointRows]

private theorem pword_printedWords {F : File} (h : F.isPrintable = true) :
    ∀ ws ∈ printedWords F, ∀ w ∈ ws, PWord w := by
  simp only [File.isPrintable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hzd⟩, hp⟩, -⟩ := h
  intro ws hws w hw
  simp only [printedWords, List.mem_cons, List.mem_flatMap, List.mem_map] at hws
  rcases hws with rfl | ⟨p, hp', r, hr, rfl⟩
  · simp only [optionLine, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pword_lit (by simp) (by decide)
    · cases F.unit <;> exact pword_lit (by simp [unitWord]) (by decide)
    · exact pword_lit (by simp) (by decide)
    · cases F.format <;> exact pword_lit (by simp [formatWord]) (by decide)
    · exact pword_lit (by simp) (by decide)
    · exact pword_printValue hzd
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    have hx' : x ∈ p.freq :: p.values := by
      rw [← flatten_pointRows F.ports p]
      exact List.mem_flatten.2 ⟨r, hr, hx⟩
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact pword_printValue (hp _ hp').1.1
    · exact pword_printValue ((hp _ hp').1.2 x hx')

private theorem pointsOf_flatMap {m : ℕ} :
    ∀ {ps : List Point} {f : ℕ}, (∀ p ∈ ps, p.values.length = m) →
      (ps.flatMap fun p => p.freq :: p.values).length ≤ f →
      pointsOf m f (ps.flatMap fun p => p.freq :: p.values) = some ps
  | [], _, _, _ => by simp [pointsOf]
  | p :: ps, 0, _, h => by simp at h
  | p :: ps, f + 1, hm, hf => by
    have hp := hm p List.mem_cons_self
    rw [List.flatMap_cons, List.cons_append, pointsOf]
    have ht : (p.values ++ ps.flatMap fun p => p.freq :: p.values).take m = p.values := by
      rw [← hp, List.take_left]
    have hd : (p.values ++ ps.flatMap fun p => p.freq :: p.values).drop m =
        ps.flatMap fun p => p.freq :: p.values := by
      rw [← hp, List.drop_left]
    rw [ht, hd]
    simp only [hp, ↓reduceIte]
    rw [pointsOf_flatMap (fun q hq => hm q (List.mem_cons_of_mem _ hq))
      (by simp only [List.flatMap_cons, List.length_append, List.length_cons] at hf; omega)]
    rfl

/-- **The round trip**: the reader reads back what the printer writes, for every printable
file. -/
theorem parse_print {F : File} (h : F.isPrintable = true) : parse F.ports (print F) = .ok F := by
  have hw := pword_printedWords h
  simp only [File.isPrintable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hz⟩, hzd⟩, hp⟩, hf⟩ := h
  have hlines : ((lines (print F).toList).map fun l => words (stripComment l)) =
      printedWords F ++ [[]] := by
    rw [lines_print hw, List.map_append, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id (printedWords F)]
    exact List.map_congr_left fun ws hws => words_strip_line (hw ws hws)
  have hdrop : (printedWords F ++ [[]]).dropWhile List.isEmpty = printedWords F ++ [[]] := by
    rw [printedWords, List.cons_append, List.dropWhile_cons_of_neg (by simp [optionLine])]
  have hflat : ((F.points.flatMap fun p =>
      (pointRows F.ports p).map (fun r : List ℚ => r.map printValue)) ++
      [[]]).flatten = (F.points.flatMap fun p => p.freq :: p.values).map printValue := by
    rw [List.flatten_append, flatten_printedRows]
    simp
  have hdec : ∀ x ∈ F.points.flatMap (fun p => p.freq :: p.values), isDecimal x = true := by
    intro x hx
    obtain ⟨p, hp', hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hp p hp').1.1
    · exact (hp p hp').1.2 x hx
  have hpts := pointsOf_flatMap (m := 2 * F.ports * F.ports) (f := (F.points.flatMap
    fun p => p.freq :: p.values).length) (fun p hp' => (hp p hp').2) le_rfl
  unfold parse
  simp only [hn, ↓reduceIte]
  rw [hlines, hdrop, printedWords, optionLine, List.cons_append]
  simp only [List.head?_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.tail_cons, List.isEmpty_nil, optionWords_print hz hzd, hflat, mapM_number? hdec, hpts,
    hf, Option.getD_some]

end RoundTrip

end Cslib.Electrical.Touchstone
