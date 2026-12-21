/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.Append

/-!
# Lines, words and the framing of netlist texts

The lexical layer that the netlist readers and printers share, without any circuit model: the
lines of a text (`Cslib.Electrical.Text.lines`), the words of a line
(`Cslib.Electrical.Text.words`, separated by spaces, tabs or carriage returns), names
(`Cslib.Electrical.Text.isName`), and the **framing** of a netlist text
(`Cslib.Electrical.Text.readCards`): after the title line, blank lines and comment lines (whose
first word starts with `*`) are skipped, a line `.end` (in either case) alone ends the text, only
blank lines may follow it, and every other line is read as a card by the reader of a dialect,
the first error winning. The analog reader (`Cslib.Electrical.Text.parse`), the hierarchical
reader (`Cslib.Electrical.Text.parseHier`) and the digital reader (`Cslib.Digital.Text.parse`)
are this framing with their own line readers.

On the printing side, a line of words is written by `Cslib.Electrical.Text.line`, and the lemmas
below read printed lines back, up to the cards of a printed netlist text
(`Cslib.Electrical.Text.readCards_print`).

## Main definitions

* `Cslib.Electrical.Text.lines`, `Cslib.Electrical.Text.words`, `Cslib.Electrical.Text.isName`.
* `Cslib.Electrical.Text.readCards`: the framing.
* `Cslib.Electrical.Text.line`, `Cslib.Electrical.Text.IsWord`: a printed line of words.

## Main statements

* `Cslib.Electrical.Text.words_line`, `Cslib.Electrical.Text.lines_flatMap`,
  `Cslib.Electrical.Text.lines_netlistText`: printed lines and their words are read back.
* `Cslib.Electrical.Text.readCards_print`: the framing reads back printed card lines.
-/

public section

namespace Cslib.Electrical.Text

/-! ### Lines and words -/

/-- Whether `c` separates words: a space, a tab or a carriage return. -/
@[expose] def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

/-- The pieces of `cs` between the characters satisfying `p` (with empty pieces): core's
`List.splitOnP` (`Cslib.Electrical.Text.splitBy_eq_splitOnP`), defined here by structural
recursion because the bodies of `List.splitOnP` and `List.splitOnPTR` are not exposed to
modules, so that the kernel can evaluate a reader in a module that imports this one. -/
@[expose] def splitBy (p : Char → Bool) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let r := splitBy p cs
    if p c then [] :: r else (c :: r.headD []) :: r.tail

/-- `splitBy` is core's `List.splitOnP`, so core's lemmas about it apply. -/
theorem splitBy_eq_splitOnP (p : Char → Bool) : ∀ cs : List Char, splitBy p cs = cs.splitOnP p
  | [] => List.splitOnP_nil.symm
  | c :: cs => by
    rw [splitBy, List.splitOnP_cons_eq_ite_modifyHead, splitBy_eq_splitOnP p cs]
    split
    · rfl
    · cases h : cs.splitOnP p with
      | nil => exact absurd h (List.splitOnP_ne_nil p cs)
      | cons a r => rfl

/-- The lines of a text. -/
@[expose] def lines (cs : List Char) : List (List Char) := splitBy (· == '\n') cs

/-- The words of a line. -/
@[expose] def words (l : List Char) : List (List Char) := (splitBy isBlank l).filter (!·.isEmpty)

/-- The lower-case form of a word. -/
@[expose] def lower (w : List Char) : List Char := w.map Char.toLower

/-! ### Names -/

/-- Whether `c` may occur in a name. -/
@[expose] def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '/' || c == '+' || c == '.' || c == '#'

/-- Whether `w` is a well-formed name: nonempty, of name characters, without `//` (which ngspice
reads as the start of an end-of-line comment). -/
@[expose] def isName (w : List Char) : Bool :=
  !w.isEmpty && w.all isNameChar && !decide (List.IsInfix ['/', '/'] w)

/-! ### The framing -/

/-- **The framing of a netlist text**: the cards of the lines after the title, up to the `.end`
line, which must be present, alone on its line and followed by blank lines only. Blank lines and
comment lines, whose first word starts with `*`, are skipped; every other line, with first word
`w` and further words `ws`, is read by `card w ws`. -/
@[expose] def readCards {α : Type} (card : List Char → List (List Char) → Except String α) :
    List (List Char) → Except String (List α)
  | [] => .error "missing .end"
  | l :: ls =>
    match words l with
    | [] => readCards card ls
    | w :: ws =>
      if w.head? == some '*' then readCards card ls
      else if lower w == ".end".toList then
        if !ws.isEmpty then .error "malformed .end"
        else if ls.all fun l => (words l).isEmpty then .ok []
        else .error "text after .end"
      else
        match card w ws, readCards card ls with
        | .ok c, .ok cs => .ok (c :: cs)
        | .error e, _ => .error e
        | _, .error e => .error e

/-- Two line readers that agree up to `h` on every line that the framing reads with them (a
line that is neither blank, nor a comment, nor `.end`) give framings that agree up to `h`. -/
theorem readCards_map {α β : Type} {f : List Char → List (List Char) → Except String α}
    {g : List Char → List (List Char) → Except String β} (h : α → β) :
    ∀ ls : List (List Char), (∀ l ∈ ls, ∀ w ws, words l = w :: ws → w.head? ≠ some '*' →
        lower w ≠ ".end".toList → g w ws = (f w ws).map h) →
      readCards g ls = (readCards f ls).map (List.map h)
  | [], _ => rfl
  | l :: ls, hl => by
    have ih := readCards_map h ls fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')
    rw [readCards, readCards]
    cases hw : words l with
    | nil => exact ih
    | cons w ws =>
      dsimp only
      rw [ih]
      by_cases hs : w.head? = some '*'
      · simp only [hs, beq_self_eq_true, ↓reduceIte]
      by_cases he : lower w = ".end".toList
      · simp only [beq_iff_eq, hs, he, ↓reduceIte]
        cases ws.isEmpty <;> cases ls.all fun l => (words l).isEmpty <;> rfl
      · rw [hl l List.mem_cons_self w ws hw hs he]
        simp only [beq_iff_eq, hs, he, ↓reduceIte]
        cases f w ws <;> cases readCards f ls <;> rfl

/-! ### Printed lines

The text operations above read back what `line` writes: the words of a line of words
(`Cslib.Electrical.Text.words_line`), the lines of a text of such lines
(`Cslib.Electrical.Text.lines_flatMap`), and in particular the lines of a netlist text made of a
title line, a line per row of words and `.end` (`Cslib.Electrical.Text.lines_netlistText`). -/

/-- A line of words: the words separated by spaces and ended by a line break. -/
@[expose] def line (ws : List (List Char)) : List Char := [' '].intercalate ws ++ ['\n']

/-- A word that a line can be printed from: nonempty, without blanks or line breaks. -/
@[expose] def IsWord (w : List Char) : Prop := w ≠ [] ∧ ∀ c ∈ w, isBlank c = false ∧ c ≠ '\n'

private theorem splitOnP_intercalate :
    ∀ {ws : List (List Char)}, ws ≠ [] → (∀ w ∈ ws, ∀ c ∈ w, isBlank c = false) →
      ([' '].intercalate ws).splitOnP isBlank = ws
  | [], h, _ => absurd rfl h
  | [w], _, hw => by simpa using List.splitOnP_eq_singleton (hw w List.mem_cons_self)
  | w :: w' :: ws, _, hw => by
    rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append,
      List.splitOnP_append_cons_of_forall_mem (hw w List.mem_cons_self) _ (by decide),
      splitOnP_intercalate (List.cons_ne_nil _ _) fun v hv => hw v (List.mem_cons_of_mem _ hv)]

/-- The words of a printed line are the words it was printed from. -/
theorem words_line {ws : List (List Char)} (hw : ∀ w ∈ ws, IsWord w) :
    words ([' '].intercalate ws) = ws := by
  rcases ws with _ | ⟨w, ws⟩
  · rfl
  · rw [words, splitBy_eq_splitOnP,
      splitOnP_intercalate (List.cons_ne_nil _ _) fun v hv c hc => ((hw v hv).2 c hc).1]
    exact List.filter_eq_self.2 fun v hv => by simpa using (hw v hv).1

/-- A printed line contains no line break. -/
theorem newline_not_mem_line :
    ∀ {ws : List (List Char)}, (∀ w ∈ ws, IsWord w) →
      ∀ c ∈ [' '].intercalate ws, (c == '\n') = false := fun hw c hc => by
  rcases Cslib.ForMathlib.List.mem_intercalate_singleton hc with rfl | ⟨w, hw', hc⟩
  · decide
  · simpa using ((hw w hw').2 c hc).2

/-- A literal word without blanks or line breaks is a word. -/
theorem isWord_lit {w : List Char} (hne : w ≠ [])
    (h : w.all (fun c => !isBlank c && c != '\n') = true) : IsWord w :=
  ⟨hne, fun c hc => by simpa using List.all_eq_true.1 h c hc⟩

private theorem not_blank_of_isNameChar {c : Char} (h : isNameChar c = true) :
    isBlank c = false ∧ c ≠ '\n' := by
  refine ⟨?_, ?_⟩
  · cases hb : isBlank c
    · rfl
    · simp only [isBlank, Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with (rfl | rfl) | rfl <;> exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)

/-- A well-formed name is a word. -/
theorem isWord_of_name {w : List Char} (h : isName w = true) : IsWord w := by
  simp only [isName, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact ⟨h.1.1, fun c hc => not_blank_of_isNameChar (List.all_eq_true.1 h.1.2 c hc)⟩

/-- The lines of printed lines, each ended by a line break, followed by `rest`. -/
theorem lines_flatMap (rest : List Char) :
    ∀ {ls : List (List Char)}, (∀ l ∈ ls, ∀ c ∈ l, (c == '\n') = false) →
      lines (ls.flatMap (· ++ ['\n']) ++ rest) = ls ++ lines rest
  | [], _ => rfl
  | l :: ls, h => by
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc, List.singleton_append, lines,
      splitBy_eq_splitOnP,
      List.splitOnP_append_cons_of_forall_mem (h l List.mem_cons_self) _ (by decide),
      ← splitBy_eq_splitOnP, ← lines,
      lines_flatMap rest fun m hm => h m (List.mem_cons_of_mem _ hm), List.cons_append]

/-- The lines of a netlist text: the title line, a line per row of words, `.end`, and the empty
line after the last line break. -/
theorem lines_netlistText {rows : List (List (List Char))}
    (h : ∀ ws ∈ rows, ∀ w ∈ ws, IsWord w) :
    lines (line [".title".toList, "netlist".toList] ++ rows.flatMap line ++
        line [".end".toList]) =
      [' '].intercalate [".title".toList, "netlist".toList] ::
        (rows.map ([' '].intercalate ·) ++ [' '].intercalate [".end".toList] :: [[]]) := by
  have e : line [".title".toList, "netlist".toList] ++ rows.flatMap line ++
      line [".end".toList] = ([' '].intercalate [".title".toList, "netlist".toList] ::
        (rows.map ([' '].intercalate ·) ++ [[' '].intercalate [".end".toList]])).flatMap
          (· ++ ['\n']) ++ [] := by
    have hl : line = fun ws => [' '].intercalate ws ++ ['\n'] := rfl
    simp [hl, List.flatMap_append, List.flatMap_map]
  rw [e, lines_flatMap]
  · simp [lines, splitBy]
  · intro l hl
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨ws, hws, rfl⟩ | rfl
    · exact newline_not_mem_line fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact isWord_lit (by simp) (by decide)
    · exact newline_not_mem_line (h ws hws)
    · exact newline_not_mem_line fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact isWord_lit (by simp) (by decide)

private theorem eq_dot_of_toLower {c : Char} (h : c.toLower = '.') : c = '.' := by
  unfold Char.toLower at h
  split at h
  · next hc =>
    have := congrArg (fun d : Char => d.val.toNat) h
    simp only [UInt32.le_iff_toNat_le, ge_iff_le] at hc
    simp only [↓Char.isValue, Char.reduceVal, UInt32.reduceSub, UInt32.toNat_add,
      Char.toNat_val, UInt32.reduceToNat, Nat.reducePow] at this hc
    simp only [Char.toNat] at this hc
    omega
  · exact h

/-- A word that does not start with `.` is not a directive in any case, such as `.end`. -/
theorem lower_ne_dot_cons {w r : List Char} (h : w.head? ≠ some '.') : lower w ≠ '.' :: r := by
  rcases w with _ | ⟨c, w⟩
  · simp [lower]
  · intro he
    exact h (by simpa using eq_dot_of_toLower (List.cons.inj he).1)

/-- **The framing reads back printed card lines**: the lines of words of cards `cs`, each a
line that `card` reads as its card and neither a comment nor `.end`, followed by `.end` and the
empty line after the last line break, are read as `cs`. -/
theorem readCards_print {α : Type} {card : List Char → List (List Char) → Except String α}
    {toWords : α → List (List Char)} :
    ∀ {cs : List α}, (∀ c ∈ cs, ∃ w ws, toWords c = w :: ws ∧ (∀ x ∈ w :: ws, IsWord x) ∧
        w.head? ≠ some '*' ∧ lower w ≠ ".end".toList ∧ card w ws = .ok c) →
      readCards card ((cs.map fun c => [' '].intercalate (toWords c)) ++
        [' '].intercalate [".end".toList] :: [[]]) = .ok cs
  | [], _ => by
    have h : words ([' '].intercalate [".end".toList]) = [".end".toList] := by decide
    simp only [List.map_nil, List.nil_append, readCards, h]
    rfl
  | c :: cs, hcs => by
    obtain ⟨w, ws, hc, hw, hs, he, hcard⟩ := hcs c List.mem_cons_self
    rw [List.map_cons, List.cons_append, readCards, hc, words_line hw,
      readCards_print fun d hd => hcs d (List.mem_cons_of_mem _ hd)]
    simp only [beq_iff_eq, hs, he, ↓reduceIte, hcard]

end Cslib.Electrical.Text
