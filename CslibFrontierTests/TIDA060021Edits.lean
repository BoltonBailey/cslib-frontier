/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
public import CslibFrontier.Languages.Electrical.NetlistEdit
public import CslibFrontier.Languages.Electrical.NetlistInstability
public import CslibFrontierTests.TIDA060021Board

/-! # TIDA-060021: is every filter part needed for the stop band?

The client of milestone 2 of #10482 for the TIDA-060021 board (#9374): for each of the filter
capacitors `C8`, `C9`, `C12`, `C13` and the resistors `R1`, `R2`, `R3`, `R5`, `R6`, `R8`, `R9` of
the flattened fourth-order board `boardText` of `CslibFrontierTests.TIDA060021Board` (#10362), and
each natural edit, the edited board is certified to fail or to pass the stop band. The edits are
those of `Cslib.Electrical.Text.Edit` (milestone 1): every capacitor is opened (none of the four
is a series element of the signal path, so none is shorted), and every resistor is opened and
shorted. Each edited board is the printed text `e.text boardParsed`, read by `parse`; its lines are
those of the board with the edit applied (`_lines`, from `Edit.toCards_of_parse_text`).

**The specification.** The `50 Ω` generator text `boardText` and the probe J3, against the two
stop-band readings of #10362 that the nominal board meets: on `[4.53 MHz, ∞)`, `‖H‖ ≤ 500 / 999`
(`40 dB` below Table 1's nominal gain at the op-amp output, `board_stopband_nominal`) and
`‖H‖ ≤ 1` (`40 dB` below it at J3). The reading relative to the DC gain is left out, since the
nominal board fails it (`board_stopband_violation`), and so is the text with an ideal source,
which fails `‖H‖ ≤ 500 / 999`. Neither leaves a necessity question to decide.

**The verdicts.** A failure is a violation witness (an exact frequency `f₀ ≥ 4.53 MHz` with the
gain above the level, #8991), a DC ambiguity certificate (#9648), or an instability certificate;
the last two show that `checkText` rejects the edited text with every certificate. A pass is the
full certificate: `checkText` accepts the edited text, and a gain check on `[4.53 MHz, ∞)` bounds
the gain of the checked realization below the level.

| edit | verdict | certificate | file |
|---|---|---|---|
| open `C8`, `C9`, `C12`, `C13` | fails both | gain `2.17`, `3.18`, `1.08`, `1.14` at `f₀` |
`TIDA060021EditsFail` |
| short `R3`, `R5`, `R6`, `R8` | fails both | gain `1.57`, `1.53`, `2.51`, `1.83` at `f₀` |
`TIDA060021EditsFail` |
| short `R9` | fails `500 / 999` (see below), passes `1` | gain `0.955` at `f₀`; `‖H‖ ≤ 0.95534` |
`TIDA060021EditsPass` |
| open `R1`, `R2` | passes both | `‖H‖ ≤ 0.42131`, `0.45575`; DC gain `8.7 · 10⁶`, `2.5 · 10⁶` |
`TIDA060021EditsPass` |
| open `R3`, `R6`, `R9` | passes both | `‖H‖ ≤ 1.0002 · 10⁻⁶`; DC gain `0` | `TIDA060021EditsPass` |
| open `R5`, `R8` | ill-posed | the DC reading at J3 is not determined | this file |
| short `R1`, `R2` | unstable | an unbounded trajectory (rate `10⁷ s⁻¹`) | this file |

Here `f₀ = 28462896 / (2π) Hz ≈ 4.530010 MHz`, and the gains are rounded (the certified
statements are against the levels).

**Findings.** Every capacitor is necessary, and shorting any of `R1`, `R2`, `R3`, `R5`, `R6`, `R8`
breaks the stop band (a violation of both readings, or instability). `R9` is necessary only for the
`500 / 999` level held fixed at J3: shorting it fails that level but meets `‖H‖ ≤ 1`, and opening it
passes both. That level is `40 dB` below nominal at the op-amp output only through the `R9`/`RLOAD`
divider `50 / 99.9`; with `R9` shorted, J3 is the op-amp output `voB` itself, where the level of the
same reading would be `1`, which the edit meets. Five resistors are redundant for the stop-band rows
alone: opening `R1` or `R2` (the DC feedback resistors) leaves a stable board within the stop band,
and opening `R3`, `R6` or `R9` cuts the signal path. These passes are certified; they show that the
stop-band rows do not express that the filter passes signal. Whether these parts are needed for the
board is not certified here: the certified DC gains of the edited boards (`8.7 · 10⁶`, `2.5 · 10⁶`
and `0`, against `44.56` nominal) are far from the nominal gain, but no pass-band row is checked for
them (#10362 certifies two pass-band readings of the nominal board, relative to its DC gain).

**Scope.** The nominal component values and the macromodel of `CslibFrontierTests.TIDA060021`,
as in #10362; no tolerances (milestone 3 of #10482), and only single edits.

## Kernel cost (`decide +kernel`, one thread)

Measured with `LEAN_NUM_THREADS=1`, in a run that shared the machine: printing and reading each
edited text with its `_lines` check, under 1 s per edit; the instability and DC ambiguity checks
1.3–5.9 s each. About 34 s of kernel time for the file (36 s wall, 3.0 GB).
-/

set_option linter.privateModule false

@[expose] public section

namespace CslibFrontierTests.TIDA060021Edits

open Set Matrix Real Filter Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-! ### The edits -/

/-- The board is printable, so its printed text reads back as the board (`parse_print`). -/
theorem boardParsed_isPrintable : boardParsed.isPrintable = true := by decide +kernel

/-- Open `C8`. -/
def openC8 : Edit := .«open» "C8".toList

/-- The netlist that the edited text of `openC8` describes (nodes numbered in order of
appearance). -/
abbrev openC8Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openC8` reads as `openC8Parsed`. -/
theorem openC8_parse : parse (openC8.text boardParsed) = .ok openC8Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openC8` produces the intended netlist**: the lines of `openC8Parsed` are those of the board
with `openC8` applied, and the edited text is its printed text. -/
theorem openC8_lines :
    toCards openC8Parsed = openC8.apply (toCards boardParsed) ∧
      openC8.text boardParsed = print openC8Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openC8_parse

/-- Open `C9`. -/
def openC9 : Edit := .«open» "C9".toList

/-- The netlist that the edited text of `openC9` describes (nodes numbered in order of
appearance). -/
abbrev openC9Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R1".toList, "R8".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `openC9` reads as `openC9Parsed`. -/
theorem openC9_parse : parse (openC9.text boardParsed) = .ok openC9Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openC9` produces the intended netlist**: the lines of `openC9Parsed` are those of the board
with `openC9` applied, and the edited text is its printed text. -/
theorem openC9_lines :
    toCards openC9Parsed = openC9.apply (toCards boardParsed) ∧
      openC9.text boardParsed = print openC9Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openC9_parse

/-- Open `C12`. -/
def openC12 : Edit := .«open» "C12".toList

/-- The netlist that the edited text of `openC12` describes (nodes numbered in order of
appearance). -/
abbrev openC12Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "R2".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openC12` reads as `openC12Parsed`. -/
theorem openC12_parse : parse (openC12.text boardParsed) = .ok openC12Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openC12` produces the intended netlist**: the lines of `openC12Parsed` are those of the board
with `openC12` applied, and the edited text is its printed text. -/
theorem openC12_lines :
    toCards openC12Parsed = openC12.apply (toCards boardParsed) ∧
      openC12.text boardParsed = print openC12Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openC12_parse

/-- Open `C13`. -/
def openC13 : Edit := .«open» "C13".toList

/-- The netlist that the edited text of `openC13` describes (nodes numbered in order of
appearance). -/
abbrev openC13Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openC13` reads as `openC13Parsed`. -/
theorem openC13_parse : parse (openC13.text boardParsed) = .ok openC13Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openC13` produces the intended netlist**: the lines of `openC13Parsed` are those of the board
with `openC13` applied, and the edited text is its printed text. -/
theorem openC13_lines :
    toCards openC13Parsed = openC13.apply (toCards boardParsed) ∧
      openC13.text boardParsed = print openC13Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openC13_parse

/-- Open `R1`. -/
def openR1 : Edit := .«open» "R1".toList

/-- The netlist that the edited text of `openR1` describes (nodes numbered in order of
appearance). -/
abbrev openR1Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 604⟩,
                 ⟨12, 13, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 12⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 13, .inductor (343/5000000000)⟩,
                 ⟨18, 13, .resistor (113/5)⟩,
                 ⟨13, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "inmB".toList, "voB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `openR1` reads as `openR1Parsed`. -/
theorem openR1_parse : parse (openR1.text boardParsed) = .ok openR1Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR1` produces the intended netlist**: the lines of `openR1Parsed` are those of the board
with `openR1` applied, and the edited text is its printed text. -/
theorem openR1_lines :
    toCards openR1Parsed = openR1.apply (toCards boardParsed) ∧
      openR1.text boardParsed = print openR1Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR1_parse

/-- Open `R2`. -/
def openR2 : Edit := .«open» "R2".toList

/-- The netlist that the edited text of `openR2` describes (nodes numbered in order of
appearance). -/
abbrev openR2Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 576⟩,
                 ⟨4, 5, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 4⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 5, .inductor (343/5000000000)⟩,
                 ⟨10, 5, .resistor (113/5)⟩,
                 ⟨5, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "inmA".toList, "voA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openR2` reads as `openR2Parsed`. -/
theorem openR2_parse : parse (openR2.text boardParsed) = .ok openR2Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR2` produces the intended netlist**: the lines of `openR2Parsed` are those of the board
with `openR2` applied, and the edited text is its printed text. -/
theorem openR2_lines :
    toCards openR2Parsed = openR2.apply (toCards boardParsed) ∧
      openR2.text boardParsed = print openR2Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR2_parse

/-- Open `R3`. -/
def openR3 : Edit := .«open» "R3".toList

/-- The netlist that the edited text of `openR3` describes (nodes numbered in order of
appearance). -/
abbrev openR3Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "C12".toList, "R2".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openR3` reads as `openR3Parsed`. -/
theorem openR3_parse : parse (openR3.text boardParsed) = .ok openR3Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR3` produces the intended netlist**: the lines of `openR3Parsed` are those of the board
with `openR3` applied, and the edited text is its printed text. -/
theorem openR3_lines :
    toCards openR3Parsed = openR3.apply (toCards boardParsed) ∧
      openR3.text boardParsed = print openR3Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR3_parse

/-- Open `R5`. -/
def openR5 : Edit := .«open» "R5".toList

/-- The netlist that the edited text of `openR5` describes (nodes numbered in order of
appearance). -/
abbrev openR5Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `openR5` reads as `openR5Parsed`. -/
theorem openR5_parse : parse (openR5.text boardParsed) = .ok openR5Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR5` produces the intended netlist**: the lines of `openR5Parsed` are those of the board
with `openR5` applied, and the edited text is its printed text. -/
theorem openR5_lines :
    toCards openR5Parsed = openR5.apply (toCards boardParsed) ∧
      openR5.text boardParsed = print openR5Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR5_parse

/-- Open `R6`. -/
def openR6 : Edit := .«open» "R6".toList

/-- The netlist that the edited text of `openR6` describes (nodes numbered in order of
appearance). -/
abbrev openR6Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "C13".toList,
    "R1".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `openR6` reads as `openR6Parsed`. -/
theorem openR6_parse : parse (openR6.text boardParsed) = .ok openR6Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR6` produces the intended netlist**: the lines of `openR6Parsed` are those of the board
with `openR6` applied, and the edited text is its printed text. -/
theorem openR6_lines :
    toCards openR6Parsed = openR6.apply (toCards boardParsed) ∧
      openR6.text boardParsed = print openR6Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR6_parse

/-- Open `R8`. -/
def openR8 : Edit := .«open» "R8".toList

/-- The netlist that the edited text of `openR8` describes (nodes numbered in order of
appearance). -/
abbrev openR8Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 19, .resistor (499/10)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R1".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `openR8` reads as `openR8Parsed`. -/
theorem openR8_parse : parse (openR8.text boardParsed) = .ok openR8Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR8` produces the intended netlist**: the lines of `openR8Parsed` are those of the board
with `openR8` applied, and the edited text is its printed text. -/
theorem openR8_lines :
    toCards openR8Parsed = openR8.apply (toCards boardParsed) ∧
      openR8.text boardParsed = print openR8Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR8_parse

/-- Open `R9`. -/
def openR9 : Edit := .«open» "R9".toList

/-- The netlist that the edited text of `openR9` describes (nodes numbered in order of
appearance). -/
abbrev openR9Parsed : ParsedNetlist where
  netlist := { nodes := 19, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨19, 0, .resistor 50⟩] }
  probes := [.voltage 19 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R1".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList,
    "EXB".toList, "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList,
    "RLB".toList, "RLOAD".toList]

/-- The edited text of `openR9` reads as `openR9Parsed`. -/
theorem openR9_parse : parse (openR9.text boardParsed) = .ok openR9Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`openR9` produces the intended netlist**: the lines of `openR9Parsed` are those of the board
with `openR9` applied, and the edited text is its printed text. -/
theorem openR9_lines :
    toCards openR9Parsed = openR9.apply (toCards boardParsed) ∧
      openR9.text boardParsed = print openR9Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) openR9_parse

/-- Short `R1`. -/
def shortR1 : Edit := .short "R1".toList

/-- The netlist that the edited text of `shortR1` describes (nodes numbered in order of
appearance). -/
abbrev shortR1Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 604⟩,
                 ⟨12, 11, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 12⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 11, .inductor (343/5000000000)⟩,
                 ⟨17, 11, .resistor (113/5)⟩,
                 ⟨11, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "inmB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `shortR1` reads as `shortR1Parsed`. -/
theorem shortR1_parse : parse (shortR1.text boardParsed) = .ok shortR1Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR1` produces the intended netlist**: the lines of `shortR1Parsed` are those of the board
with `shortR1` applied, and the edited text is its printed text. -/
theorem shortR1_lines :
    toCards shortR1Parsed = shortR1.apply (toCards boardParsed) ∧
      shortR1.text boardParsed = print shortR1Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR1_parse

/-- Short `R2`. -/
def shortR2 : Edit := .short "R2".toList

/-- The netlist that the edited text of `shortR2` describes (nodes numbered in order of
appearance). -/
abbrev shortR2Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 576⟩,
                 ⟨4, 3, .capacitor (1/100000000000)⟩,
                 ⟨0, 5, .vccs (1/1000) 0 4⟩,
                 ⟨5, 0, .resistor 1000000000⟩,
                 ⟨5, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor 1000⟩,
                 ⟨7, 0, .capacitor (67/40000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (63/25)⟩,
                 ⟨9, 3, .inductor (343/5000000000)⟩,
                 ⟨9, 3, .resistor (113/5)⟩,
                 ⟨3, 10, .resistor 732⟩,
                 ⟨10, 0, .capacitor (27/100000000000)⟩,
                 ⟨10, 11, .resistor 3650⟩,
                 ⟨10, 12, .resistor 604⟩,
                 ⟨12, 11, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 12⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 11, .inductor (343/5000000000)⟩,
                 ⟨17, 11, .resistor (113/5)⟩,
                 ⟨11, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "inmA".toList, "pA".toList, "aA".toList,
    "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `shortR2` reads as `shortR2Parsed`. -/
theorem shortR2_parse : parse (shortR2.text boardParsed) = .ok shortR2Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR2` produces the intended netlist**: the lines of `shortR2Parsed` are those of the board
with `shortR2` applied, and the edited text is its printed text. -/
theorem shortR2_lines :
    toCards shortR2Parsed = shortR2.apply (toCards boardParsed) ∧
      shortR2.text boardParsed = print shortR2Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR2_parse

/-- Short `R3`. -/
def shortR3 : Edit := .short "R3".toList

/-- The netlist that the edited text of `shortR3` describes (nodes numbered in order of
appearance). -/
abbrev shortR3Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 0, .capacitor (27/100000000000)⟩,
                 ⟨2, 3, .resistor 8250⟩,
                 ⟨2, 4, .resistor 576⟩,
                 ⟨4, 3, .capacitor (1/100000000000)⟩,
                 ⟨0, 5, .vccs (1/1000) 0 4⟩,
                 ⟨5, 0, .resistor 1000000000⟩,
                 ⟨5, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor 1000⟩,
                 ⟨7, 0, .capacitor (67/40000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (63/25)⟩,
                 ⟨9, 3, .inductor (343/5000000000)⟩,
                 ⟨9, 3, .resistor (113/5)⟩,
                 ⟨3, 10, .resistor 732⟩,
                 ⟨10, 0, .capacitor (27/100000000000)⟩,
                 ⟨10, 11, .resistor 3650⟩,
                 ⟨10, 12, .resistor 604⟩,
                 ⟨12, 11, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 12⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 11, .inductor (343/5000000000)⟩,
                 ⟨17, 11, .resistor (113/5)⟩,
                 ⟨11, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "voA".toList, "inmA".toList, "pA".toList, "aA".toList,
    "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "C12".toList, "R2".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `shortR3` reads as `shortR3Parsed`. -/
theorem shortR3_parse : parse (shortR3.text boardParsed) = .ok shortR3Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR3` produces the intended netlist**: the lines of `shortR3Parsed` are those of the board
with `shortR3` applied, and the edited text is its printed text. -/
theorem shortR3_lines :
    toCards shortR3Parsed = shortR3.apply (toCards boardParsed) ∧
      shortR3.text boardParsed = print shortR3Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR3_parse

/-- Short `R5`. -/
def shortR5 : Edit := .short "R5".toList

/-- The netlist that the edited text of `shortR5` describes (nodes numbered in order of
appearance). -/
abbrev shortR5Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 5, .vccs (1/1000) 0 3⟩,
                 ⟨5, 0, .resistor 1000000000⟩,
                 ⟨5, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor 1000⟩,
                 ⟨7, 0, .capacitor (67/40000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (63/25)⟩,
                 ⟨9, 4, .inductor (343/5000000000)⟩,
                 ⟨9, 4, .resistor (113/5)⟩,
                 ⟨4, 10, .resistor 732⟩,
                 ⟨10, 0, .capacitor (27/100000000000)⟩,
                 ⟨10, 11, .resistor 3650⟩,
                 ⟨10, 12, .resistor 604⟩,
                 ⟨12, 11, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 12⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 11, .inductor (343/5000000000)⟩,
                 ⟨17, 11, .resistor (113/5)⟩,
                 ⟨11, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "pA".toList, "aA".toList,
    "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList, "C13".toList, "R1".toList,
    "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList,
    "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "R9".toList,
    "RLOAD".toList]

/-- The edited text of `shortR5` reads as `shortR5Parsed`. -/
theorem shortR5_parse : parse (shortR5.text boardParsed) = .ok shortR5Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR5` produces the intended netlist**: the lines of `shortR5Parsed` are those of the board
with `shortR5` applied, and the edited text is its printed text. -/
theorem shortR5_lines :
    toCards shortR5Parsed = shortR5.apply (toCards boardParsed) ∧
      shortR5.text boardParsed = print shortR5Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR5_parse

/-- Short `R6`. -/
def shortR6 : Edit := .short "R6".toList

/-- The netlist that the edited text of `shortR6` describes (nodes numbered in order of
appearance). -/
abbrev shortR6Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 0, .capacitor (27/100000000000)⟩,
                 ⟨4, 11, .resistor 3650⟩,
                 ⟨4, 12, .resistor 604⟩,
                 ⟨12, 11, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 12⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 11, .inductor (343/5000000000)⟩,
                 ⟨17, 11, .resistor (113/5)⟩,
                 ⟨11, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "voB".toList, "inmB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "C13".toList,
    "R1".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `shortR6` reads as `shortR6Parsed`. -/
theorem shortR6_parse : parse (shortR6.text boardParsed) = .ok shortR6Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR6` produces the intended netlist**: the lines of `shortR6Parsed` are those of the board
with `shortR6` applied, and the edited text is its printed text. -/
theorem shortR6_lines :
    toCards shortR6Parsed = shortR6.apply (toCards boardParsed) ∧
      shortR6.text boardParsed = print shortR6Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR6_parse

/-- Short `R8`. -/
def shortR8 : Edit := .short "R8".toList

/-- The netlist that the edited text of `shortR8` describes (nodes numbered in order of
appearance). -/
abbrev shortR8Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 13, .vccs (1/1000) 0 11⟩,
                 ⟨13, 0, .resistor 1000000000⟩,
                 ⟨13, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨14, 0, .vcvs 1 13 0⟩,
                 ⟨14, 15, .resistor 1000⟩,
                 ⟨15, 0, .capacitor (67/40000000000000)⟩,
                 ⟨16, 0, .vcvs 1 15 0⟩,
                 ⟨16, 17, .resistor (63/25)⟩,
                 ⟨17, 12, .inductor (343/5000000000)⟩,
                 ⟨17, 12, .resistor (113/5)⟩,
                 ⟨12, 18, .resistor (499/10)⟩,
                 ⟨18, 0, .resistor 50⟩] }
  probes := [.voltage 18 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "pB".toList,
    "aB".toList, "qB".toList, "eB".toList, "zB".toList, "out".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R1".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList,
    "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList,
    "R9".toList, "RLOAD".toList]

/-- The edited text of `shortR8` reads as `shortR8Parsed`. -/
theorem shortR8_parse : parse (shortR8.text boardParsed) = .ok shortR8Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR8` produces the intended netlist**: the lines of `shortR8Parsed` are those of the board
with `shortR8` applied, and the edited text is its printed text. -/
theorem shortR8_lines :
    toCards shortR8Parsed = shortR8.apply (toCards boardParsed) ∧
      shortR8.text boardParsed = print shortR8Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR8_parse

/-- Short `R9`. -/
def shortR9 : Edit := .short "R9".toList

/-- The netlist that the edited text of `shortR9` describes (nodes numbered in order of
appearance). -/
abbrev shortR9Parsed : ParsedNetlist where
  netlist := { nodes := 18, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 50⟩,
                 ⟨2, 3, .resistor 412⟩,
                 ⟨3, 0, .capacitor (27/100000000000)⟩,
                 ⟨3, 4, .resistor 8250⟩,
                 ⟨3, 5, .resistor 576⟩,
                 ⟨5, 4, .capacitor (1/100000000000)⟩,
                 ⟨0, 6, .vccs (1/1000) 0 5⟩,
                 ⟨6, 0, .resistor 1000000000⟩,
                 ⟨6, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨7, 0, .vcvs 1 6 0⟩,
                 ⟨7, 8, .resistor 1000⟩,
                 ⟨8, 0, .capacitor (67/40000000000000)⟩,
                 ⟨9, 0, .vcvs 1 8 0⟩,
                 ⟨9, 10, .resistor (63/25)⟩,
                 ⟨10, 4, .inductor (343/5000000000)⟩,
                 ⟨10, 4, .resistor (113/5)⟩,
                 ⟨4, 11, .resistor 732⟩,
                 ⟨11, 0, .capacitor (27/100000000000)⟩,
                 ⟨11, 12, .resistor 3650⟩,
                 ⟨11, 13, .resistor 604⟩,
                 ⟨13, 12, .capacitor (1/100000000000)⟩,
                 ⟨0, 14, .vccs (1/1000) 0 13⟩,
                 ⟨14, 0, .resistor 1000000000⟩,
                 ⟨14, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨15, 0, .vcvs 1 14 0⟩,
                 ⟨15, 16, .resistor 1000⟩,
                 ⟨16, 0, .capacitor (67/40000000000000)⟩,
                 ⟨17, 0, .vcvs 1 16 0⟩,
                 ⟨17, 18, .resistor (63/25)⟩,
                 ⟨18, 12, .inductor (343/5000000000)⟩,
                 ⟨18, 12, .resistor (113/5)⟩,
                 ⟨12, 0, .resistor 50⟩] }
  probes := [.voltage 12 0]
  nodeNames := ["vs".toList, "vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList,
    "aA".toList, "qA".toList, "eA".toList, "zA".toList, "nB".toList, "voB".toList, "inmB".toList,
    "pB".toList, "aB".toList, "qB".toList, "eB".toList, "zB".toList]
  branchNames := ["V1".toList, "RS".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList,
    "C8".toList, "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList,
    "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "R6".toList,
    "C13".toList, "R1".toList, "R8".toList, "C9".toList, "GB".toList, "RPB".toList, "CPB".toList,
    "EXB".toList, "RXB".toList, "CXB".toList, "EB".toList, "ROB".toList, "LOB".toList,
    "RLB".toList, "RLOAD".toList]

/-- The edited text of `shortR9` reads as `shortR9Parsed`. -/
theorem shortR9_parse : parse (shortR9.text boardParsed) = .ok shortR9Parsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`shortR9` produces the intended netlist**: the lines of `shortR9Parsed` are those of the board
with `shortR9` applied, and the edited text is its printed text. -/
theorem shortR9_lines :
    toCards shortR9Parsed = shortR9.apply (toCards boardParsed) ∧
      shortR9.text boardParsed = print shortR9Parsed :=
  Edit.toCards_of_parse_text (by decide +kernel) shortR9_parse

/-! ### Checked realizations as rational models

Shared by the passing and failing edits (`CslibFrontierTests.TIDA060021EditsPass`,
`CslibFrontierTests.TIDA060021EditsFail`): each states its rows and numeric checks as data. -/

/-- **A checked realization is a rational model** `G` that has the state matrix of the
certificate, once `eqSparse` identifies the computed input, output and feedthrough rows with the
rows of `G`. -/
theorem sparseRealization_eq_toSystem {P : ParsedNetlist} {cert : NetlistCert}
    {G : RatLTI cert.dec.k P.netlist.inputs P.probes.length} (hA : G.A = cert.dec.A)
    (h : eqSparse cert.real.B (sparseOfRows G.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows cert.dec (P.netlist.probeSparse P.probes))
          (sparseOfRows G.C) = true ∧
      eqSparse (cert.real.feedthroughRows cert.dec (P.netlist.probeSparse P.probes))
          (sparseOfRows G.D) = true) :
    P.netlist.sparseRealization cert.dec cert.real P.probes = G.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse h.1,
    realOfSparse_eq_of_eqSparse h.2.1, realOfSparse_eq_of_eqSparse h.2.2,
    realOfSparse_sparseOfRows, hA]

/-- **The DC gain of a single-input, single-output rational model**: if `RatLTI.dcCheck`
accepts `G` and its DC gain is `[[g]]`, then `‖H 0‖ = |g|`. -/
theorem norm_hzGain_zero {n : ℕ} {G : RatLTI n 1 1} {g : ℚ} (hdc : G.dcCheck = true)
    (hg : G.dcGain = [[g]]) : ‖hzGain G.toSystem 0 0‖ = |(g : ℝ)| := by
  have h : hzGain G.toSystem 0 0 = ((g : ℝ) : ℂ) := by
    simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [G.transferFunction_zero_eq hdc, hg]
    norm_num [Mathlib.Tactic.Matrix.ofLists_apply, Mathlib.Tactic.Matrix.ofList_apply]
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-! ### The stop band with an upper bound -/

/-- The stop band `[4.53 MHz, ∞)` with the upper gain bound `hi`. -/
def stopBand (hi : ℚ) : GainBand := ⟨4530000, none, 0, hi⟩

/-- **An upper gain check on the stop band bounds the gain**: if `RatLTI.gainLe` accepts
`hi²` on the widened band `(stopBand hi).toFreqBand`, then `‖H (2π f i)‖ ≤ hi` for
`f ≥ 4.53 MHz`. -/
theorem norm_le_of_stopBand {n : ℕ} {G : RatLTI n 1 1} {hi : ℚ} (hhi : 0 ≤ hi)
    (h : G.gainLe 0 0 (stopBand hi).toFreqBand (hi ^ 2) = true) {f : ℝ} (hf : 4530000 ≤ f) :
    ‖hzGain G.toSystem 0 f‖ ≤ hi :=
  G.norm_le_of_gainLe hhi h
    (GainBand.mem_toFreqBand (by norm_num [stopBand]) ⟨by simpa [stopBand] using hf,
      by simp [stopBand]⟩)

/-! ### Ill-posed edits: opening `R5` or `R8`

Without `R5` (or `R8`) the inverting input of the op-amp is connected only through `C8` (`C9`),
which is open at DC: the DC equations of the edited board leave its potential free, and with it
the reading at J3. An ambiguity certificate (#9648) exhibits a DC solution and a null direction of
the DC equations that moves the reading, so every real number is the J3 reading of some operating
point with zero input, and `checkText` rejects the edited text with every certificate
(`checkText_eq_false_of_checkDCAmbiguity`). -/

/-- The DC ambiguity certificate of `openR5`: the operating point `0` (the generator is at `0 V`)
and a null direction of the DC equations that moves the reading at J3 (untrusted generator). -/
def openR5Amb : DCAmbiguityCert where
  point := List.replicate 52 0
  direction := [0, -2539140592228750000000000, -23461659072193650000000000,
    -442419856789937400000000000, 444070906437281049000, -444070906437281049000000000,
    -444070906437281049000000000, -444070906437281049000000000, -444070906437281049000000000,
    -442419856789937400000000000, -2263212725400000000000, 2206041748476924600000000000,
    -2263212725400000000000, 2263212725400000000000000000, 2263212725400000000000000000,
    2263212725400000000000000000, 2263212725400000000000000000, 2206041748476924600000000000,
    1104124999237700000000000000, -50782811844575000000000, 50782811844575000000000,
    50782811844575000000000, 0, 50782811844575000000000, 0, -444070906437281049,
    -444070906437281049, 0, 0, 0, 0, 655178431485575000000000, -655178431485575000000000,
    -655178431485575000000000, 0, -604395619641000000000000, 0, -604395619641000000000000, 0, 0,
    2263212725400000000, 2263212725400000000, 0, 0, 0, 0, -22686895604395000000000000,
    22686895604395000000000000, 22686895604395000000000000, 0, 22082499984754000000000000,
    22082499984754000000000000]

/-- The edited board `openR5` is well formed. -/
theorem openR5_wellFormed : openR5Parsed.netlist.check = true := by decide +kernel

/-- The ambiguity certificate is accepted for the DC equations of `openR5` with zero input and the
probe J3 (node `19`). -/
theorem openR5_ambiguous :
    openR5Parsed.netlist.checkDCAmbiguity (List.replicate openR5Parsed.netlist.inputs 0)
      (.voltage 19 0) openR5Amb = true := by
  decide +kernel

/-- **Opening `R5` leaves the DC reading at J3 undetermined**: every real number is the J3
voltage of some operating point of the edited board with zero input. -/
theorem openR5_dc_undetermined (y : ℝ) :
    ∃ φ₀ i₀, openR5Parsed.netlist.IsTrajectoryOn
      (fun _ => realOfList openR5Parsed.netlist.inputs
        (List.replicate openR5Parsed.netlist.inputs 0)) (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      (Probe.voltage 19 0).eval φ₀ i₀ = y :=
  Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity openR5_wellFormed openR5_ambiguous
    (uniqueDiffOn_Ici 0) y

/-- **No stability certificate exists for `openR5`**: `checkText` rejects its edited text with every
certificate. -/
theorem openR5_rejected (cert : NetlistCert) : checkText (openR5.text boardParsed) cert = false :=
  checkText_eq_false_of_checkDCAmbiguity openR5_parse openR5_wellFormed openR5_ambiguous cert

/-- The DC ambiguity certificate of `openR8`: the operating point `0` (the generator is at `0 V`)
and a null direction of the DC equations that moves the reading at J3 (untrusted generator). -/
def openR8Amb : DCAmbiguityCert where
  point := List.replicate 52 0
  direction := [0, 26223750000000000, 242307450000000000, 4569226200000000000, 242307450000000000,
    -242307450000000000000000, -242307450000000000000000, -242307450000000000000000,
    -242307450000000000000000, 4569226200000000000, 70385877204561900000000000,
    421353684744145650000000000, -432224738361843147000, 432224738361843147000000000,
    432224738361843147000000000, 432224738361843147000000000, 432224738361843147000000000,
    421353684744145650000000000, 210887730102175000000000000, 524475000000000, -524475000000000,
    -524475000000000, 0, -524475000000000, 0, 0, -242307450000000, -242307450000000, 0, 0, 0, 0,
    96155563185000000000000, -96155563185000000000000, -96155563185000000000000, 0,
    -96155563709475000000000, 0, -96155563709475000000000, 0, 432224738361843147,
    432224738361843147, 0, 0, 0, 0, -4313910165752975000000000, 4313910165752975000000000,
    4313910165752975000000000, 0, 4217754602043500000000000, 4217754602043500000000000]

/-- The edited board `openR8` is well formed. -/
theorem openR8_wellFormed : openR8Parsed.netlist.check = true := by decide +kernel

/-- The ambiguity certificate is accepted for the DC equations of `openR8` with zero input and the
probe J3 (node `19`). -/
theorem openR8_ambiguous :
    openR8Parsed.netlist.checkDCAmbiguity (List.replicate openR8Parsed.netlist.inputs 0)
      (.voltage 19 0) openR8Amb = true := by
  decide +kernel

/-- **Opening `R8` leaves the DC reading at J3 undetermined**: every real number is the J3
voltage of some operating point of the edited board with zero input. -/
theorem openR8_dc_undetermined (y : ℝ) :
    ∃ φ₀ i₀, openR8Parsed.netlist.IsTrajectoryOn
      (fun _ => realOfList openR8Parsed.netlist.inputs
        (List.replicate openR8Parsed.netlist.inputs 0)) (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      (Probe.voltage 19 0).eval φ₀ i₀ = y :=
  Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity openR8_wellFormed openR8_ambiguous
    (uniqueDiffOn_Ici 0) y

/-- **No stability certificate exists for `openR8`**: `checkText` rejects its edited text with every
certificate. -/
theorem openR8_rejected (cert : NetlistCert) : checkText (openR8.text boardParsed) cert = false :=
  checkText_eq_false_of_checkDCAmbiguity openR8_parse openR8_wellFormed openR8_ambiguous cert

/-! ### Unstable edits: shorting `R1` or `R2`

Shorting the feedback resistor `R1` (`R2`) ties the inverting node of the MFB stage to the
op-amp output; the edited board has a decoupling but its reduced state matrix has eigenvalues in
the right half-plane (numerically about `2.9 · 10⁷ s⁻¹` and `3.8 · 10⁷ s⁻¹`, untrusted). An
instability certificate with the rate `ε = 10⁷ s⁻¹` is accepted against the edited text, so
some trajectory with zero input is unbounded, and `checkText` rejects the edited text with every
certificate (`checkInstabilityText_eq_false_of_checkText`). -/

/-- The instability certificate of `shortR1`. -/
def shortR1Inst : NetlistInstabilityCert where
  dec := {
    k := 10
    r := 41
    T := [[(27, 1)], [(41, 1)], [(33, 1)], [(47, 1)], [(30, 1)], [(44, 1)], [(21, 1)], [(36, 1)],
    [(24, 1)], [(38, 1)], [(26, 1)], [(40, 1)], [(37, 1)], [(0, 1)], [(2, 1)], [(5, 1)], [(6,
    1)], [(7, 1)], [(29, 1)], [(8, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(43, 1)], [(15, 1)], [(18, 1)], [(25, 1)], [(28, 1)], [(31, 1)], [(39, 1)], [(42, 1)], [(45,
    1)], [(22, 1)], [(23, 1)], [(35, 1)], [(20, 1)], [(49, 1)], [(48, 1)], [(19, 1)], [(1, 1)],
    [(32, 1)], [(46, 1)], [(16, 1)], [(50, 1)], [(17, 1)], [(9, 1)], [(34, 1)], [(3, 1)], [(4, 1)]]
    Tᵢ := [[(13, 1)], [(41, 1)], [(14, 1)], [(49, 1)], [(50, 1)], [(15, 1)], [(16, 1)], [(17,
    1)], [(19, 1)], [(47, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(26, 1)],
    [(44, 1)], [(46, 1)], [(27, 1)], [(40, 1)], [(37, 1)], [(6, 1)], [(34, 1)], [(35, 1)], [(8,
    1)], [(28, 1)], [(10, 1)], [(0, 1)], [(29, 1)], [(18, 1)], [(4, 1)], [(30, 1)], [(42, 1)],
    [(2, 1)], [(48, 1)], [(36, 1)], [(7, 1)], [(12, 1)], [(9, 1)], [(31, 1)], [(11, 1)], [(1,
    1)], [(32, 1)], [(25, 1)], [(5, 1)], [(33, 1)], [(43, 1)], [(3, 1)], [(39, 1)], [(38, 1)],
    [(45, 1)]]
    U := [[(27, 1)], [(41, 1)], [(6, 1)], [(8, 1), (49, 1)], [(49, 1)], [(0, 1)], [(29, 1)], [(4,
    1)], [(30, 1)], [(47, 1)], [(7, 1)], [(9, 1)], [(1, 1)], [(32, 1)], [(5, 1)], [(33, 1)],
    [(44, 1)], [(46, 1)], [(13, 1)], [(40, 1)], [(37, 1)], [(14, 1)], [(34, 1)], [(35, 1)], [(50,
    1)], [(28, 1)], [(10, 1)], [(15, 1)], [(16, 1)], [(18, 1)], [(17, 1)], [(19, 1)], [(42, 1)],
    [(2, 1)], [(48, 1)], [(36, 1)], [(20, 1)], [(12, 1)], [(21, 1)], [(31, 1)], [(11, 1)], [(22,
    1)], [(23, 1)], [(25, 1)], [(24, 1)], [(26, 1)], [(43, 1)], [(3, 1)], [(39, 1)], [(38, 1)],
    [(45, 1)]]
    Uᵢ := [[(5, 1)], [(12, 1)], [(33, 1)], [(47, 1)], [(7, 1)], [(14, 1)], [(2, 1)], [(10, 1)],
    [(3, 1), (4, (-1))], [(11, 1)], [(26, 1)], [(40, 1)], [(37, 1)], [(18, 1)], [(21, 1)], [(27,
    1)], [(28, 1)], [(30, 1)], [(29, 1)], [(31, 1)], [(36, 1)], [(38, 1)], [(41, 1)], [(42, 1)],
    [(44, 1)], [(43, 1)], [(45, 1)], [(0, 1)], [(25, 1)], [(6, 1)], [(8, 1)], [(39, 1)], [(13,
    1)], [(15, 1)], [(22, 1)], [(23, 1)], [(35, 1)], [(20, 1)], [(49, 1)], [(48, 1)], [(19, 1)],
    [(1, 1)], [(32, 1)], [(46, 1)], [(16, 1)], [(50, 1)], [(17, 1)], [(9, 1)], [(34, 1)], [(4,
    1)], [(24, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(7, (-1/27 : ℚ)), (9, 1)]]
    UE := [[(0, (1137/500000000000000 : ℚ))], [(1, (1137/500000000000000 : ℚ))], [(2,
    (343/5000000000 : ℚ))], [(3, (343/5000000000 : ℚ))], [(4, (67/40000000000000 : ℚ))], [(5,
    (67/40000000000000 : ℚ))], [(6, (27/100000000000 : ℚ))], [(7, (27/100000000000 : ℚ))], [(8,
    (-1/100000000000 : ℚ))], [(9, (1/100000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(0, (1/1000000000 : ℚ)), (5, 1)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(2, (1/604 : ℚ)), (10, 1)], [(2, (-1/604 : ℚ)), (11,
    1)], [(1, (1/1000000000 : ℚ)), (12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17,
    1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25, 1)],
    [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(17, (-1)), (30, 1)], [(27, (1/412 : ℚ)), (30,
    (-1/50 : ℚ)), (31, 1)], [(20, (-1)), (32, 1)], [(23, (-1)), (33, 1)], [(29, (5/113 : ℚ)),
    (33, (-25/63 : ℚ)), (34, 1)], [(35, 1)], [(28, (-10/499 : ℚ)), (35, (1/50 : ℚ)), (36, 1)],
    [(32, (-25/63 : ℚ)), (37, 1)], [(37, (-63/25 : ℚ)), (38, 1)], [(24, (-1/8250 : ℚ)), (26,
    (1/732 : ℚ)), (38, (-25/628 : ℚ)), (39, 1)], [(25, (-1/576 : ℚ)), (39,
    (13168375/313231392 : ℚ)), (40, 1)]]
    UF := [[(0, (-1000000000))], [(1, (-1000000000))], [(2, (-604))], [(3, (-1)), (30, (-1))],
    [(4, (-1)), (24, (-1)), (25, (-1)), (27, 1)], [(5, (-1)), (18, 1)], [(6, (-1)), (8, (-1))],
    [(7, (-1)), (8, 1)], [(8, (-1000)), (19, 1)], [(9, (-1)), (32, (-1))], [(10, (-1)), (11, 1),
    (26, 1), (28, (-1)), (29, 1)], [(11, (-1))], [(12, (-1)), (21, 1)], [(13, (-1)), (15, (-1))],
    [(14, (-1)), (15, 1)], [(15, (-1000)), (22, 1)], [(16, (-1)), (33, (-1))], [(17, (-1))],
    [(18, (-1)), (39, (-1/1000 : ℚ))], [(19, (-1))], [(20, (-1))], [(21, (-1))], [(22, (-1))],
    [(23, (-1))], [(24, (-8250)), (39, (-1))], [(25, (-576)), (39, (-1))], [(26, (-732)), (39,
    1)], [(27, (-412)), (31, 1)], [(28, (-499/10 : ℚ)), (36, (-1))], [(29, (-113/5 : ℚ)), (34,
    1)], [(30, (-50)), (31, (-1))], [(31, (-231/10300 : ℚ))], [(32, (-63/25 : ℚ)), (37, (-1))],
    [(33, (-63/25 : ℚ)), (34, (-1))], [(34, (-3140/7119 : ℚ))], [(35, (-50)), (36, 1)], [(36,
    (-999/24950 : ℚ))], [(37, (-25/63 : ℚ)), (38, (-1))], [(38, (-628/25 : ℚ)), (39, (-1))],
    [(39, (-1087609/26336750 : ℚ)), (40, 1)], [(40, (-326399767/313231392 : ℚ))]]
    K := [[(0, (-1/1000000000 : ℚ))], [(1, (-1/1000000000 : ℚ))], [(7, (-1/604 : ℚ)), (9,
    (1/604 : ℚ))], [(6, (-1/462 : ℚ))], [(2, (-50698015/1305599068 : ℚ)), (4,
    (-2243275/1305599068 : ℚ)), (6, (594389489/150796692354 : ℚ)), (7, (-230947/3916797204 : ℚ)),
    (8, (1626625/979199301 : ℚ))], [(0, (1/1000000000 : ℚ)), (2, (6824070/326399767 : ℚ)), (4,
    (301950/326399767 : ℚ)), (6, (14087767/326399767000 : ℚ)), (7, (10362/326399767 : ℚ)), (8,
    (-39153924/40799970875 : ℚ))], [(0, (1/1000 : ℚ)), (4, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ)),
    (4, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (4, (1/1000 : ℚ))], [(2, (87988015/1305599068 : ℚ)),
    (4, (3893275/1305599068 : ℚ)), (6, (-2243275/1305599068 : ℚ)), (7, (-412500/326399767 : ℚ)),
    (8, (-2096875/1305599068 : ℚ))], [(2, (-9322500/326399767 : ℚ)), (3, (-565/628 : ℚ)), (4,
    (-412500/326399767 : ℚ)), (5, (-25/628 : ℚ)), (6, (-230947/3916797204 : ℚ)), (7,
    (2618122451923/51193518655581 : ℚ)), (8, (-215875/3916797204 : ℚ))], [(7, (-1/604 : ℚ)), (9,
    (1/604 : ℚ))], [(1, (1/1000000000 : ℚ)), (9, (1/1000 : ℚ))], [(1, (1/1000 : ℚ)), (5,
    (-1/1000 : ℚ))], [(1, (-1/1000 : ℚ)), (5, (1/1000 : ℚ))], [(1, (-1/1000 : ℚ)), (5,
    (1/1000 : ℚ))], [(3, (565/628 : ℚ)), (5, (25/628 : ℚ)), (7, (-25/628 : ℚ))], [], [(2,
    (6824070/326399767 : ℚ)), (4, (301950/326399767 : ℚ)), (6, (14087767/326399767000 : ℚ)), (7,
    (10362/326399767 : ℚ)), (8, (-39153924/40799970875 : ℚ))], [(0, (-1))], [(4, (-1))], [(9,
    (1/1000 : ℚ))], [(1, (-1))], [(5, (-1))], [(2, (827160/326399767 : ℚ)), (4,
    (36600/326399767 : ℚ)), (6, (-37856/326399767 : ℚ)), (7, (1256/326399767 : ℚ)), (8,
    (9577/1958398602 : ℚ))], [(2, (47389375/1305599068 : ℚ)), (4, (2096875/1305599068 : ℚ)), (6,
    (-1626625/979199301 : ℚ)), (7, (215875/3916797204 : ℚ)), (8, (-1087609/652799534 : ℚ))], [(2,
    (-9322500/326399767 : ℚ)), (4, (-412500/326399767 : ℚ)), (6, (-230947/3916797204 : ℚ)), (7,
    (5180947/3916797204 : ℚ)), (8, (-215875/3916797204 : ℚ))], [(6, (1/462 : ℚ))], [(7,
    (-10/999 : ℚ))], [(3, (63/628 : ℚ)), (5, (-25/628 : ℚ)), (7, (25/628 : ℚ))], [(6,
    (1/462 : ℚ))], [(6, (-25/231 : ℚ))], [(2, (-87988015/1305599068 : ℚ)), (4,
    (-3893275/1305599068 : ℚ)), (6, (2243275/1305599068 : ℚ)), (7, (412500/326399767 : ℚ)), (8,
    (2096875/1305599068 : ℚ))], [(3, (-565/628 : ℚ)), (5, (-25/628 : ℚ)), (7, (25/628 : ℚ))],
    [(3, (7119/3140 : ℚ)), (5, (-565/628 : ℚ)), (7, (-63/628 : ℚ))], [(7, (-10/999 : ℚ))], [(7,
    (-500/999 : ℚ))], [(2, (1108648989/6527995340 : ℚ)), (4, (-1295788015/1305599068 : ℚ)), (6,
    (-5653053/1305599068 : ℚ)), (7, (-1039500/326399767 : ℚ)), (8, (-5284125/1305599068 : ℚ))],
    [(2, (1217611053/1305599068 : ℚ)), (4, (-3893275/1305599068 : ℚ)), (6,
    (2243275/1305599068 : ℚ)), (7, (412500/326399767 : ℚ)), (8, (2096875/1305599068 : ℚ))], [(2,
    (-6824070000/326399767 : ℚ)), (4, (-301950000/326399767 : ℚ)), (6,
    (-14087767/326399767 : ℚ)), (7, (-10362000/326399767 : ℚ)), (8, (313231392/326399767 : ℚ))],
    [(2, (47389375/1305599068 : ℚ)), (4, (2096875/1305599068 : ℚ)), (6,
    (-1626625/979199301 : ℚ)), (7, (215875/3916797204 : ℚ)), (8, (-1087609/652799534 : ℚ))]]
    A := [[(-500000/1137 : ℚ), 0, (-1137345000000000000000/123705511693 : ℚ), 0,
    (-50325000000000000000/123705511693 : ℚ), 0, (-7043883500000000000/371116535079 : ℚ),
    (-1727000000000000000/123705511693 : ℚ), (52205232000000000000/123705511693 : ℚ), 0], [0,
    (-500000/1137 : ℚ), 0, 0, 0, 0, 0, 0, 0, (-500000000000/1137 : ℚ)], [0, 0,
    (-34397512247250000000/111955120081 : ℚ), 0, (109985018750000000/111955120081 : ℚ), 0,
    (-63372518750000000/111955120081 : ℚ), (-46612500000000000/111955120081 : ℚ),
    (-59236718750000000/111955120081 : ℚ), 0], [0, 0, 0, (-254250000000/7693 : ℚ), 0,
    (706250000000/53851 : ℚ), 0, (-706250000000/53851 : ℚ), 0, 0], [(40000000000/67 : ℚ), 0, 0,
    0, (-40000000000/67 : ℚ), 0, 0, 0, 0, 0], [0, (40000000000/67 : ℚ), 0, 0, 0,
    (-40000000000/67 : ℚ), 0, 0, 0, 0], [0, 0, (1267450375000000000/8812793709 : ℚ), 0,
    (56081875000000000/8812793709 : ℚ), 0, (-29719474450000000000/2035755346779 : ℚ),
    (5773675000000000/26438381127 : ℚ), (-162662500000000000/26438381127 : ℚ), 0], [0, 0,
    (310750000000000000/2937597903 : ℚ), (14125000000000/4239 : ℚ),
    (13750000000000000/2937597903 : ℚ), (625000000000/4239 : ℚ),
    (5773675000000000/26438381127 : ℚ), (-261812245192300000000000/1382225003700687 : ℚ),
    (5396875000000000/26438381127 : ℚ), 0], [0, 0, (1184734375000000000/326399767 : ℚ), 0,
    (52421875000000000/326399767 : ℚ), 0, (-162662500000000000/979199301 : ℚ),
    (5396875000000000/979199301 : ℚ), (-54380450000000000/326399767 : ℚ), 0], [0, 0,
    (310750000000000000/2937597903 : ℚ), (14125000000000/4239 : ℚ),
    (13750000000000000/2937597903 : ℚ), (625000000000/4239 : ℚ),
    (5773675000000000/26438381127 : ℚ), (-4978023931520125000000000/208715975558803737 : ℚ),
    (5396875000000000/26438381127 : ℚ), (-25000000000/151 : ℚ)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(11811811/1125899906842624 : ℚ), (-10493661/144115188075855872 : ℚ),
    (-6131111/140737488355328 : ℚ), (-10622415/2251799813685248 : ℚ),
    (-5960677/9007199254740992 : ℚ), (-10503677/72057594037927936 : ℚ),
    (-14228325/140737488355328 : ℚ), (6090429/144115188075855872 : ℚ),
    (1713085/70368744177664 : ℚ), (-16135881/72057594037927936 : ℚ)],
    [(-10493661/144115188075855872 : ℚ), (-8789527/562949953421312 : ℚ),
    (10359787/2251799813685248 : ℚ), (-2613695/17592186044416 : ℚ),
    (2581975/18014398509481984 : ℚ), (-4949613/4503599627370496 : ℚ),
    (9404047/144115188075855872 : ℚ), (16154425/1125899906842624 : ℚ),
    (-6652093/18014398509481984 : ℚ), (11381299/1125899906842624 : ℚ)],
    [(-6131111/140737488355328 : ℚ), (10359787/2251799813685248 : ℚ),
    (11711523/17592186044416 : ℚ), (-13134059/9007199254740992 : ℚ), (15459/1099511627776 : ℚ),
    (-6337857/9007199254740992 : ℚ), (2253875/35184372088832 : ℚ), (-499677/281474976710656 : ℚ),
    (-15376589/281474976710656 : ℚ), (-6073815/1125899906842624 : ℚ)],
    [(-10622415/2251799813685248 : ℚ), (-2613695/17592186044416 : ℚ),
    (-13134059/9007199254740992 : ℚ), (-11229433/2199023255552 : ℚ),
    (10714771/18014398509481984 : ℚ), (-5267209/35184372088832 : ℚ),
    (-7146515/2251799813685248 : ℚ), (16223221/140737488355328 : ℚ),
    (-973519/281474976710656 : ℚ), (-6382331/35184372088832 : ℚ)],
    [(-5960677/9007199254740992 : ℚ), (2581975/18014398509481984 : ℚ), (15459/1099511627776 : ℚ),
    (10714771/18014398509481984 : ℚ), (4802907/4503599627370496 : ℚ),
    (-622151/288230376151711744 : ℚ), (5436033/4503599627370496 : ℚ),
    (-10170341/144115188075855872 : ℚ), (-15977385/18014398509481984 : ℚ),
    (-4440041/36028797018963968 : ℚ)], [(-10503677/72057594037927936 : ℚ),
    (-4949613/4503599627370496 : ℚ), (-6337857/9007199254740992 : ℚ),
    (-5267209/35184372088832 : ℚ), (-622151/288230376151711744 : ℚ),
    (-8809037/2251799813685248 : ℚ), (-15256651/144115188075855872 : ℚ),
    (9808067/4503599627370496 : ℚ), (-9736743/144115188075855872 : ℚ),
    (-588187/70368744177664 : ℚ)], [(-14228325/140737488355328 : ℚ),
    (9404047/144115188075855872 : ℚ), (2253875/35184372088832 : ℚ),
    (-7146515/2251799813685248 : ℚ), (5436033/4503599627370496 : ℚ),
    (-15256651/144115188075855872 : ℚ), (5413677/2199023255552 : ℚ),
    (337431/9007199254740992 : ℚ), (-12321889/35184372088832 : ℚ),
    (-2676049/9007199254740992 : ℚ)], [(6090429/144115188075855872 : ℚ),
    (16154425/1125899906842624 : ℚ), (-499677/281474976710656 : ℚ),
    (16223221/140737488355328 : ℚ), (-10170341/144115188075855872 : ℚ),
    (9808067/4503599627370496 : ℚ), (337431/9007199254740992 : ℚ),
    (-2244675/562949953421312 : ℚ), (12942351/72057594037927936 : ℚ),
    (-5086789/562949953421312 : ℚ)], [(1713085/70368744177664 : ℚ),
    (-6652093/18014398509481984 : ℚ), (-15376589/281474976710656 : ℚ),
    (-973519/281474976710656 : ℚ), (-15977385/18014398509481984 : ℚ),
    (-9736743/144115188075855872 : ℚ), (-12321889/35184372088832 : ℚ),
    (12942351/72057594037927936 : ℚ), (10325617/140737488355328 : ℚ),
    (6765951/36028797018963968 : ℚ)], [(-16135881/72057594037927936 : ℚ),
    (11381299/1125899906842624 : ℚ), (-6073815/1125899906842624 : ℚ),
    (-6382331/35184372088832 : ℚ), (-4440041/36028797018963968 : ℚ),
    (-588187/70368744177664 : ℚ), (-2676049/9007199254740992 : ℚ),
    (-5086789/562949953421312 : ℚ), (6765951/36028797018963968 : ℚ),
    (-12650789/562949953421312 : ℚ)]]
  inst := { rate := 10000000, x₀ := [(975/1048576 : ℚ), (15247/524288 : ℚ), (35/131072 : ℚ), 1,
    (-123/1048576 : ℚ), (15367/524288 : ℚ), (485/1048576 : ℚ), (-23639/1048576 : ℚ),
    (731/1048576 : ℚ), (37231/1048576 : ℚ)]
            Q := ⟨[[1], [(40818333/10978550769243776 : ℚ), 1],
    [(-6056218497858756779/1371768939381743151386011 : ℚ),
    (-14056806865581111158381251402177297280/(10 ^ 36 * 121444120 +
    158942971288575800262174972658248863) : ℚ),
    1], [(220955318865/10557248883474046096 : ℚ),
    (-19825864762064860160598781540520/8345036972912005125957090807587787939 : ℚ),
    (-(10 ^ 36 * 2631844529202995603712515692211 + 243107263525604813043420842218643085)/(10 ^ 36
    * 3295475969219722947037728836937147773 + 749309479999374349141228765799621984) : ℚ), 1],
    [(-4274818965068513857/21948303030107890422176176 : ℚ),
    (-359214929018645029207759076108844776/(10 ^ 36 * 121444120 +
    158942971288575800262174972658248863) : ℚ), (-(10 ^ 36 * 1586791741567213976353116485 +
    655286621983635158451753022209436491)/(10 ^ 36 * 5247573199394463291461351651173802 +
    187498900445858876352135714595222328) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 7266485880405 +
    189397255606323084742816185634787662) + 298256762555761484079185912892615712)/(10 ^ 36 * (10 ^
    36 * 383599827659779393285 + 61864626833335928879049398800163825) +
    44897390210034889518921293029700421) : ℚ), 1], [(-688444072829/591205937474546581376 : ℚ),
    (9519347154276413385714544854769/58415258810384035881699635653114515573 : ℚ), (-(10 ^ 36 *
    2273996494412704741481117369421 + 307293030314488228189426790420095423)/(10 ^ 36 *
    26363807753757783576301830695497182189 + 994475839994994793129830126396975872) : ℚ), ((10 ^ 36
    * (10 ^ 36 * 23865102402334596 + 702526474744984897928098801295956403) +
    502007540820634013609679370730194193)/(10 ^ 36 * (10 ^ 36 * 21481590348947646023963 +
    464419102666812017226766332809174202) + 514253851761953813059592409663223576) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * 22737869013474019085505745 + 462654257359677443992735133471071839) +
    712371152772505983935391433788956013)/(10 ^ 36 * (10 ^ 36 *
    10448404126809348450739131260197782 + 47458615289571157816661469025026462) +
    469172338747247983865028106444942432) : ℚ), 1],
    [(19575264152618054075/241431333331186794643937936 : ℚ),
    (90425886384294437035292693329046264/(10 ^ 36 * 364332360 +
    476828913865727400786524917974746589) : ℚ), ((10 ^ 36 * 3780517242101546051102440937721 +
    982409951073815323527235937576844515)/(10 ^ 36 * 346339831160034577236449208977470944 +
    374927429426685839240957163284673648) : ℚ), ((10 ^ 36 * (10 ^ 36 * 232551069203656 +
    497828215818625452172737413964619406) + 228570060709842166800129536677879508)/(10 ^ 36 * (10 ^
    36 * 12658794312772719978407 + 41532685500085653008630160405406226) +
    481613876931151354124402669980113893) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    42285351206340531929652228784 + 28596999333268025642344378242147651) +
    366786112844676823611331172060304523)/(10 ^ 36 * (10 ^ 36 *
    86199334046177124718597832896631701 + 891533576138962051987457119456468315) +
    370671794664795866886481878170775064) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    531134087730183405547087216434064406344 + 37417793058889089894632077873176224) +
    732743776098589912746593280851051548)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 208700173704 +
    814695798462878333416706214388397809) + 489058496741174009008772354951688055) +
    920823951526330420626202431126993559) : ℚ), 1],
    [(-158620197396740518591457087/19406168749887098311264237422895872 : ℚ), (-(10 ^ 36 *
    333585615 + 574965632524579889944584847482527183)/(10 ^ 36 * 5752393361702905 +
    918635856460637133389464593378691718) : ℚ), (-(10 ^ 36 * 67034102796157715873474333988793651 +
    108880311408357588098019385354983981)/(10 ^ 36 * (10 ^ 36 * 7953908 +
    71693215789403109717170108872356953) + 371974809939097683489473714826630656) : ℚ), ((10 ^ 36 *
    (10 ^ 36 * 1208479005022366488936 + 159967009111834071485002685657851424) +
    729216531292099220817483419212860227)/(10 ^ 36 * (10 ^ 36 * 6480952845096806910137729288 +
    314436371851973280949075862238550145) + 358568877941492452910810575226432048) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * 1271077943286126316321116879642 + 550998601616624455788064948375753431) +
    983014699094055815840553989788982677)/(10 ^ 36 * (10 ^ 36 *
    3152262628250126808891094422939150448154 + 169315633039170971131881912433674024) +
    356255367222236111249658226241849536) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 78538659 +
    864177914065409368483885364238223278) + 186552371517802406875024038301597589) +
    671153624855537612756155969060540335)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 1908012878981672 +
    245242565256588944043377834874009916) + 59707570264126361472786188314639248) +
    507409926995007335879426247021295854) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    5469892040351997488774 + 265147128209201086568261933487950094) +
    730199263537998449204609826674582451) + 506106163301260655503817623069483797)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 366822272795040393357607494114 + 836752130654384594321660136188263467) +
    208243480380856358175863261870253938) + 319259064073216632866717559143437498) : ℚ), 1],
    [(4579133647645694705/21948303030107890422176176 : ℚ),
    (217331079542670386217331138843573864/(10 ^ 36 * 121444120 +
    158942971288575800262174972658248863) : ℚ), (-(10 ^ 36 * 72186525438120970876993929655 +
    299621329052953076227510149379711105)/(10 ^ 36 * 20990292797577853165845406604695208 +
    749995601783435505408542858380889312) : ℚ), ((10 ^ 36 * (10 ^ 36 * 35364496049292 +
    137969403376740570215740501554643273) + 943789157960577902368883443931335549)/(10 ^ 36 * (10 ^
    36 * 383599827659779393285 + 61864626833335928879049398800163825) +
    44897390210034889518921293029700421) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 7861810754713513531953440 +
    82299453039690599412671446768966793) + 898786654418204054609931601960625697)/(10 ^ 36 * (10 ^
    36 * 46644661280398877012228264554454 + 384140440246828442668824381558147439) +
    564594519369407357070826018332343493) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    48235796802057280407340366147927119969 + 719782672730496402987548590963402158) +
    745722973389016138451414382670828832)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 18972743064 +
    74063254405716212128791474035308891) + 771732590612834000818979304995608005) +
    83711268320575492784200221011544869) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    1334405331330079670 + 403882510505542153506838372433299571) +
    442094298310173359477667158071412741) + 223711711037238622674683106813255958)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 3647577439642030043529696 + 856938097887264626062429863573535670) +
    738293342118413587657440644584271724) + 578270183352863524616996467171401303) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * 22215359126238996408772687588501338596 +
    640226006538856654426998147841071935) + 719969512941369402779796629658007658) +
    503209103826394251073510421928647154)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 3588561525 +
    373111517331819633797726175593682730) + 898171328133790380972482883750967050) +
    418180101031767802640498120131822022) + 289667158878934142911690216396741129) : ℚ), 1],
    [(-566780037/1657761166155810176 : ℚ),
    (-118632411729400954256900207/18199814880912124644619505639264497 : ℚ), ((10 ^ 36 *
    385981865035726394966339084614 + 220743781858136546553956922216063803)/(10 ^ 36 *
    25356273699474046624341251178471812169 + 994686954390090533519772924114288896) : ℚ), (-(10 ^
    36 * (10 ^ 36 * 1440511097478258394 + 347482871820792295811285232068969526) +
    334274614907805836841387949115408919)/(10 ^ 36 * (10 ^ 36 * 463388591813013507088354 +
    732469214669802085891673750597900654) + 236047373722146538856921979878108568) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * 359796520455756691324135927 + 642527926330480712062069379777436700) +
    659633129749452139505727150438538647)/(10 ^ 36 * (10 ^ 36 *
    225387003306887373723086974327123584 + 166607272675034975759411688968427976) +
    120717592976349366231320581883758176) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 288704 +
    163710131218600981622230211220064908) + 158158450521042246288348859184598000) +
    892564208997563520955987458631306899)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 954961400891 +
    727850471754382677149170859777214219) + 177207060845978041221958351445602922) +
    546800505468966470138077790914425073) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    1481655814479341185 + 731648766716855114871571651688838739) +
    912161219774492367898579013002678474) + 341485052307054856144370901652091550)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 550784193385946536572984225 + 397652780976958535426909399603886281) +
    482294659880451736273537332225030411) + 318797686282392217166466542881596753) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * 511710535855604139774954357912901697186 +
    310427189299622513512090054102812649) + 431762424077581717286643716522101266) +
    828323328310275479116636001758215468)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 3588561525 +
    373111517331819633797726175593682730) + 898171328133790380972482883750967050) +
    418180101031767802640498120131822022) + 289667158878934142911690216396741129) : ℚ), ((10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 99971652875 + 644880783060818075644831376224196807) +
    145332616909613506479862843112989116) + 21542203264169298295253289626002880) +
    211281039544838082765416729041571429)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    38787482233493183981 + 403599257199933408517815154981613663) +
    877953597215473782881536284397555854) + 322721272366341687368800728792561330) +
    644521410201878843092163927621397637) : ℚ), 1]], [(1340155123198703125/1340155140677566464 :
    ℚ), (1883258990160608924319071361678859375/1883259040075737362428112033065992192 : ℚ), ((10 ^
    36 * 10249166405067311116135452443698832397 + 458789933318117875265067568793609375)/(10 ^ 36 *
    10249390885618905955182230589169924999 + 925334078538057564896469213991927808) : ℚ), ((10 ^ 36
    * (10 ^ 36 * 9989578845306755033465152 + 724657118123147891911427087599610544) +
    202870052991914555242005981781796875)/(10 ^ 36 * (10 ^ 36 * 9988868332416473404150933 +
    703840888212210506291353629830572580) + 155415146990665436728458661060411392) : ℚ), ((10 ^ 36
    * (10 ^ 36 * 728822832506232453316066633663349752 + 194378856694416700380961846053743196) +
    789365146989954231656536442867078125)/(10 ^ 36 * (10 ^ 36 *
    728822829758049405105269854626509084 + 920089265371549031829279091926809836) +
    935259324144394831360025487829106688) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 494081850626928
    + 730583482193024187277969669502389888) + 869547209218771327586067593958465721) +
    647612514986791255214088842314296875)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 494082003787206 +
    810341395425704026071680671612521796) + 99865696660714641895526497604207922) +
    493389201369380173104229531680505856) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    284966987472033597150757566948 + 288897442548911127333091682474276429) +
    167353001061535737550358146228482677) + 358074442462860702848997765726796875)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 284966545061935076987367583501 + 710981648986654920944011536261743853) +
    557126797625241444398065270020879778) + 441781338620434544033188609842479104) : ℚ), ((10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 280356369169774 + 337291548408890447357468256463351419) +
    635010452373513475225293044300813920) + 320393106859581288915635298595491380) +
    246787416729914975798155995400703125)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    280356371092575 + 654993848600043490635096368564227610) +
    986942479753181958948108752270028943) + 552139852212613008757939812935759177) +
    413360993259530674917989493313110016) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    3030272049491654998547156 + 191968744797540454308982938567490465) +
    124782458889287620022218559051118962) + 599403620444325687556936918853956603) +
    235172021784616575306845421690390625)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    3030270815337458204285554 + 361761516133417881576421644283518552) +
    846918522240033785110184525822250729) + 846093916773636306657861966918997165) +
    637725749188134272914561391103311872) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    32753120694267071638030577768112933 + 181882949956133629634587421209188792) +
    974238116327674655669471623416680796) + 244875436617623462192931287339236094) +
    806304680746509112311069602589921875)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    32753116975012431994363484108166975 + 951266478278053567299779798086866570) +
    424343908119424176774836930758810719) + 894584122819393293480727503580375719) +
    29408103055295410455326231013359616) : ℚ)]⟩ }
/-- The instability certificate of `shortR2`. -/
def shortR2Inst : NetlistInstabilityCert where
  dec := {
    k := 10
    r := 41
    T := [[(26, 1)], [(41, 1)], [(32, 1)], [(47, 1)], [(29, 1)], [(44, 1)], [(21, 1)], [(35, 1)],
    [(23, 1)], [(38, 1)], [(25, 1)], [(40, 1)], [(22, 1)], [(34, 1)], [(0, 1)], [(2, 1)], [(3,
    1)], [(4, 1)], [(5, 1)], [(6, 1)], [(28, 1)], [(7, 1)], [(9, 1)], [(12, 1)], [(13, 1)], [(14,
    1)], [(43, 1)], [(15, 1)], [(18, 1)], [(24, 1)], [(27, 1)], [(30, 1)], [(39, 1)], [(42, 1)],
    [(45, 1)], [(36, 1)], [(37, 1)], [(20, 1)], [(33, 1)], [(19, 1)], [(1, 1)], [(31, 1)], [(8,
    1)], [(46, 1)], [(50, 1)], [(16, 1)], [(48, 1)], [(11, 1)], [(10, 1)], [(49, 1)], [(17, 1)]]
    Tᵢ := [[(14, 1)], [(40, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(21,
    1)], [(42, 1)], [(22, 1)], [(48, 1)], [(47, 1)], [(23, 1)], [(24, 1)], [(25, 1)], [(27, 1)],
    [(45, 1)], [(50, 1)], [(28, 1)], [(39, 1)], [(37, 1)], [(6, 1)], [(12, 1)], [(8, 1)], [(29,
    1)], [(10, 1)], [(0, 1)], [(30, 1)], [(20, 1)], [(4, 1)], [(31, 1)], [(41, 1)], [(2, 1)],
    [(38, 1)], [(13, 1)], [(7, 1)], [(35, 1)], [(36, 1)], [(9, 1)], [(32, 1)], [(11, 1)], [(1,
    1)], [(33, 1)], [(26, 1)], [(5, 1)], [(34, 1)], [(43, 1)], [(3, 1)], [(46, 1)], [(49, 1)],
    [(44, 1)]]
    U := [[(28, 1)], [(40, 1)], [(6, 1)], [(8, 1)], [(0, 1)], [(30, 1)], [(4, 1)], [(31, 1)],
    [(42, 1)], [(7, 1)], [(9, 1), (48, 1)], [(48, 1)], [(1, 1)], [(33, 1)], [(5, 1)], [(34, 1)],
    [(45, 1)], [(50, 1)], [(14, 1)], [(39, 1)], [(37, 1)], [(15, 1)], [(12, 1)], [(16, 1)], [(29,
    1)], [(10, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(19, 1)], [(21, 1)], [(41, 1)], [(2, 1)],
    [(38, 1)], [(13, 1)], [(22, 1)], [(35, 1)], [(36, 1)], [(47, 1)], [(32, 1)], [(11, 1)], [(23,
    1)], [(24, 1)], [(26, 1)], [(25, 1)], [(27, 1)], [(43, 1)], [(3, 1)], [(46, 1)], [(49, 1)],
    [(44, 1)]]
    Uᵢ := [[(4, 1)], [(12, 1)], [(32, 1)], [(47, 1)], [(6, 1)], [(14, 1)], [(2, 1)], [(9, 1)],
    [(3, 1)], [(10, 1), (11, (-1))], [(25, 1)], [(40, 1)], [(22, 1)], [(34, 1)], [(18, 1)], [(21,
    1)], [(23, 1)], [(26, 1)], [(27, 1)], [(29, 1)], [(28, 1)], [(30, 1)], [(35, 1)], [(41, 1)],
    [(42, 1)], [(44, 1)], [(43, 1)], [(45, 1)], [(0, 1)], [(24, 1)], [(5, 1)], [(7, 1)], [(39,
    1)], [(13, 1)], [(15, 1)], [(36, 1)], [(37, 1)], [(20, 1)], [(33, 1)], [(19, 1)], [(1, 1)],
    [(31, 1)], [(8, 1)], [(46, 1)], [(50, 1)], [(16, 1)], [(48, 1)], [(38, 1)], [(11, 1)], [(49,
    1)], [(17, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(6,
    (-1/27 : ℚ)), (8, 1)], [(9, 1)]]
    UE := [[(0, (1137/500000000000000 : ℚ))], [(1, (1137/500000000000000 : ℚ))], [(2,
    (343/5000000000 : ℚ))], [(3, (343/5000000000 : ℚ))], [(4, (67/40000000000000 : ℚ))], [(5,
    (67/40000000000000 : ℚ))], [(6, (27/100000000000 : ℚ))], [(7, (27/100000000000 : ℚ))], [(8,
    (1/100000000000 : ℚ))], [(9, (-1/100000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(2, (1/576 : ℚ)), (3, (1/732 : ℚ)),
    (5, 1)], [(2, (-1/576 : ℚ)), (6, 1)], [(0, (1/1000000000 : ℚ)), (7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(11, 1)], [(3, (-1/732 : ℚ)), (12, 1)], [(1, (1/1000000000 : ℚ)), (13, 1)], [(14,
    1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)],
    [(23, 1)], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(18, (-1)), (29, 1)],
    [(27, (1/412 : ℚ)), (29, (-1/50 : ℚ)), (30, 1)], [(21, (-1)), (31, 1)], [(28, (5/113 : ℚ)),
    (31, (-25/63 : ℚ)), (32, 1)], [(24, (-1)), (33, 1)], [(34, 1)], [(33, (-25/63 : ℚ)), (35,
    1)], [(35, (-63/25 : ℚ)), (36, 1)], [(26, (-1/604 : ℚ)), (37, 1)], [(25, (-1/3650 : ℚ)), (36,
    (-25/628 : ℚ)), (37, (-1)), (38, 1)], [(38, (-86530550/3611657 : ℚ)), (39, 1)], [(34,
    (1/50 : ℚ)), (39, (-36116570/2667522343 : ℚ)), (40, 1)]]
    UF := [[(0, (-1000000000))], [(1, (-1000000000))], [(2, (-576))], [(3, (-732))], [(4, (-1)),
    (29, (-1))], [(5, (-1)), (6, 1), (27, 1), (28, 1)], [(6, (-1))], [(7, (-1)), (19, 1)], [(8,
    (-1)), (10, (-1))], [(9, (-1)), (10, 1)], [(10, (-1000)), (20, 1)], [(11, (-1)), (31, (-1))],
    [(12, (-1)), (25, (-1)), (26, (-1))], [(13, (-1)), (22, 1)], [(14, (-1)), (16, (-1))], [(15,
    (-1)), (16, 1)], [(16, (-1000)), (23, 1)], [(17, (-1)), (33, (-1))], [(18, (-1))], [(19,
    (-1))], [(20, (-1))], [(21, (-1))], [(22, (-1)), (38, (-1/1000 : ℚ))], [(23, (-1))], [(24,
    (-1))], [(25, (-3650)), (38, (-1))], [(26, (-604)), (38, (-1))], [(27, (-412)), (30, 1)],
    [(28, (-113/5 : ℚ)), (32, 1)], [(29, (-50)), (30, (-1))], [(30, (-231/10300 : ℚ))], [(31,
    (-63/25 : ℚ)), (32, (-1))], [(32, (-3140/7119 : ℚ))], [(33, (-63/25 : ℚ)), (35, (-1))], [(34,
    (-50)), (40, 1)], [(35, (-25/63 : ℚ)), (36, (-1))], [(36, (-628/25 : ℚ)), (38, (-1))], [(37,
    (-1)), (38, (-1/604 : ℚ))], [(38, (-3611657/86530550 : ℚ)), (39, (-1))], [(39,
    (-2667522343/36116570 : ℚ)), (40, (-1))], [(40, (-4473350843/133376117150 : ℚ))]]
    K := [[(0, (-1/1000000000 : ℚ))], [(1, (-1/1000000000 : ℚ))], [(6, (-1/576 : ℚ)), (8,
    (1/576 : ℚ))], [(6, (-1/732 : ℚ)), (7, (1/732 : ℚ))], [(6, (-1/462 : ℚ))], [(2,
    (-565/628 : ℚ)), (4, (-25/628 : ℚ)), (6, (191759/4424574 : ℚ)), (7, (-1/732 : ℚ))], [(6,
    (-1/576 : ℚ)), (8, (1/576 : ℚ))], [(0, (1/1000000000 : ℚ)), (8, (1/1000 : ℚ))], [(0,
    (1/1000 : ℚ)), (4, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (4, (1/1000 : ℚ))], [(0,
    (-1/1000 : ℚ)), (4, (1/1000 : ℚ))], [(2, (565/628 : ℚ)), (4, (25/628 : ℚ)), (6,
    (-25/628 : ℚ))], [(3, (-1200553245/35786806744 : ℚ)), (5, (-53121825/35786806744 : ℚ)), (6,
    (-1/732 : ℚ)), (7, (21112429141/6548985634152 : ℚ)), (9, (57040375/35786806744 : ℚ))], [(1,
    (1/1000000000 : ℚ)), (3, (1244353401/71573613488 : ℚ)), (5, (55059885/71573613488 : ℚ)), (7,
    (333605061/8946701686000 : ℚ)), (9, (-8660463211/8946701686000 : ℚ))], [(1, (1/1000 : ℚ)),
    (5, (-1/1000 : ℚ))], [(1, (-1/1000 : ℚ)), (5, (1/1000 : ℚ))], [(1, (-1/1000 : ℚ)), (5,
    (1/1000 : ℚ))], [(3, (7428548245/35786806744 : ℚ)), (5, (328696825/35786806744 : ℚ)), (7,
    (-53121825/35786806744 : ℚ)), (9, (-45579375/35786806744 : ℚ))], [], [(8, (1/1000 : ℚ))],
    [(0, (-1))], [(4, (-1))], [(3, (1244353401/71573613488 : ℚ)), (5,
    (55059885/71573613488 : ℚ)), (7, (333605061/8946701686000 : ℚ)), (9,
    (-8660463211/8946701686000 : ℚ))], [(1, (-1))], [(5, (-1))], [(3,
    (85229685/17893403372 : ℚ)), (5, (3771225/17893403372 : ℚ)), (7, (-4719505/17893403372 : ℚ)),
    (9, (156843/17893403372 : ℚ))], [(3, (1030093875/35786806744 : ℚ)), (5,
    (45579375/35786806744 : ℚ)), (7, (-57040375/35786806744 : ℚ)), (9,
    (-57354061/35786806744 : ℚ))], [(6, (1/462 : ℚ))], [(2, (63/628 : ℚ)), (4, (-25/628 : ℚ)),
    (6, (25/628 : ℚ))], [(6, (1/462 : ℚ))], [(6, (-25/231 : ℚ))], [(2, (-565/628 : ℚ)), (4,
    (-25/628 : ℚ)), (6, (25/628 : ℚ))], [(2, (7119/3140 : ℚ)), (4, (-565/628 : ℚ)), (6,
    (-63/628 : ℚ))], [(3, (-7428548245/35786806744 : ℚ)), (5, (-328696825/35786806744 : ℚ)), (7,
    (53121825/35786806744 : ℚ)), (9, (45579375/35786806744 : ℚ))], [(3,
    (-778499375/4473350843 : ℚ)), (5, (-34446875/4473350843 : ℚ)), (7,
    (-1669695/4473350843 : ℚ)), (9, (-1432625/4473350843 : ℚ))], [(3,
    (93599707887/178934033720 : ℚ)), (5, (-34958490745/35786806744 : ℚ)), (7,
    (-133866999/35786806744 : ℚ)), (9, (-114860025/35786806744 : ℚ))], [(3,
    (28358258499/35786806744 : ℚ)), (5, (-328696825/35786806744 : ℚ)), (7,
    (53121825/35786806744 : ℚ)), (9, (45579375/35786806744 : ℚ))], [(3,
    (1030093875/35786806744 : ℚ)), (5, (45579375/35786806744 : ℚ)), (7,
    (-57040375/35786806744 : ℚ)), (9, (-57354061/35786806744 : ℚ))], [(3,
    (-155544175125/8946701686 : ℚ)), (5, (-6882485625/8946701686 : ℚ)), (7,
    (-333605061/8946701686 : ℚ)), (9, (8660463211/8946701686 : ℚ))], [(3,
    (-778499375/4473350843 : ℚ)), (5, (-34446875/4473350843 : ℚ)), (7,
    (-1669695/4473350843 : ℚ)), (9, (-1432625/4473350843 : ℚ))], [(3,
    (-38924968750/4473350843 : ℚ)), (5, (-1722343750/4473350843 : ℚ)), (7,
    (-83484750/4473350843 : ℚ)), (9, (-71631250/4473350843 : ℚ))]]
    A := [[(-500000/1137 : ℚ), 0, 0, 0, 0, 0, 0, 0, (-500000000000/1137 : ℚ), 0], [0,
    (-500000/1137 : ℚ), 0, (-12962014593750000000000/1695399969497 : ℚ), 0,
    (-573540468750000000000/1695399969497 : ℚ), 0, (-27800421750000000000/1695399969497 : ℚ), 0,
    (2165115802750000000000/5086199908491 : ℚ)], [0, 0, (-254250000000/7693 : ℚ), 0,
    (706250000000/53851 : ℚ), 0, (-706250000000/53851 : ℚ), 0, 0, 0], [0, 0, 0,
    (-400560401298375000000/1534359339149 : ℚ), 0, (4642842653125000000/1534359339149 : ℚ), 0,
    (-750345778125000000/1534359339149 : ℚ), 0, (-643808671875000000/1534359339149 : ℚ)],
    [(40000000000/67 : ℚ), 0, 0, 0, (-40000000000/67 : ℚ), 0, 0, 0, 0, 0], [0,
    (40000000000/67 : ℚ), 0, 0, 0, (-40000000000/67 : ℚ), 0, 0, 0, 0], [0, 0,
    (14125000000000/4239 : ℚ), 0, (625000000000/4239 : ℚ), 0, (-9587950000000000/59731749 : ℚ),
    (25000000000/4941 : ℚ), 0, 0], [0, 0, 0, (555811687500000000/4473350843 : ℚ), 0,
    (24593437500000000/4473350843 : ℚ), (25000000000/4941 : ℚ),
    (-263905364262500000000/22102826515263 : ℚ), 0, (-713004687500000000/120780472761 : ℚ)], [0,
    0, (14125000000000/4239 : ℚ), 0, (625000000000/4239 : ℚ), 0, (782145312500000/59731749 : ℚ),
    (25000000000/4941 : ℚ), (-1562500000/9 : ℚ), 0], [0, 0, 0,
    (12876173437500000000/4473350843 : ℚ), 0, (569742187500000000/4473350843 : ℚ), 0,
    (-713004687500000000/4473350843 : ℚ), 0, (-716925762500000000/4473350843 : ℚ)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(-2337381/281474976710656 : ℚ), (-7556999/9007199254740992 : ℚ),
    (-4004311/35184372088832 : ℚ), (12593735/18014398509481984 : ℚ),
    (-8796421/9007199254740992 : ℚ), (9178303/576460752303423488 : ℚ),
    (716327/70368744177664 : ℚ), (7114091/281474976710656 : ℚ), (1403731/281474976710656 : ℚ),
    (-14669195/4503599627370496 : ℚ)], [(-7556999/9007199254740992 : ℚ),
    (2675977/281474976710656 : ℚ), (-15809041/9007199254740992 : ℚ),
    (-12635395/281474976710656 : ℚ), (-12690611/288230376151711744 : ℚ),
    (-12218285/18014398509481984 : ℚ), (-4085137/2251799813685248 : ℚ),
    (-11039213/140737488355328 : ℚ), (16100485/9007199254740992 : ℚ),
    (12092055/562949953421312 : ℚ)], [(-4004311/35184372088832 : ℚ),
    (-15809041/9007199254740992 : ℚ), (-6944921/2199023255552 : ℚ),
    (2301639/2251799813685248 : ℚ), (-3334197/35184372088832 : ℚ),
    (-8305935/1152921504606846976 : ℚ), (5013453/140737488355328 : ℚ),
    (16740865/1125899906842624 : ℚ), (-5388467/70368744177664 : ℚ),
    (-1511203/281474976710656 : ℚ)], [(12593735/18014398509481984 : ℚ),
    (-12635395/281474976710656 : ℚ), (2301639/2251799813685248 : ℚ),
    (11161809/17592186044416 : ℚ), (16738217/576460752303423488 : ℚ),
    (15060563/1125899906842624 : ℚ), (15729925/9007199254740992 : ℚ),
    (12277265/140737488355328 : ℚ), (-3588785/2251799813685248 : ℚ),
    (-8926069/140737488355328 : ℚ)], [(-8796421/9007199254740992 : ℚ),
    (-12690611/288230376151711744 : ℚ), (-3334197/35184372088832 : ℚ),
    (16738217/576460752303423488 : ℚ), (-10154797/4503599627370496 : ℚ),
    (-13502079/36893488147419103232 : ℚ), (4580937/18014398509481984 : ℚ),
    (11945953/36028797018963968 : ℚ), (-2532913/562949953421312 : ℚ),
    (-9718923/72057594037927936 : ℚ)], [(9178303/576460752303423488 : ℚ),
    (-12218285/18014398509481984 : ℚ), (-8305935/1152921504606846976 : ℚ),
    (15060563/1125899906842624 : ℚ), (-13502079/36893488147419103232 : ℚ),
    (4744639/4503599627370496 : ℚ), (2771397/72057594037927936 : ℚ),
    (992333/562949953421312 : ℚ), (-11040461/288230376151711744 : ℚ),
    (-9908691/9007199254740992 : ℚ)], [(716327/70368744177664 : ℚ),
    (-4085137/2251799813685248 : ℚ), (5013453/140737488355328 : ℚ),
    (15729925/9007199254740992 : ℚ), (4580937/18014398509481984 : ℚ),
    (2771397/72057594037927936 : ℚ), (10257915/9007199254740992 : ℚ),
    (4249053/70368744177664 : ℚ), (-12393389/1125899906842624 : ℚ),
    (-16435043/2251799813685248 : ℚ)], [(7114091/281474976710656 : ℚ),
    (-11039213/140737488355328 : ℚ), (16740865/1125899906842624 : ℚ),
    (12277265/140737488355328 : ℚ), (11945953/36028797018963968 : ℚ),
    (992333/562949953421312 : ℚ), (4249053/70368744177664 : ℚ), (2491061/1099511627776 : ℚ),
    (-8485879/140737488355328 : ℚ), (-10587623/35184372088832 : ℚ)],
    [(1403731/281474976710656 : ℚ), (16100485/9007199254740992 : ℚ),
    (-5388467/70368744177664 : ℚ), (-3588785/2251799813685248 : ℚ),
    (-2532913/562949953421312 : ℚ), (-11040461/288230376151711744 : ℚ),
    (-12393389/1125899906842624 : ℚ), (-8485879/140737488355328 : ℚ),
    (-10381909/1125899906842624 : ℚ), (2028201/281474976710656 : ℚ)],
    [(-14669195/4503599627370496 : ℚ), (12092055/562949953421312 : ℚ),
    (-1511203/281474976710656 : ℚ), (-8926069/140737488355328 : ℚ),
    (-9718923/72057594037927936 : ℚ), (-9908691/9007199254740992 : ℚ),
    (-16435043/2251799813685248 : ℚ), (-10587623/35184372088832 : ℚ),
    (2028201/281474976710656 : ℚ), (9461505/140737488355328 : ℚ)]]
  inst := { rate := 10000000, x₀ := [(-37805/1048576 : ℚ), (-493/1048576 : ℚ), -1,
    (185/1048576 : ℚ), (-31443/1048576 : ℚ), (-5/1048576 : ℚ), (2943/262144 : ℚ),
    (2545/1048576 : ℚ), (-6329/262144 : ℚ), (-1453/1048576 : ℚ)]
            Q := ⟨[[1], [(229511/343079730303888 : ℚ), 1],
    [(-105328075652/494871068480214447 : ℚ),
    (-563338409608855900626925664/2716483563772244252608761754995849 : ℚ), 1],
    [(-11840730360133190405/85944096043182161734744704 : ℚ),
    (2618063687286870160932143116561345075/(10 ^ 36 * 1444798 +
    102419931916974355251316821810608152) : ℚ),
    ((10 ^ 36 * 4530465243391676946 + 351046277749871597600892727497558097)/(10 ^ 36 *
    5554876026882924568881701 + 209874012040877577447185366929896192) : ℚ), 1],
    [(-17551722582551/221702238679136072256 : ℚ),
    (-188809446786671452322070302/19015384946405709768261332284970943 : ℚ), (-(10 ^ 36 *
    257754002759 + 33902252021911669401021057291309887)/(10 ^ 36 * 150564697896098958 +
    848622165113111822147415291716528960) : ℚ), ((10 ^ 36 * (10 ^ 36 * 2727320733913 +
    9454467441227465843866513514713269) + 379404793397164891986052389038023394)/(10 ^ 36 * (10 ^
    36 * 500327327375487807760 + 656941159123749058625208562742969262) +
    192220688850716145024241042793700685) : ℚ), 1],
    [(-18391114331177942569/2750211073381829175511830528 : ℚ),
    (6175830800034628339555438216870035311/(10 ^ 36 * 46233539 +
    277437821343179368042138297939460864) : ℚ), ((10 ^ 36 * 6689994188943035464 +
    614605338966430004714293513447000659)/(10 ^ 36 * 222195041075316982755268048 +
    394960481635103097887414677195847680) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 1208613805992167 +
    292132110053419927766480537883164706) + 259355082340271048645688174191713893)/(10 ^ 36 * (10 ^
    36 * 4002618619003902462085 + 255529272989992469001668501943754097) +
    537765510805729160193928342349605480) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 57919772528370510824897717
    + 140465437545503853744823160598292135) + 104984244157064196023801428851042289)/(10 ^ 36 * (10
    ^ 36 * 1808964433711090482477248788618729535 + 896631373243326974682745835831724516) +
    307485361950233951282468415562850816) : ℚ), 1], [(2465374437256747/41839369355728210636062 :
    ℚ), (857816505077338396361131490660/114833909691344081290530185668939524777 : ℚ), ((10 ^ 36 *
    30363762914928 + 263224458049236430372408912393900789)/(10 ^ 36 * 25257228072070600346 +
    856368197724508165228915185447733040) : ℚ), ((10 ^ 36 * (10 ^ 36 * 694501658197897985 +
    703979785251194775641108113562556146) + 881862769649986783554825512518426864)/(10 ^ 36 * (10 ^
    36 * 1007158910006856957022202 + 422553316106855012544836801597124792) +
    940246656491599933797219143719478905) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    2006206821633579871890265669127 + 337286413845472813809128214381499570) +
    253679292499472067967855841663225461)/(10 ^ 36 * (10 ^ 36 *
    192029347532483357056876853340266736338 + 901976107711063283167810397050896847) +
    320579897181963840143439168469735743) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 110608242040 +
    830749302790944441804570962705597448) + 960205002706559377136259349883648290) +
    821125992635989974467989523869499904)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 3385509618599391118 +
    552508840687884896281863385931933081) + 468240329564757947564501964659156682) +
    992095455519529748578013464080389901) : ℚ), 1],
    [(-390738965573066438897/70774963091560510188562263744 : ℚ),
    (-49490695546584642555785459438732821913/(10 ^ 36 * 1189791237 +
    342813933628381549459402761035813172) : ℚ), ((10 ^ 36 * 30106170362050720872546 +
    174913483635030321578527325019003509)/(10 ^ 36 * 2541355782298937990263378303 +
    517360508701491682087305370427507840) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 901714988614107226 +
    974877643136074147222787414681401279) + 680451387673335240502880257416262566)/(10 ^ 36 * (10 ^
    36 * 91559900909714268820200 + 220232119646077728413166981963374981) +
    176386059681054539436110831247225355) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    36996657737553698083855166499846 + 215514169980299004539459022092026268) +
    35378727912980528377097910890331329)/(10 ^ 36 * (10 ^ 36 *
    69828853648175766202500673941915176850 + 509809493713113921151931053473053399) +
    25665417157077760052159697625358452) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 22654999646 +
    191217722597281125412145425896460897) + 787601057273360135605780149884081459) +
    790825673815268684555722262179195520)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 43967657384407676 +
    864318296632310193458206017999116014) + 45042082202139713604733791748820216) +
    662235005915838048682831343689355713) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    890461506669778473920490458 + 911675343847178184272838495348761981) +
    922115474347521970788551461348279313) + 790359534028954295079073664223010097)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 9281312738481959508680891844102781 + 532948012798377090382540157370851307) +
    738696620925787855887398969435706768) + 879421729710036817278090548686777072) : ℚ), 1],
    [(-14379407/64327449431979 : ℚ), (2466606939495872204152/353111083292895392253836182893 : ℚ),
    (-(10 ^ 36 * 1350675641 + 269267632918116525859367099850825461)/(10 ^ 36 * 1344327659786597 +
    846862697902795641269173350818897580) : ℚ), ((10 ^ 36 * (10 ^ 36 * 172373547472160 +
    442912952844313590131613410161905215) + 175421685227605280911625131964413824)/(10 ^ 36 * (10 ^
    36 * 500327327375487807760 + 656941159123749058625208562742969262) +
    192220688850716145024241042793700685) : ℚ), ((10 ^ 36 * (10 ^ 36 * 373878061094478530548429106
    + 246586959641069857157403082151478705) + 831889306076212401798519225422593784)/(10 ^ 36 * (10
    ^ 36 * 10599400978775920795765129620812868 + 374394324452597618992281713881826510) +
    837739172042677152058295713372438579) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 1224961 +
    375638160818366893379888997635921329) + 401938989185303299692031026541891265) +
    429987784686378921005199998176604160)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 80086807621871 +
    906856681778929526764040448120216969) + 60191333483064006764307347525954135) +
    185177112943380397174285667292694637) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    49457839303835932784216101 + 254545540396411068121102275373781285) +
    987851811980905754734911139265605468) + 663362024599145113434901207133569184)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 580082046155122469292555740256423 + 845809250799898568148908759835678206) +
    733668538807861740992962435589731673) + 54963858106877301079880659292923567) : ℚ), (-(10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * 4622819902409402129302813234899666106712 +
    468961292401670381191203274412250913) + 878004919392924243244774668167826465) +
    91910061052571061393504857952503904)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 16251546473 +
    194700554154764240007000624328494754) + 735019306472473957864981830652905040) +
    820209146483885483043855712418149838) + 345484859140693783819268765682691705) : ℚ), 1],
    [(5060876855055980605/386748432194319727806351168 : ℚ),
    (-735396534773600593810222890183795515/(10 ^ 36 * 6501591 +
    460889693626384598630925698147736684) : ℚ), ((10 ^ 36 * 166368246386344950 +
    591159225722381636097817607114164779)/(10 ^ 36 * 2777438013441462284440850 +
    604937006020438788723592683464948096) : ℚ), (-(10 ^ 36 * (10 ^ 36 * 1284027819859201 +
    321952915052221832359938046408000932) + 860819210848398441368422330766755098)/(10 ^ 36 * (10 ^
    36 * 100065465475097561552 + 131388231824749811725041712548593852) +
    438444137770143229004848208558740137) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    1894694755934690097426025351 + 948897734627668146178000518474086136) +
    978275072828481678976208548697438805)/(10 ^ 36 * (10 ^ 36 *
    381578435235933148647544666349263261 + 478195680293514283722141699745754390) +
    158610193536377474098645681407788844) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 154543710 +
    48239795724229413436246242604692257) + 713211809606672021852860629226362221) +
    252687621738482173751511375822011520)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 240260422865615 +
    720570045336788580292121344360650907) + 180574000449192020292922042577862405) +
    555531338830141191522857001878083911) : ℚ), (-(10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    712928270827127723051821263 + 358010375157542872047879721332053021) +
    870209024169257559657256153058498476) + 437815095239181079399320269608236603)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 9281312738481959508680891844102781 + 532948012798377090382540157370851307) +
    738696620925787855887398969435706768) + 879421729710036817278090548686777072) : ℚ), ((10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 24384 + 531339184959792555857587095014423144) +
    16708739617989404799498963441170866) + 28983572041637920942052886620283282) +
    543796699999692658208512049400135507)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 16251546473
    + 194700554154764240007000624328494754) + 735019306472473957864981830652905040) +
    820209146483885483043855712418149838) + 345484859140693783819268765682691705) : ℚ), ((10 ^ 36
    * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 1470951863724 + 111995736400569320503379179575313537) +
    882343427569714866265181275070954294) + 33012054473152040349849307435056339) +
    632248003082156519011915109200103313)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    98807122095602275929 + 102156100567520320109708035241531543) +
    493864860768298511364953241054615977) + 672000046346285030923455392645720806) +
    378783816603304820315930577119891159) : ℚ), 1]], [(111679599708296875/111679595056463872 : ℚ),
    (1839120225483830167988730119234375/1839120256916114339665596150448128 : ℚ), ((10 ^ 36 *
    5251279921041397839 + 307413682795473707708401636318671875)/(10 ^ 36 * 5251207295773008290 +
    345516059245953615181159485285597184) : ℚ), ((10 ^ 36 * (10 ^ 36 * 7817614490241996996260264 +
    705611308579041018883792858894721753) + 448263292439766003766293651573203125)/(10 ^ 36 * (10 ^
    36 * 7817841026300251554909774 + 853141459154225318767348974087067468) +
    690071859615366160699111184619536384) : ℚ), ((10 ^ 36 * (10 ^ 36 *
    11041042686224917495588676688346737889 + 994087971455853116960118626902615455) +
    978304211122033394058034762956853125)/(10 ^ 36 * (10 ^ 36 *
    11041042429144462961940530077886086788 + 96888334441235153914942510238237192) +
    700177375496238442996302043177549824) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    2085593948486247574 + 392754659623092813553336463983569275) +
    815976121458509487170508488388937113) + 987316233864509747022585747256171875)/(10 ^ 36 * (10 ^
    36 * (10 ^ 36 * 2085593996694463336 + 826883036110183155268105467194036091) +
    54441538662301790105973017543908278) + 328211150331516249110174619628732416) : ℚ), ((10 ^ 36 *
    (10 ^ 36 * (10 ^ 36 * 45318909855868942913480917207533112953 +
    847718742075636633496862162359901067) + 854594364198515075190280447786957419) +
    51414599789146865676507259653671875)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    45318907932595783034409427471160222138 + 323418496545247505456416096361636001) +
    95297331259043223239857041299454870) + 653334076078835016624138200572493824) : ℚ), ((10 ^ 36 *
    (10 ^ 36 * (10 ^ 36 * (10 ^ 36 * 1269652068218335 + 980793340956250546923775663652713673) +
    383318162027958201705519758206314078) + 839569053553362801227532667956120741) +
    4620366701860880372318960289453125)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    1269654241437542 + 865504134762678177267270890832428299) +
    446082732502735051768622964962977152) + 293810016174997869391623762195069718) +
    421723463611389836665484852175306752) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    1543861282743785561392221 + 189071367505001714188050648930367091) +
    638449504664240077394391478374651125) + 724160703608178990510089387599668) +
    497134426637817436415267498299359375)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    1543861236955934922388611 + 327592324945755051300599685222248573) +
    69621270963445586175507121167647347) + 311901432312710451884095964523659555) +
    679874961276704783643138529649754112) : ℚ), ((10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    5214708029605394868221078904290169 + 132523121672973089040370722217607061) +
    407946691258795879520518826995229185) + 93007768407534318011919823009961144) +
    960289205449076816892073669616171875)/(10 ^ 36 * (10 ^ 36 * (10 ^ 36 * (10 ^ 36 *
    5214699823257486465499075892367659 + 665178869520098969109793897076575970) +
    535914020353936164210777378485214836) + 62194613324890868241748913660074785) +
    865835840449124798526246721979154432) : ℚ)]⟩ }
/-- The instability certificates are accepted against the edited texts. -/
theorem shorts_unstable_check :
    checkInstabilityText (shortR1.text boardParsed) shortR1Inst = true ∧
      checkInstabilityText (shortR2.text boardParsed) shortR2Inst = true := by
  decide +kernel

/-- **Shorting `R1` or `R2` makes the board unstable**: some trajectory with zero input is
unbounded in the node potentials and branch currents. -/
theorem shorts_unstable :
    (∃ φ i, shortR1Parsed.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t))‖) atTop atTop) ∧
    (∃ φ i, shortR2Parsed.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t))‖) atTop atTop) := by
  refine ⟨NetlistInstabilityCert.Guarantee.exists_tendsto_norm_atTop (cert := shortR1Inst) ?_
      (by decide),
    NetlistInstabilityCert.Guarantee.exists_tendsto_norm_atTop (cert := shortR2Inst) ?_
      (by decide)⟩
  · exact NetlistInstabilityCert.guarantee_of_check
      (by
        have h := shorts_unstable_check.1
        rw [checkInstabilityText, Bool.and_eq_true] at h
        simpa [checkGrowthBoundText, shortR1_parse] using h.2)
  · exact NetlistInstabilityCert.guarantee_of_check
      (by
        have h := shorts_unstable_check.2
        rw [checkInstabilityText, Bool.and_eq_true] at h
        simpa [checkGrowthBoundText, shortR2_parse] using h.2)

/-- **No stability certificate exists for the shorted boards**: `checkText` rejects the edited
texts of `shortR1` and `shortR2` with every certificate. -/
theorem shorts_rejected (cert : NetlistCert) :
    checkText (shortR1.text boardParsed) cert = false ∧
      checkText (shortR2.text boardParsed) cert = false := by
  refine ⟨Bool.eq_false_iff.2 fun h => ?_, Bool.eq_false_iff.2 fun h => ?_⟩
  · have := checkInstabilityText_eq_false_of_checkText h (cert := shortR1Inst)
    rw [shorts_unstable_check.1] at this
    exact Bool.false_ne_true this.symm
  · have := checkInstabilityText_eq_false_of_checkText h (cert := shortR2Inst)
    rw [shorts_unstable_check.2] at this
    exact Bool.false_ne_true this.symm

end CslibFrontierTests.TIDA060021Edits
