/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import CslibFrontier.Languages.Electrical.NetlistLines

/-!
# Netlist text for synchronous gate-level circuits

A reader (`Cslib.Digital.Text.parse`) for the netlists of `Cslib.Digital.Netlist`. The text
shares the lines, words, names and framing of the analog netlist text
(`CslibFrontier.Languages.Electrical.NetlistLines`: a title line, comment lines, one card per
line, and `.end`), but not the analog reader or its circuit model. The format itself is this
library's own.

## The grammar

The text is a list of lines, separated by `\n`; a line's words are separated by spaces, tabs or
carriage returns.

* The **first line is the title** and is ignored.
* Blank lines and **comment lines**, whose first word starts with `*`, are ignored.
* The netlist ends with a line `.end` (in either case) alone. A text without one is rejected,
  and so is any nonblank line after it.
* An **input line** `.input net` declares an input; inputs are numbered in the order of their
  lines.
* An **instance line** starts with the instance name, then its type (in either case), then the
  nets of its pins in a fixed order:

  | line | instance | pins |
  |---|---|---|
  | `name dff q d` | D flip-flop on the common clock | `Q`, `D` |
  | `name not y a` | `y = !a` | `Y`, `A` |
  | `name and y a b` | `y = a && b` | `Y`, `A`, `B` |
  | `name or y a b` | `y = a || b` | `Y`, `A`, `B` |
  | `name xor y a b` | `y = a ⊕ b` | `Y`, `A`, `B` |
  | `name xnor y a b` | `y = !(a ⊕ b)` | `Y`, `A`, `B` |
  | `name lut4 y a b c d init` | lookup table | `Y`, `I0`, `I1`, `I2`, `I3` |

  Flip-flops are numbered in the order of their lines.

* A **lookup table** (`Cslib.Digital.Op.lut4`, the `SB_LUT4` cell of the iCE40 FPGAs) ends with
  its truth table `init`: exactly `16` binary digits, the most significant first, as Yosys writes
  the parameter `LUT_INIT` (`Cslib.Digital.Text.initOf`). The output is bit
  `I0 + 2 I1 + 4 I2 + 8 I3` of `init`, so `1111000000000000` is `I2 && I3`. The netlist has no
  constant nets: a pin that the table ignores is still connected to some net.

**Names** of nets and instances are those of the analog text (`Cslib.Electrical.Text.isName`:
letters, digits and `_ - / + . #`, without `//`), compared exactly; an instance name must not
start with `.`, which marks a directive. Instance names are distinct.

**Nets.** Every net has exactly one driver: an input line, the pin `Q` of a flip-flop or the
pin `Y` of a gate. A net with two drivers, a pin connected to a net without a driver and two
instances with one name are rejected, with the name in the message.

**Combinational loops.** The gates may be written in any order: the reader sorts them so that
each gate comes after the gates driving its operands, keeping the written order where it can
(each step takes the first gate whose operands are all available). If no such order exists, the
gates contain a loop that does not pass through a flip-flop, and the text is rejected with the
nets of one such loop, as in `combinational loop: x -> y -> x`.

**Rejected.** Every other line is rejected with a message: other instance types, directives
other than `.input` and `.end`, wrong numbers of pins and malformed names. Syntax errors are
reported in line order. After parsing, resolution checks duplicate instance names, duplicate
drivers, undriven nets and finally combinational loops, in that order. Drivers are grouped as
inputs, flip-flops and gates. Instance names and uses are checked in flip-flop order before
gate order, so the first semantic error need not be on the earliest line.

## Main definitions

* `Cslib.Digital.Text.ParsedNetlist`: a netlist with the names of its nets and instances.
* `Cslib.Digital.Text.parse`: the reader.
* `Cslib.Digital.Text.initOf`: the truth table of a lookup table.

## Implementation notes

The whole reader is exposed, including its internal steps (`walk`, `loopFrom`, `firstDup`,
...): the round trip `Cslib.Digital.Text.parse_print` unfolds them in another module, and the
tests decide the reader's output on concrete texts with `decide +kernel`.
-/

@[expose] public section

namespace Cslib.Digital.Text

open Cslib.Electrical.Text (lines lower isName readCards)

/-! ### Cards -/

/-- A flip-flop line: the instance name and the nets of the pins `Q` and `D`. -/
structure FlipFlopCard where
  /-- The instance name. -/
  inst : List Char
  /-- The net of the output `Q`. -/
  q : List Char
  /-- The net of the input `D`. -/
  d : List Char
  deriving DecidableEq

/-- A gate line: the instance name, the net of the output `Y`, the gate and the nets of its
operands, in pin order. -/
structure GateCard where
  /-- The instance name. -/
  inst : List Char
  /-- The net of the output `Y`. -/
  out : List Char
  /-- The gate. -/
  op : Op
  /-- The nets of the operands, in pin order. -/
  args : List (List Char)
  deriving DecidableEq

/-- A line of the text that describes part of the circuit, with names not yet resolved. -/
inductive Card where
  /-- `.input net`. -/
  | input (net : List Char)
  /-- A flip-flop line. -/
  | dff (c : FlipFlopCard)
  /-- A gate line. -/
  | gate (c : GateCard)
  deriving DecidableEq

/-- The gate of type `k` (lower case), if there is one, other than a lookup table (whose line
also carries its truth table). -/
def opOf (k : List Char) : Option Op :=
  if k = "not".toList then some .not
  else if k = "and".toList then some .and
  else if k = "or".toList then some .or
  else if k = "xor".toList then some .xor
  else if k = "xnor".toList then some .xnor
  else none

/-- The truth table of a lookup table, written as `16` binary digits, the most significant
(bit `15`) first. -/
def initOf (w : List Char) : Option (BitVec 16) :=
  if h : w.length = 16 ∧ w.all (fun c => c == '0' || c == '1') = true then
    some ((BitVec.ofBoolListBE (w.map (· == '1'))).cast (by simpa using h.1))
  else none

/-- An instance line with instance name `inst` and the words `ws` after it. -/
def instCard (inst : List Char) : List (List Char) → Except String Card
  | [] => .error ("malformed instance: " ++ String.ofList inst)
  | k :: ws =>
    if !isName inst then .error ("malformed name: " ++ String.ofList inst) else
    if !ws.all isName then .error ("malformed net in " ++ String.ofList inst) else
    if lower k = "dff".toList then
      match ws with
      | [q, d] => .ok (.dff ⟨inst, q, d⟩)
      | _ => .error ("malformed dff: " ++ String.ofList inst)
    else
      match ws with
      | y :: as =>
        if lower k = "lut4".toList then
          match as with
          | [a, b, c, d, w] => match initOf w with
            | some v => .ok (.gate ⟨inst, y, .lut4 v, [a, b, c, d]⟩)
            | none => .error ("malformed LUT_INIT: " ++ String.ofList inst)
          | _ => .error ("wrong number of pins: " ++ String.ofList inst)
        else match opOf (lower k) with
        | some op =>
          if as.length = signature.Arity op then .ok (.gate ⟨inst, y, op, as⟩)
          else .error ("wrong number of pins: " ++ String.ofList inst)
        | none => .error ("unsupported instance: " ++ String.ofList inst ++ " " ++ String.ofList k)
      | [] => .error ("malformed instance: " ++ String.ofList inst)

/-- The card of a line other than a blank, comment or `.end` line, with first word `w` and
further words `ws`: an `.input` line or an instance line. -/
def cardOf (w : List Char) (ws : List (List Char)) : Except String Card :=
  if w.head? == some '.' then
    if lower w == ".input".toList then
      match ws with
      | [n] => if isName n then .ok (.input n) else .error "malformed .input"
      | _ => .error "malformed .input"
    else .error ("unsupported directive: " ++ String.ofList w)
  else instCard w ws

/-- The cards of the lines after the title, up to the `.end` line, which must be present, alone
on its line and followed by blank lines only (`Cslib.Electrical.Text.readCards`, the framing of
the analog text). -/
def cards : List (List Char) → Except String (List Card) := readCards cardOf

/-! ### Sorting the gates -/

/-- Whether the operands of a gate are all among the nets `avail`. -/
def ready (avail : List (List Char)) (c : GateCard) : Bool := c.args.all avail.contains

/-- The gate driving the first operand of `c` that is not yet available. -/
def blocker (avail : List (List Char)) (gs : List GateCard) (c : GateCard) : Option GateCard :=
  (c.args.find? (!avail.contains ·)).bind fun w => gs.find? (·.out == w)

/-- `k` steps from `c` along `blocker`. -/
def walk (avail : List (List Char)) (gs : List GateCard) : ℕ → GateCard → GateCard
  | 0, c => c
  | k + 1, c => match blocker avail gs c with
    | some c' => walk avail gs k c'
    | none => c

/-- The output nets of up to `k` gates along `blocker` from `c`, up to the return to `start`. -/
def loopFrom (avail : List (List Char)) (gs : List GateCard) (start : List Char) :
    ℕ → GateCard → List (List Char)
  | 0, _ => []
  | k + 1, c => match blocker avail gs c with
    | some c' => if c'.out = start then [c'.out] else c'.out :: loopFrom avail gs start k c'
    | none => []

/-- The message for gates `gs` none of which is ready: a loop of nets, found by walking along
the missing operands (every net has a driver, so the walk stays among `gs` and enters a loop). -/
def loopMessage (avail : List (List Char)) (gs : List GateCard) : String :=
  match gs with
  | [] => "combinational loop"
  | c :: _ =>
    let c' := walk avail gs gs.length c
    "combinational loop: " ++ String.ofList ([' ', '-', '>', ' '].intercalate
      (c'.out :: loopFrom avail gs c'.out gs.length c'))

/-- **Sorting the gates**: repeatedly take the first gate whose operands are available, from
the nets `avail`; `fuel` is the number of gates. A loop is rejected. -/
def schedule (avail : List (List Char)) : ℕ → List GateCard → Except String (List GateCard)
  | _, [] => .ok []
  | 0, _ :: _ => .error "combinational loop"
  | fuel + 1, gs =>
    match gs.find? (ready avail) with
    | some c => match schedule (avail ++ [c.out]) fuel (gs.erase c) with
      | .ok rest => .ok (c :: rest)
      | .error e => .error e
    | none => .error (loopMessage avail gs)

/-! ### Resolving names -/

/-- A netlist read from text: the circuit, with the names of its nets (inputs, flip-flop
outputs and gate outputs, in the order of their signal numbers) and of its instances. -/
structure ParsedNetlist where
  /-- The circuit. -/
  netlist : Netlist
  /-- The nets of the inputs. -/
  inputNames : List (List Char)
  /-- The instance names of the flip-flops. -/
  regInsts : List (List Char)
  /-- The nets of the flip-flop outputs `Q`. -/
  regNames : List (List Char)
  /-- The instance names of the gates, in sorted order. -/
  gateInsts : List (List Char)
  /-- The nets of the gate outputs `Y`, in sorted order. -/
  gateNames : List (List Char)
  deriving DecidableEq

/-- The names of all nets, in the order of their signal numbers. -/
def ParsedNetlist.netNames (P : ParsedNetlist) : List (List Char) :=
  P.inputNames ++ P.regNames ++ P.gateNames

/-- The first word that occurs twice in a list. -/
def firstDup : List (List Char) → Option (List Char)
  | [] => none
  | w :: ws => if ws.contains w then some w else firstDup ws

/-- The input nets of the cards. -/
def inputsOf (cs : List Card) : List (List Char) :=
  cs.filterMap fun | .input n => some n | _ => none

/-- The flip-flop cards. -/
def flipFlopsOf (cs : List Card) : List FlipFlopCard :=
  cs.filterMap fun | .dff c => some c | _ => none

/-- The gate cards. -/
def gatesOf (cs : List Card) : List GateCard :=
  cs.filterMap fun | .gate c => some c | _ => none

/-- The netlist of sorted gate cards, with nets numbered by `names`. -/
def toParsed (ins : List (List Char)) (ffs : List FlipFlopCard) (sorted : List GateCard) :
    ParsedNetlist :=
  let names := ins ++ ffs.map (·.q) ++ sorted.map (·.out)
  { netlist := { inputs := ins.length, next := ffs.map (names.idxOf ·.d)
                 gates := sorted.map fun c => (c.op, c.args.map names.idxOf) }
    inputNames := ins, regInsts := ffs.map (·.inst), regNames := ffs.map (·.q)
    gateInsts := sorted.map (·.inst), gateNames := sorted.map (·.out) }

/-- **Resolving the names of the cards**: check instance names and drivers, sort the gates and
number the nets. -/
def resolve (cs : List Card) : Except String ParsedNetlist :=
  let ins := inputsOf cs
  let ffs := flipFlopsOf cs
  let gs := gatesOf cs
  let drivers := ins ++ ffs.map (·.q) ++ gs.map (·.out)
  match firstDup (ffs.map (·.inst) ++ gs.map (·.inst)) with
  | some w => .error ("two instances named " ++ String.ofList w)
  | none =>
  match firstDup drivers with
  | some w => .error ("net with two drivers: " ++ String.ofList w)
  | none =>
  match (ffs.map (·.d) ++ gs.flatMap (·.args)).find? (!drivers.contains ·) with
  | some w => .error ("net without a driver: " ++ String.ofList w)
  | none =>
  match schedule (ins ++ ffs.map (·.q)) gs.length gs with
  | .error e => .error e
  | .ok sorted => .ok (toParsed ins ffs sorted)

/-- **The reader**: the netlist described by a text, or the reason it is rejected. The first line
is the title and is skipped. -/
def parse (s : String) : Except String ParsedNetlist :=
  match cards (lines s.toList).tail with
  | .ok cs => resolve cs
  | .error e => .error e

end Cslib.Digital.Text
