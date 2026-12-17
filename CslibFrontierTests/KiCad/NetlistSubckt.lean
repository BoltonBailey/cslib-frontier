/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.DecideParse
import CslibFrontier.Languages.Electrical.NetlistSubckt
import CslibFrontier.Languages.Electrical.NetlistCertificate

/-! # KiCad exports read as hierarchical netlist text

Every check below is evaluated by the kernel (`decide +kernel`). The four committed KiCad
10.0.8 exports and model files (647 bytes total) are read from
`CslibFrontierTests/Data/KiCad/` with `include_str`, so the checks are about the committed files
themselves. To avoid a library-wide Lake `needs` edge on `CslibFrontierTests` that invalidates
every test module's cache trace, these fixtures do not declare `[[input_file]]` dependencies;
any future regeneration of those exports must update the SHA-256 table below (which directly
triggers a rebuild of this module):

| file | SHA-256 |
|---|---|
| `rc2/rc2.cir` | `d6244c04fbfdde39f1fbb2f8af35ab0eb730f635f4b365176c119d2249d2453e` |
| `rc2/rcstage.lib` | `21bb6dd5b697cc6cd666d690762a61f52f3153f7eeaf73be5b96855ddf495768` |
| `tiny/tiny.spice` | `f2b087d6bb55dfe7e2dccdcf231cf946d31fce6f7556b003af5a5b6d1893ecb8` |
| `tiny/opamp.lib` | `28c556ff1f80f018de0fdaf876b62eb563713a4b0685628dd9975d3bbf98bb43` |

* **Two RC stages from KiCad** (`rc2Text`): the SPICE export, by KiCad 10.0.8
  (`kicad-cli sch export netlist --format spice`), of the schematic
  `CslibFrontierTests/Data/KiCad/rc2/rc2.kicad_sch`: a voltage source driving two
  instances of the subcircuit `RCSTAGE` (`R = 1 kΩ`, `C = 1 µF`) of the model file
  `rcstage.lib`, in cascade.
  The export was run with the project directory mounted at `/srv/rc2` (`bwrap --dev-bind / /
  --tmpfs /srv --bind <dir> /srv/rc2 --chdir /srv/rc2 kicad-cli sch export netlist --format
  spice -o rc2.cir rc2.kicad_sch`), so the `.include` line names `/srv/rc2/rcstage.lib`; the
  files are in `CslibFrontierTests/Data/KiCad/rc2/`. The text flattens to the
  explicit netlist `rc2Parsed`, and a stability certificate is accepted for it, so every
  trajectory of the circuit described by the exported text with zero input converges
  exponentially to its operating point.
* **A KiCad export with hierarchical sheets** (`tinyText`): the export
  `CslibFrontierTests/Data/KiCad/tiny/tiny.spice` (KiCad 10.0.8). KiCad wrote the
  `.include` line with the absolute path of the model file on the machine it was exported on;
  that path was rewritten by hand to the relative `"opamp.lib"`. The rest of the export is
  unchanged. KiCad flattens the two instances of the sheet `stage.kicad_sch` itself (nets
  `/stage1/x`, `/stage2/x`, elements `R101`, `R201`), and leaves the op-amp symbol as a
  subcircuit call `XU1 … myop` of `opamp.lib`.

The other tests of the reader are in `CslibFrontierTests.NetlistSubckt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KiCad.NetlistSubckt

open Cslib.Electrical Cslib.Electrical.Text

/-! ### Two RC stages exported by KiCad -/

set_option linter.style.includeStr false in
/-- The SPICE export of `rc2.kicad_sch` by KiCad 10.0.8, the file `rc2.cir` (the two blanks at
the end of its `V1` line are KiCad's). -/
def rc2Text : String := include_str "../Data/KiCad/rc2/rc2.cir"

set_option linter.style.includeStr false in
/-- The model file `rcstage.lib`, under the name the export includes it by. -/
def rc2Files : List (List Char × String) :=
  [("/srv/rc2/rcstage.lib".toList, include_str "../Data/KiCad/rc2/rcstage.lib")]

/-- The flat netlist that `rc2Text` describes: the subcircuit's elements renamed as ngspice
does (`R.XU1.R1`, …), its ports connected to the instances' nodes. -/
abbrev rc2Parsed : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩,
                 ⟨2, 0, .capacitor (1/1000000)⟩, ⟨2, 3, .resistor 1000⟩,
                 ⟨3, 0, .capacitor (1/1000000)⟩] }
  probes := []
  nodeNames := ["/in".toList, "/mid".toList, "/out".toList]
  branchNames := ["V1".toList, "R.XU1.R1".toList, "C.XU1.C1".toList, "R.XU2.R1".toList,
    "C.XU2.C1".toList]

/-- **The reading of the exported text**, with its subcircuits flattened. -/
theorem rc2Text_parse : parseHier rc2Files rc2Text = .ok rc2Parsed := by
  decide_parse

/-- The certificate of the flattened `rc2Text` (from an untrusted exact generator). -/
def rc2Cert : NetlistCert where
  dec := {
    k := 2
    r := 6
    T := [[(5, 1)], [(7, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(4, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(6, 1)], [(7, 1)], [(5, 1)], [(0, 1)], [(2, 1)], [(1, 1)]]
    U := [[(7, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(2, 1)], [(6, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(6, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(7, 1)], [(0, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (1/1000000 : ℚ))], [(1, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/1000 : ℚ)), (2, 1)], [(3, 1)], [(0, (-1/1000 : ℚ)),
      (4, 1)], [(5, 1)]]
    UF := [[(0, (-1000))], [(1, (-1)), (3, (-1))], [(2, (-1)), (3, 1)], [(3, (-1000)), (5, 1)],
      [(4, (-1))], [(5, (-1))]]
    K := [[(0, (-1/1000 : ℚ)), (1, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (1/500 : ℚ)),
      (1, (-1/1000 : ℚ))], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (1, (1/1000 : ℚ))], []]
    A := [[-2000, 1000], [1000, -1000]] }
  real := { W := [[], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [],
              [(0, (-1))]]
            B := [[(0, 1000)], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(8589935/17179869184 : ℚ), (8589935/17179869184 : ℚ)], [(8589935/17179869184 : ℚ),
    (8589935/8589934592 : ℚ)]]
  lyap := ⟨⟨[[1], [1, 1]], [(8589935/17179869184 : ℚ), (8589935/17179869184 : ℚ)]⟩,
    ⟨[[1], [0, 1]], [(1073741875/1073741824 : ℚ), (1073741875/1073741824 : ℚ)]⟩⟩

/-- **The certificate is accepted** for the circuit described by the exported text. -/
theorem rc2Cert_check : rc2Cert.check rc2Parsed.netlist = true := by decide +kernel

/-- **The guarantee for the circuit described by the KiCad export**: `rc2Text` flattens to a
netlist whose operating point is exponentially stable (`NetlistCert.Guarantee`). -/
theorem rc2Text_guarantee : ∃ P, parseHier rc2Files rc2Text = .ok P ∧ rc2Cert.Guarantee P :=
  ⟨_, rc2Text_parse, NetlistCert.guarantee_of_check rc2Cert_check⟩

/-- Another model file under the same name: the certificate is no longer accepted. -/
example : (match parseHier [("/srv/rc2/rcstage.lib".toList,
    ".subckt RCSTAGE in out ref\nR1 in out 2k\nC1 out ref 1u\n.ends\n")] rc2Text with
    | .ok P => rc2Cert.check P.netlist
    | .error _ => false) = false := by
  decide +kernel

/-- Without the model file, the text is rejected. -/
example : (match parseHier [] rc2Text with
    | .ok _ => none
    | .error e => some e) = some "unknown file: /srv/rc2/rcstage.lib" := by
  decide +kernel

/-! ### A KiCad export with hierarchical sheets -/

set_option linter.style.includeStr false in
/-- The SPICE export by KiCad 10.0.8, the file `tiny.spice`, with its `.include` path rewritten
by hand from KiCad's absolute path to `"opamp.lib"`; the rest is KiCad's output (including the
blank at the end of its `V1` line). -/
def tinyText : String := include_str "../Data/KiCad/tiny/tiny.spice"

set_option linter.style.includeStr false in
/-- The model file `opamp.lib`, under the name the export includes it by. -/
def tinyFiles : List (List Char × String) :=
  [("opamp.lib".toList, include_str "../Data/KiCad/tiny/opamp.lib")]

/-- The export is accepted: the op-amp's internal node is `XU1.n1`, its elements are qualified
by `XU1`, and the unused ports `vp`, `vn` leave the nodes `/vp`, `/vn` out of the netlist. -/
example : (parseHier tinyFiles tinyText).toOption.map (fun P => (P.nodeNames, P.branchNames)) =
    some (["/in", "/mid", "/out1", "/fb", "XU1.n1", "/out2", "/stage1/x", "/stage2/x"].map
      String.toList,
      ["V1", "R1", "R.XU1.Rin", "G.XU1.G1", "R.XU1.R1", "C.XU1.C1", "E.XU1.E1", "R2", "R101",
        "C101", "R102", "R201", "C201", "R202"].map String.toList) := by
  decide +kernel

end CslibFrontierTests.KiCad.NetlistSubckt
