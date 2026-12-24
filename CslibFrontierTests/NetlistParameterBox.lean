/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistBoxCriterion
import CslibFrontier.Languages.Electrical.NetlistParameterBox
import CslibFrontier.Languages.Electrical.NetlistParameterBoxCriterion
import CslibFrontier.Tactic.DecideParse

/-!
# Tests: stability certificates over the parameters of a declaration

One synthetic circuit (`matchedText`): an amplifier of gain `1.5` drives its own input through a
divider `R1`, `R2` and an RC section. The loop gain is `1.5 R2 / (R1 + R2)`, and the circuit is
stable exactly when it is less than `1`, that is, for `R2 < 2 R1`. Every certificate is data that
the kernel checks (`decide +kernel`).

* **Matched resistors** (`matchedBox`): one parameter from `1 kΩ` to `10 kΩ` sets both. The loop
  gain is always `0.75`. A certificate over the parameter is accepted (`matchedBox_check`), so
  every instance is stable (`matchedBox_stable`), also at real values (`matchedBox_stable_real`).
  **No `NetlistBoxCert` exists** for the same declaration (`matchedBox_no_netlistBoxCert`): it
  treats the two values as independent, and `R1 = 1 kΩ`, `R2 = 10 kΩ` is unstable.
* **Two parameters that each set two elements** (`pairBox`): the second sets `R3` and, with the
  coefficient `10⁻¹²`, `C1`.
* **Edge cases**: a range with `lo = hi`; a range with `lo > hi`, which is rejected; a parameter
  that names no element, which changes nothing; a parameter that sets a source, which is rejected;
  and a `NetlistBoxCert` as a certificate with one leaf.
* **Independent resistors** (`splitBox`): an unstable instance rules out every certificate over the
  parameters.
* **The criterion**: a certificate exists for a part of the range, without giving one
  (`exists_check_partBox`), and the independent resistors have unstable real values
  (`splitBox_exists_unstable`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistParameterBox

open Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### The circuit -/

/-- An amplifier of gain `1.5` with a divider and an RC section in its loop. -/
def matchedText : String := ".title Amplifier of gain 1.5 with a matched divider
V1 s 0 dc 1
R1 out n 1k
R2 n s 1k
R3 n x 1k
C1 x 0 1n
E1 out 0 x 0 1.5
.end
"

/-- The netlist that `matchedText` describes. -/
abbrev matchedParsed : ParsedNetlist where
  netlist := { nodes := 4, inputs := 0
               branches := [
                 ⟨1, 0, .voltageSource 1 none⟩, ⟨2, 3, .resistor 1000⟩, ⟨3, 1, .resistor 1000⟩,
                 ⟨3, 4, .resistor 1000⟩, ⟨4, 0, .capacitor (1/1000000000)⟩,
                 ⟨2, 0, .vcvs (3/2) 4 0⟩] }
  probes := []
  nodeNames := ["s".toList, "out".toList, "n".toList, "x".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList, "R3".toList, "C1".toList, "E1".toList]

/-- The reading of the text. -/
theorem matchedText_parse : parse matchedText = .ok matchedParsed := by
  decide_parse

/-! ### Matched resistors -/

/-- One parameter sets both resistors of the divider. -/
abbrev matchedBox : ToleranceDecl := [⟨[("R1".toList, 1), ("R2".toList, 1)], 1000, 10000⟩]

/-- The structured decoupling of the centre. -/
def matchedDec : SparseDecouplingCert where
  k := 1
  r := 9
  T := [[(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  Tᵢ := [[(1, 1)],
   [(2, 1)],
   [(8, 1)],
   [(3, 1)],
   [(4, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(0, 1)],
   [(5, 1)]]
  U := [[(4, 1)],
   [(5, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(3, 1)],
   [(2, 1)]]
  Uᵢ := [[(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  LE := [[(0, 1)]]
  UE := [[(0, (1/1000000000 : ℚ))]]
  LF := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(4, (-1)), (5, 1)],
   [(3, 1), (6, 1)],
   [(5, (-1/3000 : ℚ)), (6, (1/3000 : ℚ)), (7, 1)],
   [(7, (-1500)), (8, 1)]]
  UF := [[(0, (-1)), (6, 1)],
   [(1, (-1)), (5, (-1))],
   [(2, (-1)), (8, 1)],
   [(3, (-1))],
   [(4, (-1))],
   [(5, (-3000)), (7, (-1))],
   [(6, (-3000)), (7, 1)],
   [(7, (-1/1500 : ℚ)), (8, (-1))],
   [(8, (-2500))]]
  K := [[(0, (-3/10000 : ℚ))],
   [(0, (1/5000 : ℚ))],
   [(0, (1/10000 : ℚ))],
   [],
   [(0, (-3/2 : ℚ))],
   [(0, (-1/5000 : ℚ))],
   [(0, (-3/10000 : ℚ))],
   [(0, (-9/10 : ℚ))],
   [(0, (1/10000 : ℚ))]]
  A := [[(-100000)]]

/-- The Lyapunov certificate for `1000 ≤ R ≤ 1600`. -/
def matchedLeaf1 : BoxLyapunovCert where
  P := [[(121/8 : ℚ)]]
  storage := [0, 0]
  mult := [25165824, 13041664]
  energy := ⟨[[1]],
    [(847/64 : ℚ)]⟩
  energyRem := [[(121/64 : ℚ)]]
  decay := ⟨[[1],
     [(-25/32 : ℚ), 1],
     [(847/32768 : ℚ), (-295/256 : ℚ), 1]],
    [9076736, 1949696, 1468416]⟩
  decayRem := [[(6666952/125 : ℚ), (-218824/125 : ℚ), (-1351/125 : ℚ)],
     [(-218824/125 : ℚ), (36231392/1125 : ℚ), (61846831/36000 : ℚ)],
     [(-1351/125 : ℚ), (61846831/36000 : ℚ), (2346858406231/36864000 : ℚ)]]

/-- The Lyapunov certificate for `1600 ≤ R ≤ 2500`. -/
def matchedLeaf2 : BoxLyapunovCert where
  P := [[(239/32 : ℚ)]]
  storage := [0, 0]
  mult := [7602176, 5799936]
  energy := ⟨[[1]],
    [(209/32 : ℚ)]⟩
  energyRem := [[(15/16 : ℚ)]]
  decay := ⟨[[1],
     [(-321/256 : ℚ), 1],
     [(59/512 : ℚ), (-447/1024 : ℚ), 1]],
    [2052096, 883712, 2854912]⟩
  decayRem := [[(2488862/125 : ℚ), (-5162/375 : ℚ), (17362/375 : ℚ)],
     [(-5162/375 : ℚ), (660369367/18000 : ℚ), (9220691/36000 : ℚ)],
     [(17362/375 : ℚ), (9220691/36000 : ℚ), (141817511413/1152000 : ℚ)]]

/-- The Lyapunov certificate for `2500 ≤ R ≤ 4000`. -/
def matchedLeaf3 : BoxLyapunovCert where
  P := [[(27/8 : ℚ)]]
  storage := [0, 0]
  mult := [3506176, 2572288]
  energy := ⟨[[1]],
    [(189/64 : ℚ)]⟩
  energyRem := [[(27/64 : ℚ)]]
  decay := ⟨[[1],
     [(-659/512 : ℚ), 1],
     [(789/512 : ℚ), (697/2048 : ℚ), 1]],
    [481280, 2945024, 1275904]⟩
  decayRem := [[(196088/25 : ℚ), (41092/75 : ℚ), (-332/75 : ℚ)],
     [(41092/75 : ℚ), (2907334909/28800 : ℚ), (-11851739/28800 : ℚ)],
     [(-332/75 : ℚ), (-11851739/28800 : ℚ), (12922081577/230400 : ℚ)]]

/-- The Lyapunov certificate for `4000 ≤ R ≤ 6400`. -/
def matchedLeaf4 : BoxLyapunovCert where
  P := [[(211/16 : ℚ)]]
  storage := [0, 0]
  mult := [7176192, 6553600]
  energy := ⟨[[1]],
    [(369/32 : ℚ)]⟩
  energyRem := [[(53/32 : ℚ)]]
  decay := ⟨[[1],
     [(829/2048 : ℚ), 1],
     [(829/512 : ℚ), (-107/2048 : ℚ), 1]],
    [5603328, 15843328, 1150976]⟩
  decayRem := [[(1941964/125 : ℚ), (-148988/125 : ℚ), (-225012/125 : ℚ)],
     [(-148988/125 : ℚ), (96320763217/144000 : ℚ), (-39586223/36000 : ℚ)],
     [(-225012/125 : ℚ), (-39586223/36000 : ℚ), (15008609909/288000 : ℚ)]]

/-- The Lyapunov certificate for `6400 ≤ R ≤ 10000`. -/
def matchedLeaf5 : BoxLyapunovCert where
  P := [[(153/8 : ℚ)]]
  storage := [0, 0]
  mult := [8159232, 6914048]
  energy := ⟨[[1]],
    [(67/4 : ℚ)]⟩
  energyRem := [[(19/8 : ℚ)]]
  decay := ⟨[[1],
     [(186298993/268435456 : ℚ), 1],
     [(617950821/536870912 : ℚ), (-630440245/2147483648 : ℚ), 1]],
    [(211043261/8 : ℚ), (1032295949/32 : ℚ), (903009043/1024 : ℚ)]⟩
  decayRem := [[(4414411/200 : ℚ), (-377281189/53687091200 : ℚ), (1861999319/107374182400 : ℚ)],
     [(-377281189/53687091200 : ℚ), (46984668071502513571945603/129703669268270284800 : ℚ),
       (1349924321698762271/259407338536540569600 : ℚ)],
     [(1861999319/107374182400 : ℚ), (1349924321698762271/259407338536540569600 : ℚ),
       (1375875122041950331084518331/33204139332677192908800 : ℚ)]]

/-- A certificate over the parameter: its range is cut into five. -/
def matchedCert : ParameterBoxCert where
  centre := [3000]
  dec := matchedDec
  real := ⟨[[(0, (-1/15000 : ℚ)), (1, (-1/3750 : ℚ))],
   [(0, (1/3750 : ℚ)), (1, (1/15000 : ℚ))],
   [(0, (-1/5000 : ℚ)), (1, (1/5000 : ℚ))],
   [],
   [],
   [(0, (-1/3750 : ℚ)), (1, (-1/15000 : ℚ))],
   [(0, (-1/15000 : ℚ)), (1, (-1/3750 : ℚ))],
   [(0, (-1/5 : ℚ)), (1, (1/5 : ℚ))],
   [(0, (-1/5000 : ℚ)), (1, (1/5000 : ℚ))]],
    [[(0, 200000), (1, (-200000))]]⟩
  lyap := .split 0 2500
    (.split 0 1600
      (.leaf (.leaf matchedLeaf1))
      (.leaf (.leaf matchedLeaf2)))
    (.split 0 4000
      (.leaf (.leaf matchedLeaf3))
      (.split 0 6400
        (.leaf (.leaf matchedLeaf4))
        (.leaf (.leaf matchedLeaf5))))

/-- **The certificate over the parameter is accepted.** -/
theorem matchedBox_check : matchedCert.check matchedBox matchedParsed = true := by decide +kernel

/-- **Every instance is stable**, with the same constants. -/
theorem matchedBox_stable : ∃ M α : ℝ, 0 < α ∧ ∀ θ, matchedBox.Admits θ →
    (matchedBox.substitute θ matchedParsed).netlist.IsStableWith
      (realOfSparse matchedCert.dec.k _ matchedCert.dec.Uᵢ) M α :=
  ParameterBoxCert.exists_stable_of_check matchedBox_check

/-- **So is the circuit at every real value of the parameter.** -/
theorem matchedBox_stable_real : ∃ M α : ℝ, 0 < α ∧ ∀ θ, matchedBox.AdmitsReal θ →
    Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState (matchedParsed.netlist.mnaWithValues
      ((matchedBox.valueRanges matchedParsed).map (·.branch))
      (matchedBox.realValue matchedParsed θ)) M α :=
  ParameterBoxCert.exists_stable_of_check_real matchedBox_check

/-! ### No certificate for independent values -/

/-- The same ranges with one parameter for each resistor. -/
abbrev splitBox : ToleranceDecl :=
  [⟨[("R1".toList, 1)], 1000, 10000⟩, ⟨[("R2".toList, 1)], 1000, 10000⟩]

/-- The structured decoupling of the unstable instance. -/
def mismatchDec : SparseDecouplingCert where
  k := 1
  r := 9
  T := [[(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  Tᵢ := [[(1, 1)],
   [(2, 1)],
   [(8, 1)],
   [(3, 1)],
   [(4, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(0, 1)],
   [(5, 1)]]
  U := [[(4, 1)],
   [(5, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(3, 1)],
   [(2, 1)]]
  Uᵢ := [[(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  LE := [[(0, 1)]]
  UE := [[(0, (1/1000000000 : ℚ))]]
  LF := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(4, (-1)), (5, 1)],
   [(3, 1), (6, 1)],
   [(5, (-1/1000 : ℚ)), (6, (1/10000 : ℚ)), (7, 1)],
   [(7, (-10000/11 : ℚ)), (8, 1)]]
  UF := [[(0, (-1)), (6, 1)],
   [(1, (-1)), (5, (-1))],
   [(2, (-1)), (8, 1)],
   [(3, (-1))],
   [(4, (-1))],
   [(5, (-1000)), (7, (-1))],
   [(6, (-10000)), (7, 1)],
   [(7, (-11/10000 : ℚ)), (8, (-1))],
   [(8, (-21000/11 : ℚ))]]
  K := [[(0, (-1/8400 : ℚ))],
   [(0, (13/42000 : ℚ))],
   [(0, (-1/5250 : ℚ))],
   [],
   [(0, (-3/2 : ℚ))],
   [(0, (-13/42000 : ℚ))],
   [(0, (-1/8400 : ℚ))],
   [(0, (-25/21 : ℚ))],
   [(0, (-1/5250 : ℚ))]]
  A := [[(4000000/21 : ℚ)]]

/-- The instability certificate of that instance. -/
def mismatchCert : NetlistInstabilityCert where
  dec := mismatchDec
  z₀ := [1, (-3/8 : ℚ), (-1/4 : ℚ), (-1/4 : ℚ), (-1/8000 : ℚ), (-1/8000 : ℚ), (-1/8000 : ℚ), 0,
    0, (1/8000 : ℚ)]
  P := [[(-8388071/8388608 : ℚ)]]
  inst := ⟨95232, [1],
    ⟨[[1]],
      [(65535998723/344064 : ℚ)]⟩⟩

/-- The instance `R1 = 1 kΩ`, `R2 = 10 kΩ` is unstable. -/
theorem mismatch_check :
    mismatchCert.check (splitBox.substitute [1000, 10000] matchedParsed).netlist = true := by
  decide +kernel

/-- An unstable instance rules out every certificate over the parameters. -/
theorem splitBox_check_eq_false (cert : ParameterBoxCert) :
    cert.check splitBox matchedParsed = false :=
  ParameterBoxCert.check_eq_false_of_instability (by decide +kernel) mismatch_check
    (by decide +kernel) cert

/-- **No `NetlistBoxCert` exists for the matched resistors.** It would prove stability for all
independent values in the two ranges, so there would be one for `splitBox` too. -/
theorem matchedBox_no_netlistBoxCert (cert : NetlistBoxCert) :
    cert.check matchedBox matchedParsed = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hP : matchedParsed.netlist.check = true := by decide +kernel
  have hr : matchedBox.valueRanges matchedParsed = splitBox.valueRanges matchedParsed := by
    decide +kernel
  have hs := (NetlistBoxCert.exists_check_iff hP).1 ⟨cert, h⟩
  rw [hr] at hs
  obtain ⟨cert', h'⟩ := (NetlistBoxCert.exists_check_iff hP).2 hs
  exact Bool.false_ne_true ((NetlistBoxCert.check_eq_false_of_instability (by decide +kernel)
    mismatch_check (by decide +kernel) cert').symm.trans h')

/-! ### Two parameters that each set two elements -/

/-- The first parameter sets the divider; the second is the resistance `R3` in ohms and the
capacitance `C1` in picofarads. -/
abbrev pairBox : ToleranceDecl :=
  [⟨[("R1".toList, 1), ("R2".toList, 1)], 1000, 10000⟩,
   ⟨[("R3".toList, 1), ("C1".toList, (1/1000000000000 : ℚ))], 1000, 4000⟩]

/-- The structured decoupling of the centre. -/
def pairDec : SparseDecouplingCert where
  k := 1
  r := 9
  T := [[(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  Tᵢ := [[(1, 1)],
   [(2, 1)],
   [(8, 1)],
   [(3, 1)],
   [(4, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(0, 1)],
   [(5, 1)]]
  U := [[(4, 1)],
   [(5, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(6, 1)],
   [(7, 1)],
   [(9, 1)],
   [(3, 1)],
   [(2, 1)]]
  Uᵢ := [[(3, 1)],
   [(4, 1)],
   [(9, 1)],
   [(8, 1)],
   [(0, 1)],
   [(1, 1)],
   [(5, 1)],
   [(6, 1)],
   [(2, 1)],
   [(7, 1)]]
  LE := [[(0, 1)]]
  UE := [[(0, (1/500000000 : ℚ))]]
  LF := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(4, (-1)), (5, 1)],
   [(3, 1), (6, 1)],
   [(5, (-1/3000 : ℚ)), (6, (1/3000 : ℚ)), (7, 1)],
   [(7, (-1500)), (8, 1)]]
  UF := [[(0, (-1)), (6, 1)],
   [(1, (-1)), (5, (-1))],
   [(2, (-1)), (8, 1)],
   [(3, (-1))],
   [(4, (-1))],
   [(5, (-3000)), (7, (-1))],
   [(6, (-3000)), (7, 1)],
   [(7, (-1/1500 : ℚ)), (8, (-1))],
   [(8, (-3500))]]
  K := [[(0, (-1/3500 : ℚ))],
   [(0, (3/14000 : ℚ))],
   [(0, (1/14000 : ℚ))],
   [],
   [(0, (-3/2 : ℚ))],
   [(0, (-3/14000 : ℚ))],
   [(0, (-1/3500 : ℚ))],
   [(0, (-6/7 : ℚ))],
   [(0, (1/14000 : ℚ))]]
  A := [[(-250000/7 : ℚ)]]

/-- The Lyapunov certificate for `1000 ≤ R ≤ 1600`. -/
def pairLeaf1 : BoxLyapunovCert where
  P := [[(77/2 : ℚ)]]
  storage := [0, 0, 0, (-18522046464)]
  mult := [21757952, 15073280, 76546048, 92358976733184]
  energy := ⟨[[1]],
    [(559/32 : ℚ)]⟩
  energyRem := [[(156825221/62500000 : ℚ)]]
  decay := ⟨[[1],
     [(-591262509/1073741824 : ℚ), 1],
     [(-335705765/1073741824 : ℚ), (-668857663/1073741824 : ℚ), 1],
     [(-8477463/16777216 : ℚ), (-779969075/134217728 : ℚ), (-657003903/268435456 : ℚ), 1],
     [(485152809/4194304 : ℚ), (-122632511/65536 : ℚ), (315970691/65536 : ℚ),
       (-323462521/524288 : ℚ), 1]],
    [(1019527513/128 : ℚ), (763723987/512 : ℚ), (784940115/2048 : ℚ), (924753375/32 : ℚ),
      65431694868480]⟩
  decayRem := [[(1080122876079/98000000 : ℚ), (71784674415799/315680096256000000 : ℚ),
       (97448203777951/315680096256000000 : ℚ), (672838370119/1644167168000000 : ℚ),
       (-1577546429/67108864000 : ℚ)],
     [(71784674415799/315680096256000000 : ℚ),
       (7352693782088287616841109845119/1016876767063239032832000000 : ℚ),
       (-852221056891836579601369/1016876767063239032832000000 : ℚ),
       (-13816051356955117860987/1765411053929234432000000 : ℚ),
       (-209589408844167933383/72057594037927936000 : ℚ)],
     [(97448203777951/315680096256000000 : ℚ),
       (-852221056891836579601369/1016876767063239032832000000 : ℚ),
       (35938375654055314907179155658601/4067507068252956131328000000 : ℚ),
       (233642441674603976042209/56493153725735501824000000 : ℚ),
       (198328461221905889633/72057594037927936000 : ℚ)],
     [(672838370119/1644167168000000 : ℚ),
       (-13816051356955117860987/1765411053929234432000000 : ℚ),
       (233642441674603976042209/56493153725735501824000000 : ℚ),
       (73704389477590726481706715896789/112986307451471003648000000 : ℚ),
       (46649837804362415999/4503599627370496000 : ℚ)],
     [(-1577546429/67108864000 : ℚ), (-209589408844167933383/72057594037927936000 : ℚ),
       (198328461221905889633/72057594037927936000 : ℚ),
       (46649837804362415999/4503599627370496000 : ℚ),
       (3802673138092335738695372951/2251799813685248 : ℚ)]]

/-- The Lyapunov certificate for `1600 ≤ R ≤ 2500`. -/
def pairLeaf2 : BoxLyapunovCert where
  P := [[(189/8 : ℚ)]]
  storage := [0, 0, 0, (-10200547328)]
  mult := [11796480, 9109504, 37224448, 114898965102592]
  energy := ⟨[[1]],
    [(47/4 : ℚ)]⟩
  energyRem := [[(26163323/15625000 : ℚ)]]
  decay := ⟨[[1],
     [(-604300657/536870912 : ℚ), 1],
     [(-860046409/1073741824 : ℚ), (-678152269/2147483648 : ℚ), 1],
     [(-568272147/536870912 : ℚ), (-922618057/268435456 : ℚ), (715608449/4294967296 : ℚ), 1],
     [(483288575/2097152 : ℚ), (-15861683/8192 : ℚ), (335890037/131072 : ℚ),
       (-418237443/262144 : ℚ), 1]],
    [(488576923/256 : ℚ), (954190233/512 : ℚ), (662576961/512 : ℚ), (415110587/32 : ℚ),
      64596466204672]⟩
  decayRem := [[(161311939547/28000000 : ℚ), (439969738313/6442450944000000 : ℚ),
       (7724007416743/90194313216000000 : ℚ), (209833697417/2147483648000000 : ℚ),
       (90796431561/469762048000 : ℚ)],
     [(439969738313/6442450944000000 : ℚ),
       (904729758044539641557451760723/72634054790231359488000000 : ℚ),
       (-18990486866659715030821/145268109580462718976000000 : ℚ),
       (100630908699093852281107/24211351596743786496000000 : ℚ),
       (45364457135698199111/252201579132747776000 : ℚ)],
     [(7724007416743/90194313216000000 : ℚ),
       (-18990486866659715030821/145268109580462718976000000 : ℚ),
       (9542131153438094734827054004823/332041393326771929088000000 : ℚ),
       (-124952843140923912708803/96845406386975145984000000 : ℚ),
       (-1281844733626248510097/504403158265495552000 : ℚ)],
     [(209833697417/2147483648000000 : ℚ),
       (100630908699093852281107/24211351596743786496000000 : ℚ),
       (-124952843140923912708803/96845406386975145984000000 : ℚ),
       (237076415382315902073236774345089/1033017668127734890496000000 : ℚ),
       (-1735438003033052602889/126100789566373888000 : ℚ)],
     [(90796431561/469762048000 : ℚ), (45364457135698199111/252201579132747776000 : ℚ),
       (-1281844733626248510097/504403158265495552000 : ℚ),
       (-1735438003033052602889/126100789566373888000 : ℚ),
       (1909052363696285520748702181/1125899906842624 : ℚ)]]

/-- The Lyapunov certificate for `2500 ≤ R ≤ 4000`. -/
def pairLeaf3 : BoxLyapunovCert where
  P := [[(111/4 : ℚ)]]
  storage := [0, 0, 0, (-11072962560)]
  mult := [10682368, 8323072, 44564480, 162727720910848]
  energy := ⟨[[1]],
    [(467/32 : ℚ)]⟩
  energyRem := [[(26041093/12500000 : ℚ)]]
  decay := ⟨[[1],
     [(-918601785/8589934592 : ℚ), 1],
     [(913738195/1073741824 : ℚ), (500387295/1073741824 : ℚ), 1],
     [(-1063065349/268435456 : ℚ), (-994548397/2147483648 : ℚ), (139619125/67108864 : ℚ), 1],
     [(833014639/4194304 : ℚ), (-376525815/524288 : ℚ), (40729927/16384 : ℚ),
       (-28163311/16384 : ℚ), 1]],
    [(267630845/512 : ℚ), (1033851665/128 : ℚ), (867754737/256 : ℚ), (146275327/8 : ℚ),
      81392507158528]⟩
  decayRem := [[(1799029386027/392000000 : ℚ), (-268339281241529/10101763080192000000 : ℚ),
       (17865400481363/1262720385024000000 : ℚ), (-97238850577623/105226698752000000 : ℚ),
       (3396337711/1879048192000 : ℚ)],
     [(-268339281241529/10101763080192000000 : ℚ),
       (13316605657270739795617471815348883/260320452368189192404992000000 : ℚ),
       (-66130719963992112890694001/32540056546023649050624000000 : ℚ),
       (284692875007336072279007/903890459611768029184000000 : ℚ),
       (76932398656843097617801/16140901064495857664000 : ℚ)],
     [(17865400481363/1262720385024000000 : ℚ),
       (-66130719963992112890694001/32540056546023649050624000000 : ℚ),
       (112975719724678206696569297741047/4067507068252956131328000000 : ℚ),
       (-2149443541158816555026783/225972614902942007296000000 : ℚ),
       (-12032174290457749170147/2017612633061982208000 : ℚ)],
     [(-97238850577623/105226698752000000 : ℚ),
       (284692875007336072279007/903890459611768029184000000 : ℚ),
       (-2149443541158816555026783/225972614902942007296000000 : ℚ),
       (135038664873841844901010883779007/451945229805884014592000000 : ℚ),
       (-32547554634310013652239/504403158265495552000 : ℚ)],
     [(3396337711/1879048192000 : ℚ),
       (76932398656843097617801/16140901064495857664000 : ℚ),
       (-12032174290457749170147/2017612633061982208000 : ℚ),
       (-32547554634310013652239/504403158265495552000 : ℚ),
       (19581533768726435859766735971/9007199254740992 : ℚ)]]

/-- The Lyapunov certificate for `4000 ≤ R ≤ 6400`. -/
def pairLeaf4 : BoxLyapunovCert where
  P := [[(81/4 : ℚ)]]
  storage := [0, 0, 0, (-8657043456)]
  mult := [6062080, 4521984, 36175872, 173722837188608]
  energy := ⟨[[1]],
    [(649/64 : ℚ)]⟩
  energyRem := [[(181541443/125000000 : ℚ)]]
  decay := ⟨[[1],
     [(854476627/536870912 : ℚ), 1],
     [(783317433/536870912 : ℚ), (-775696751/8589934592 : ℚ), 1],
     [(-707094129/2147483648 : ℚ), (-179519495/17179869184 : ℚ), (966064089/268435456 : ℚ),
       1],
     [(605279685/1048576 : ℚ), (-89370061/32768 : ℚ), (790962857/262144 : ℚ),
       (-145960003/131072 : ℚ), 1]],
    [(90595959/32 : ℚ), (826509351/256 : ℚ), (256638597/256 : ℚ), (656576483/32 : ℚ),
      111297641447424]⟩
  decayRem := [[(110270766337/24500000 : ℚ), (-12897956656813/13153337344000000 : ℚ),
       (-42785308655687/13153337344000000 : ℚ), (-1134912470129/52613349376000000 : ℚ),
       (-1405521521/29360128000 : ℚ)],
     [(-12897956656813/13153337344000000 : ℚ),
       (4528614995298351075285979062833/63554797941452439552000000 : ℚ),
       (-154046809658109599500333/63554797941452439552000000 : ℚ),
       (-56911490036286408789737/84739730588603252736000000 : ℚ),
       (43452915881270606429/15762598695796736000 : ℚ)],
     [(-42785308655687/13153337344000000 : ℚ),
       (-154046809658109599500333/63554797941452439552000000 : ℚ),
       (1672977601816485143265366926047609/130160226184094596202496000000 : ℚ),
       (-251350961610070334629512437/86773484122729730801664000000 : ℚ),
       (1321442744859109909/63050394783186944000 : ℚ)],
     [(-1134912470129/52613349376000000 : ℚ),
       (-56911490036286408789737/84739730588603252736000000 : ℚ),
       (-251350961610070334629512437/86773484122729730801664000000 : ℚ),
       (25440324740002155589740896382903041/57848989415153153867776000000 : ℚ),
       (-3145390956936903386261/126100789566373888000 : ℚ)],
     [(-1405521521/29360128000 : ℚ), (43452915881270606429/15762598695796736000 : ℚ),
       (1321442744859109909/63050394783186944000 : ℚ),
       (-3145390956936903386261/126100789566373888000 : ℚ),
       (101884848563963362787313911/35184372088832 : ℚ)]]

/-- The Lyapunov certificate for `6400 ≤ R ≤ 10000` and `1000 ≤ R3 ≤ 2000`. -/
def pairLeaf5 : BoxLyapunovCert where
  P := [[(241/16 : ℚ)]]
  storage := [0, 0, 0, (-5972688896)]
  mult := [3588096, 3211264, 58195968, 415615395299328]
  energy := ⟨[[1]],
    [(509/64 : ℚ)]⟩
  energyRem := [[(142085763/125000000 : ℚ)]]
  decay := ⟨[[1],
     [(447353081/536870912 : ℚ), 1],
     [(9551633/8388608 : ℚ), (-382951189/1073741824 : ℚ), 1],
     [(-442577027/8589934592 : ℚ), (181039275/2147483648 : ℚ), (53362139/16777216 : ℚ), 1],
     [(547375235/1048576 : ℚ), (-1019171775/524288 : ℚ), (726711953/262144 : ℚ),
       (-825782027/1048576 : ℚ), 1]],
    [(718828327/64 : ℚ), (324770089/32 : ℚ), (417785607/1024 : ℚ), (318149559/8 : ℚ),
      135108356079616]⟩
  decayRem := [[(1441213/320 : ℚ), (3039931897/3607772528640 : ℚ), (-49259107/11274289152 : ℚ),
       (-1836362369/19241453486080 : ℚ), (51231274079/8388608000 : ℚ)],
     [(3039931897/3607772528640 : ℚ),
       (347087999349880450032293267/5810724383218508759040 : ℚ),
       (-89061521923729121/18158513697557839872 : ℚ),
       (-11695717112271320683/30990530043832046714880 : ℚ),
       (97574131539249586279/4503599627370496000 : ℚ)],
     [(-49259107/11274289152 : ℚ), (-89061521923729121/18158513697557839872 : ℚ),
       (107539813770850773021338341/11621448766437017518080 : ℚ),
       (2523987997070824583/7747632510958011678720 : ℚ),
       (-10702638103899838327/2251799813685248000 : ℚ)],
     [(-1836362369/19241453486080 : ℚ),
       (-11695717112271320683/30990530043832046714880 : ℚ),
       (2523987997070824583/7747632510958011678720 : ℚ),
       (28859063086339250072743393671/33056565380087516495872 : ℚ),
       (205325539531310994803/72057594037927936000 : ℚ)],
     [(51231274079/8388608000 : ℚ), (97574131539249586279/4503599627370496000 : ℚ),
       (-10702638103899838327/2251799813685248000 : ℚ),
       (205325539531310994803/72057594037927936000 : ℚ),
       (122700468519932768507850173/35184372088832 : ℚ)]]

/-- The Lyapunov certificate for `6400 ≤ R ≤ 10000` and `2000 ≤ R3 ≤ 4000`. -/
def pairLeaf6 : BoxLyapunovCert where
  P := [[(151/8 : ℚ)]]
  storage := [0, 0, 0, (-8724152320)]
  mult := [3555328, 2736128, 33030144, 227598906949632]
  energy := ⟨[[1]],
    [(33/2 : ℚ)]⟩
  energyRem := [[(19/8 : ℚ)]]
  decay := ⟨[[1],
     [(886085731/1073741824 : ℚ), 1],
     [(147256641/134217728 : ℚ), (-310025879/1073741824 : ℚ), 1],
     [(-521654211/1073741824 : ℚ), (346581599/268435456 : ℚ), (592511209/134217728 : ℚ), 1],
     [(-439584035/524288 : ℚ), (587044171/262144 : ℚ), (163838499/262144 : ℚ),
       (-1031141607/8388608 : ℚ), 1]],
    [(337460235/32 : ℚ), (673143399/64 : ℚ), (801275253/2048 : ℚ), (425835293/16 : ℚ),
      384610749382656]⟩
  decayRem := [[(885555/224 : ℚ), (3124509355/721554505728 : ℚ), (-132617957/64424509440 : ℚ),
       (155193411/1202590842880 : ℚ), (-39280485141/14680064000 : ℚ)],
     [(3124509355/721554505728 : ℚ),
       (182095625378857575578146981/3873816255479005839360 : ℚ),
       (1942645288346631703/484227031934875729920 : ℚ),
       (-17651741483388488261/3873816255479005839360 : ℚ),
       (51646199358551520993/15762598695796736000 : ℚ)],
     [(-132617957/64424509440 : ℚ), (1942645288346631703/484227031934875729920 : ℚ),
       (21143220092013686145376539/2582544170319337226240 : ℚ),
       (5761229777471821403/1936908127739502919680 : ℚ),
       (-32831224707321625743/15762598695796736000 : ℚ)],
     [(155193411/1202590842880 : ℚ), (-17651741483388488261/3873816255479005839360 : ℚ),
       (5761229777471821403/1936908127739502919680 : ℚ),
       (28195375656139439466960467/40352252661239644160 : ℚ),
       (1069999535670280586319/63050394783186944000 : ℚ)],
     [(-39280485141/14680064000 : ℚ), (51646199358551520993/15762598695796736000 : ℚ),
       (-32831224707321625743/15762598695796736000 : ℚ),
       (1069999535670280586319/63050394783186944000 : ℚ),
       (11115709118400456088726012107/1125899906842624 : ℚ)]]

/-- A certificate over two parameters: the range of the first is cut four times and,
in the last part, that of the second once. -/
def pairCert : ParameterBoxCert where
  centre := [3000, 2000]
  dec := pairDec
  real := ⟨[[(0, (-1/10500 : ℚ)), (1, (-1/4200 : ℚ)), (2, (1/7000 : ℚ))],
   [(0, (1/4200 : ℚ)), (1, (1/10500 : ℚ)), (2, (1/7000 : ℚ))],
   [(0, (-1/7000 : ℚ)), (1, (1/7000 : ℚ)), (2, (-1/3500 : ℚ))],
   [],
   [],
   [(0, (-1/4200 : ℚ)), (1, (-1/10500 : ℚ)), (2, (-1/7000 : ℚ))],
   [(0, (-1/10500 : ℚ)), (1, (-1/4200 : ℚ)), (2, (1/7000 : ℚ))],
   [(0, (-2/7 : ℚ)), (1, (2/7 : ℚ)), (2, (3/7 : ℚ))],
   [(0, (-1/7000 : ℚ)), (1, (1/7000 : ℚ)), (2, (-1/3500 : ℚ))]],
    [[(0, (500000/7 : ℚ)), (1, (-500000/7 : ℚ)), (2, (1000000/7 : ℚ)), (3, 500000000)]]⟩
  lyap := .split 0 2500
    (.split 0 1600
      (.leaf (.leaf pairLeaf1))
      (.leaf (.leaf pairLeaf2)))
    (.split 0 4000
      (.leaf (.leaf pairLeaf3))
      (.split 0 6400
        (.leaf (.leaf pairLeaf4))
        (.split 1 2000
          (.leaf (.leaf pairLeaf5))
          (.leaf (.leaf pairLeaf6)))))

/-- The certificate over both parameters is accepted. -/
theorem pairBox_check : pairCert.check pairBox matchedParsed = true := by decide +kernel

/-! ### Edge cases -/

/-- The Lyapunov certificate for `R = 2000`. -/
def fixedLeaf : BoxLyapunovCert where
  P := [[(201/32 : ℚ)]]
  storage := [0, 0]
  mult := [5079040, 4980736]
  energy := ⟨[[1]],
    [(11/2 : ℚ)]⟩
  energyRem := [[(25/32 : ℚ)]]
  decay := ⟨[[1],
     [(-517/512 : ℚ), 1],
     [(993/8192 : ℚ), (-335/1024 : ℚ), 1]],
    [1882112, 798720, 2478080]⟩
  decayRem := [[(639146/25 : ℚ), (-80186/75 : ℚ), (20059/300 : ℚ)],
     [(-80186/75 : ℚ), (1029886753/28800 : ℚ), (-65237453/460800 : ℚ)],
     [(20059/300 : ℚ), (-65237453/460800 : ℚ), (810155503753/7372800 : ℚ)]]

/-- **A `NetlistBoxCert`** for the range `[1 kΩ, 1.6 kΩ]` is also a certificate over the parameter.
-/
example : (NetlistBoxCert.toParameterBoxCert { matchedCert with lyap := .leaf matchedLeaf1 }).check
    [⟨[("R1".toList, 1), ("R2".toList, 1)], 1000, 1600⟩] matchedParsed = true :=
  NetlistBoxCert.check_toParameterBoxCert (by decide +kernel) (by decide +kernel)

/-- **`lo = hi`** is a fixed value. -/
example : ParameterBoxCert.check { matchedCert with lyap := .leaf (.leaf fixedLeaf) }
    [⟨[("R1".toList, 1), ("R2".toList, 1)], 2000, 2000⟩] matchedParsed = true := by
  decide +kernel

/-- **`lo > hi`** is rejected, for every certificate. -/
example (cert : ParameterBoxCert) :
    cert.check [⟨[("R1".toList, 1), ("R2".toList, 1)], 10000, 1000⟩] matchedParsed = false := by
  norm_num [ParameterBoxCert.check]

/-- **A parameter that names no element** changes nothing: the same certificate is accepted. -/
example : matchedCert.check (matchedBox ++ [⟨[("R9".toList, 1)], 1, 2⟩]) matchedParsed = true := by
  decide +kernel

/-- **A parameter that sets a source** is rejected, for every certificate. -/
example (cert : ParameterBoxCert) :
    cert.check (matchedBox ++ [⟨[("V1".toList, 1)], 1, 2⟩]) matchedParsed = false := by
  by_contra h
  simp only [Bool.not_eq_false, ParameterBoxCert.check, Bool.and_eq_true] at h
  have := fun r hr => ToleranceDecl.isSome_value?_of_substitute
    ((ValueRangeCert.checkReduction_iff.1 h.1.2).2.1.2 r hr).2.1
  revert this
  decide +kernel

/-! ### The criterion -/

/-- The matched resistors from `2 kΩ` to `5 kΩ`. -/
abbrev partBox : ToleranceDecl := [⟨[("R1".toList, 1), ("R2".toList, 1)], 2000, 5000⟩]

/-- **A certificate exists for a part of the range**, because the circuit is stable there. -/
theorem exists_check_partBox :
    ∃ cert : ParameterBoxCert, cert.check partBox matchedParsed = true := by
  obtain ⟨M, α, hα, H⟩ := matchedBox_stable_real
  refine (ParameterBoxCert.exists_check_iff (by decide +kernel)).2
    ⟨by decide +kernel, by decide +kernel, fun θ hθ => ⟨M, α, hα, H θ fun i hi => ?_⟩⟩
  obtain rfl : i = 0 := by simpa using hi
  have := hθ 0 (by simp)
  norm_num [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd] at this ⊢
  constructor <;> linarith

/-- **Independent resistors have unstable real values**, because no certificate exists. -/
theorem splitBox_exists_unstable : ∃ θ, splitBox.AdmitsReal θ ∧ ∀ M α : ℝ, 0 < α →
    ¬Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState
      (matchedParsed.netlist.mnaWithValues ((splitBox.valueRanges matchedParsed).map (·.branch))
        (splitBox.realValue matchedParsed θ)) M α := by
  by_contra! h
  obtain ⟨cert, hc⟩ := (ParameterBoxCert.exists_check_iff (D := splitBox) (P := matchedParsed)
    (by decide +kernel)).2 ⟨by decide +kernel, by decide +kernel, h⟩
  exact Bool.false_ne_true ((splitBox_check_eq_false cert).symm.trans hc)

end CslibFrontierTests.NetlistParameterBox
