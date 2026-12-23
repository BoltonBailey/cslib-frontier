/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistBoxCompleteness
import CslibFrontier.Languages.Electrical.NetlistBoxCriterion
import CslibFrontier.Tactic.DecideParse

/-! # Tests for the stability certificate of a circuit with component ranges

The circuits are synthetic. Every certificate below was produced by an untrusted generator and is
checked by the kernel (`decide +kernel`).

* **Two amplifiers in a feedback loop** (`ampText`): an integrator with damping and a noninverting
  amplifier in one negative feedback loop, both with a single-pole model of `10 MHz` gain-bandwidth
  product; `4` states and `28` unknowns. The box `ampBox` lets three resistors and a capacitor vary
  over a factor of `10` each. One certificate is accepted (`ampBox_check`), so every instance is
  exponentially stable (`ampBox_stable`).
* **A box with an unstable instance** (`wideBox`): with `R2 = 1 kΩ`, `RQ = 100 kΩ`, `RA = 20 kΩ` and
  `CQ = 10 pF` the loop is too fast for the second amplifier, and an instability certificate for
  that instance rules out every certificate of the box, the one of `ampBox` among them
  (`wideBox_check_eq_false`).
* **Rejections** of a box that names a source and of a certificate without multipliers.
* **A subdivided box** (`rlcBox`): a series RLC circuit with ranges for `R`, `L` and `C`, covered by
  two certificates that meet at `R = 100 Ω`.
* **Completeness for a given reduction**, for a stable and an unstable example: a certificate
  exists for a smaller RLC box with a fixed inductance (`rlcSub_exists_check`), without computing
  it; and the box `wideBox` contains real values at which the amplifier circuit is not stable
  (`wideBox_exists_not_stable`).
* **The criterion without a reduction**, for the same two boxes (`rlcSub_exists_cert`,
  `wideBox_exists_not_stable'`), and a circuit of index two, a capacitor across a voltage source,
  which has no certificate (`capSource_check_eq_false`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistBoxStability

open Set Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### Two amplifiers in a feedback loop -/

/-- Two single-pole amplifiers, the first an inverting integrator with damping, the second
noninverting with a capacitive load, in a negative feedback loop. -/
def ampText : String := ".title Two single-pole amplifiers in a feedback loop
V1 in 0 dc 1 ac
R1 in n1 10k
R2 out n1 30k
RQ a n1 30k
CQ a n1 300p
G1 0 x1 0 n1 1m
RP1 x1 0 100meg
CP1 x1 0 16p
E1 y1 0 x1 0 1
RO1 y1 a 100
RB b 0 10k
RA out b 5k
G2 0 x2 a b 1m
RP2 x2 0 100meg
CP2 x2 0 16p
E2 y2 0 x2 0 1
RO2 y2 out 50
CL out 0 100p
RL out 0 2k
.end
"

/-- The netlist that `ampText` describes. -/
abbrev ampParsed : ParsedNetlist where
  netlist := { nodes := 9, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 1 (some 0)⟩, ⟨1, 2, .resistor 10000⟩,
                 ⟨3, 2, .resistor 30000⟩, ⟨4, 2, .resistor 30000⟩,
                 ⟨4, 2, .capacitor (3/10000000000)⟩, ⟨0, 5, .vccs (1/1000) 0 2⟩,
                 ⟨5, 0, .resistor 100000000⟩, ⟨5, 0, .capacitor (1/62500000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩, ⟨6, 4, .resistor 100⟩, ⟨7, 0, .resistor 10000⟩,
                 ⟨3, 7, .resistor 5000⟩, ⟨0, 8, .vccs (1/1000) 4 7⟩, ⟨8, 0, .resistor 100000000⟩,
                 ⟨8, 0, .capacitor (1/62500000000)⟩, ⟨9, 0, .vcvs 1 8 0⟩, ⟨9, 3, .resistor 50⟩,
                 ⟨3, 0, .capacitor (1/10000000000)⟩, ⟨3, 0, .resistor 2000⟩] }
  probes := []
  nodeNames := ["in".toList, "n1".toList, "out".toList, "a".toList, "x1".toList, "y1".toList,
    "b".toList, "x2".toList, "y2".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList, "RQ".toList, "CQ".toList, "G1".toList,
    "RP1".toList, "CP1".toList, "E1".toList, "RO1".toList, "RB".toList, "RA".toList, "G2".toList,
    "RP2".toList, "CP2".toList, "E2".toList, "RO2".toList, "CL".toList, "RL".toList]

/-- The reading of the text. -/
theorem ampText_parse : parse ampText = .ok ampParsed := by
  decide_parse

/-- **The certified box**: three resistors and a capacitor, over a factor of `10` each. -/
abbrev ampBox : ToleranceDecl :=
  [⟨[("R2".toList, 1)], 10000, 100000⟩,
   ⟨[("RQ".toList, 1)], 10000, 100000⟩,
   ⟨[("RA".toList, 1)], 2000, 20000⟩,
   ⟨[("CQ".toList, 1)], (1/10000000000 : ℚ), (1/1000000000 : ℚ)⟩]

/-- The structured decoupling of the centre. -/
def ampDec : SparseDecouplingCert where
  k := 4
  r := 24
  T := [[(13, 1)],
   [(16, 1)],
   [(23, 1)],
   [(26, 1)],
   [(0, 1)],
   [(2, 1)],
   [(4, 1)],
   [(5, 1)],
   [(7, 1)],
   [(8, 1)],
   [(9, 1)],
   [(12, 1)],
   [(14, 1)],
   [(15, 1)],
   [(17, 1)],
   [(21, 1)],
   [(22, 1)],
   [(24, 1)],
   [(25, 1)],
   [(27, 1)],
   [(3, 1)],
   [(6, 1)],
   [(10, 1)],
   [(11, 1)],
   [(1, 1)],
   [(18, 1)],
   [(19, 1)],
   [(20, 1)]]
  Tᵢ := [[(4, 1)],
   [(24, 1)],
   [(5, 1)],
   [(20, 1)],
   [(6, 1)],
   [(7, 1)],
   [(21, 1)],
   [(8, 1)],
   [(9, 1)],
   [(10, 1)],
   [(22, 1)],
   [(23, 1)],
   [(11, 1)],
   [(0, 1)],
   [(12, 1)],
   [(13, 1)],
   [(1, 1)],
   [(14, 1)],
   [(25, 1)],
   [(26, 1)],
   [(27, 1)],
   [(15, 1)],
   [(16, 1)],
   [(2, 1)],
   [(17, 1)],
   [(18, 1)],
   [(3, 1)],
   [(19, 1)]]
  U := [[(10, 1)],
   [(0, (-1)), (24, 1)],
   [(3, 1)],
   [(24, 1)],
   [(1, 1)],
   [(14, 1)],
   [(26, 1)],
   [(2, 1)],
   [(17, 1)],
   [(4, 1)],
   [(22, 1)],
   [(23, 1)],
   [(11, 1)],
   [(20, 1)],
   [(12, 1)],
   [(13, 1)],
   [(6, 1)],
   [(7, 1)],
   [(25, 1)],
   [(21, 1)],
   [(27, 1)],
   [(15, 1)],
   [(16, 1)],
   [(8, 1)],
   [(9, 1)],
   [(18, 1)],
   [(5, 1)],
   [(19, 1)]]
  Uᵢ := [[(1, (-1)), (3, 1)],
   [(4, 1)],
   [(7, 1)],
   [(2, 1)],
   [(9, 1)],
   [(26, 1)],
   [(16, 1)],
   [(17, 1)],
   [(23, 1)],
   [(24, 1)],
   [(0, 1)],
   [(12, 1)],
   [(14, 1)],
   [(15, 1)],
   [(5, 1)],
   [(21, 1)],
   [(22, 1)],
   [(8, 1)],
   [(25, 1)],
   [(27, 1)],
   [(13, 1)],
   [(19, 1)],
   [(10, 1)],
   [(11, 1)],
   [(3, 1)],
   [(18, 1)],
   [(6, 1)],
   [(20, 1)]]
  LE := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)]]
  UE := [[(0, (3/10000000000 : ℚ))],
   [(1, (1/62500000000 : ℚ))],
   [(2, (1/62500000000 : ℚ))],
   [(3, (1/10000000000 : ℚ))]]
  LF := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(5, 1)],
   [(6, 1)],
   [(7, 1)],
   [(8, 1)],
   [(9, 1)],
   [(10, 1)],
   [(11, 1)],
   [(12, 1)],
   [(13, 1)],
   [(13, (-1)), (14, 1)],
   [(15, 1)],
   [(7, (1/30000 : ℚ)), (16, 1)],
   [(17, 1)],
   [(6, (-1)), (18, 1)],
   [(19, 1)],
   [(7, (-1/30000 : ℚ)), (16, (-1)), (18, (-1/10000 : ℚ)), (19, (-1/30000 : ℚ)), (20, 1)],
   [(10, (-1)), (20, 7500), (21, 1)],
   [(17, 10000), (22, 1)],
   [(22, (-1)), (23, 1)]]
  UF := [[(0, (-1)), (18, (-1))],
   [(1, (-1)), (14, 1), (15, (-1)), (19, (-1)), (23, (-1))],
   [(2, (-1)), (8, 1), (9, (-1))],
   [(3, (-1)), (21, (-1))],
   [(4, (-1)), (11, 1), (12, (-1))],
   [(5, (-1)), (14, (-1))],
   [(6, (-1))],
   [(7, (-30000))],
   [(8, (-1)), (20, (-1/1000 : ℚ))],
   [(9, (-100000000))],
   [(10, (-1))],
   [(11, (-1)), (20, (1/1000 : ℚ)), (22, (-1/1000 : ℚ))],
   [(12, (-100000000))],
   [(13, (-1))],
   [(14, (-50))],
   [(15, (-2000))],
   [(16, (-1)), (21, 1)],
   [(17, (-1)), (23, 1)],
   [(18, (-10000)), (20, (-1))],
   [(19, (-30000)), (20, (-1))],
   [(20, (-1/7500 : ℚ)), (21, 1)],
   [(21, (-7600))],
   [(22, 1), (23, (-10000))],
   [(23, (-15000))]]
  K := [[(0, (3/30400 : ℚ)), (1, (-3/30400 : ℚ)), (3, (-1/3040000 : ℚ))],
   [(0, (1/30400 : ℚ)), (1, (-1/30400 : ℚ)), (2, (-1/50 : ℚ)), (3, (187871/9120000 : ℚ))],
   [(0, (-3/3040 : ℚ)), (1, (1875019/1900000000 : ℚ)), (3, (1/304000 : ℚ))],
   [(0, (-1/7600 : ℚ)), (1, (1/7600 : ℚ)), (3, (-1/30400 : ℚ))],
   [(0, (-1/76000 : ℚ)), (1, (-3/3040 : ℚ)), (2, (1/100000000 : ℚ)), (3, (121/182400 : ℚ))],
   [(2, (1/50 : ℚ)), (3, (-1/50 : ℚ))],
   [],
   [(0, (-1/30000 : ℚ))],
   [(0, (-3/3040 : ℚ)), (1, (3/3040 : ℚ)), (3, (1/304000 : ℚ))],
   [(1, (-1/100000000 : ℚ))],
   [(1, (-1))],
   [(0, (-1/76000 : ℚ)), (1, (-3/3040 : ℚ)), (3, (121/182400 : ℚ))],
   [(2, (-1/100000000 : ℚ))],
   [(2, (-1))],
   [(2, (-1/50 : ℚ)), (3, (1/50 : ℚ))],
   [(3, (-1/2000 : ℚ))],
   [(0, (47/285000 : ℚ)), (1, (-1/7600 : ℚ)), (3, (1/30400 : ℚ))],
   [(3, (-1/15000 : ℚ))],
   [(0, (-3/30400 : ℚ)), (1, (3/30400 : ℚ)), (3, (1/3040000 : ℚ))],
   [(0, (-1/30400 : ℚ)), (1, (1/30400 : ℚ)), (3, (-101/3040000 : ℚ))],
   [(0, (-1/76 : ℚ)), (1, (-75/76 : ℚ)), (3, (-1/304 : ℚ))],
   [(0, (1/7600 : ℚ)), (1, (-1/7600 : ℚ)), (3, (1/30400 : ℚ))],
   [(3, (-2/3 : ℚ))],
   [(3, (-1/15000 : ℚ))]]
  A := [[(-94000000/171 : ℚ), (25000000/57 : ℚ), 0, (-6250000/57 : ℚ)],
   [(1171875000/19 : ℚ), (-1171886875/19 : ℚ), 0, (-3906250/19 : ℚ)],
   [(15625000/19 : ℚ), (1171875000/19 : ℚ), (-625), (-2363281250/57 : ℚ)],
   [(-6250000/19 : ℚ), (6250000/19 : ℚ), 200000000, (-11741937500/57 : ℚ)]]

/-- The certificate of `ampBox`. -/
def ampCert : NetlistBoxCert where
  centre := [30000, 30000, 5000, (3/10000000000 : ℚ)]
  dec := ampDec
  real := ⟨[[(0, (-1/3040000 : ℚ))],
   [(0, (101/3040000 : ℚ)), (3, (1/15000 : ℚ))],
   [(0, (1/304000 : ℚ))],
   [(0, (-1/30400 : ℚ))],
   [(0, (-1/304000 : ℚ)), (3, (1/1500 : ℚ))],
   [],
   [],
   [(1, (-1/30000 : ℚ))],
   [(0, (1/304000 : ℚ))],
   [],
   [],
   [(0, (-1/304000 : ℚ)), (3, (1/1500 : ℚ))],
   [],
   [],
   [],
   [],
   [(0, (1/30400 : ℚ)), (1, (1/30000 : ℚ))],
   [(3, (-1/15000 : ℚ))],
   [(0, (1/3040000 : ℚ))],
   [(0, (-101/3040000 : ℚ))],
   [(0, (-1/304 : ℚ))],
   [(0, (1/30400 : ℚ))],
   [(3, (-2/3 : ℚ))],
   [(3, (-1/15000 : ℚ))]],
    [[(0, (-6250000/57 : ℚ)), (1, (-1000000/9 : ℚ)), (2, (10000000000/3 : ℚ))],
    [(0, (-3906250/19 : ℚ))],
    [(0, (3906250/19 : ℚ)), (3, (-125000000/3 : ℚ))],
    [(0, (-6312500/19 : ℚ)), (3, (-2000000/3 : ℚ))]]⟩
  lyap := .leaf
    { P := [[(9077/64 : ℚ), (-19983/16384 : ℚ), (-24415/16384 : ℚ), (65425/65536 : ℚ)],
         [(-19983/16384 : ℚ), (1447/1024 : ℚ), (6891/8192 : ℚ), (-37393/65536 : ℚ)],
         [(-24415/16384 : ℚ), (6891/8192 : ℚ), (64887/65536 : ℚ), (-40993/65536 : ℚ)],
         [(65425/65536 : ℚ), (-37393/65536 : ℚ), (-40993/65536 : ℚ), (4397/8192 : ℚ)]]
      storage := [(31543/8 : ℚ), (45821/2048 : ℚ), (-463730638848), (-10225/32 : ℚ)]
      mult := [4308480, 10274304, 17864916467712, 13335552]
      energy := ⟨[[1],
         [(-12761381/536870912 : ℚ), 1],
         [(-8415473/268435456 : ℚ), (5283597/8388608 : ℚ), 1],
         [(10251069/536870912 : ℚ), (-12020685/33554432 : ℚ), (-2982227/4194304 : ℚ), 1]],
        [(12460575/262144 : ℚ), (10731455/8388608 : ℚ), (14553527/33554432 : ℚ),
          (10138901/268435456 : ℚ)]⟩
      energyRem := [[(23904835024062447/16391680000000000 : ℚ),
           (-23375443373/2703426413817495552 : ℚ), (5945135/70368744177664 : ℚ),
           (825004931581/67585660345437388800 : ℚ)],
         [(-23375443373/2703426413817495552 : ℚ),
           (24873909940831168909772545/1451391004311088238558183424 : ℚ),
           (1477254855298869/37778931862957161709568 : ℚ),
           (-390287651653936625297/36284775107777205963954585600 : ℚ)],
         [(5945135/70368744177664 : ℚ), (1477254855298869/37778931862957161709568 : ℚ),
           (40362883640741368289/18889465931478580854784 : ℚ),
           (-410726465281885/37778931862957161709568 : ℚ)],
         [(825004931581/67585660345437388800 : ℚ),
           (-390287651653936625297/36284775107777205963954585600 : ℚ),
           (-410726465281885/37778931862957161709568 : ℚ),
           (380151285548197385095765731/302373125898143383032954880000 : ℚ)]]
      decay := ⟨[[1],
         [(-7470421/16777216 : ℚ), 1],
         [(-14854761/16777216 : ℚ), (-1791563/2097152 : ℚ), 1],
         [(5535857/8388608 : ℚ), (11281219/8388608 : ℚ), (-15641871/16777216 : ℚ), 1],
         [(611255/8388608 : ℚ), (4226923/8388608 : ℚ), (-15561851/67108864 : ℚ),
           (5761665/33554432 : ℚ), 1],
         [(15357075/536870912 : ℚ), (14796595/33554432 : ℚ), (8625977/16777216 : ℚ),
           (-3794663/16777216 : ℚ), (4890511/8388608 : ℚ), 1],
         [(-3161203/131072 : ℚ), (-11228743/131072 : ℚ), (-722293/8192 : ℚ),
           (79307/256 : ℚ), (16076735/4096 : ℚ), (7617051/16384 : ℚ), 1],
         [(-7202973/33554432 : ℚ), (7459475/8388608 : ℚ), (-5149791/33554432 : ℚ),
           (1158685/8388608 : ℚ), (10369345/8388608 : ℚ), (4562633/134217728 : ℚ),
           (-842957/8589934592 : ℚ), 1]],
        [286175808, (16468283/2 : ℚ), 19808184, (12548843/4 : ℚ), (4542599/64 : ℚ),
          4068452, 16969826828288, (12709239/16 : ℚ)]⟩
      decayRem := [[(367884121218178297/7797600000000 : ℚ), (1880710689061/13307904000000 : ℚ),
           (-480875893/44826624 : ℚ), (9476937057487/739328000000 : ℚ),
           (-544889826367/6653952000000 : ℚ), (81350480294797/186777600000000 : ℚ),
           (-79091844343/218880000 : ℚ), (-94846883/29884416 : ℚ)],
         [(1880710689061/13307904000000 : ℚ),
           (37152133830477859690421/2976927732203520000 : ℚ),
           (317191354401379/250688651132928 : ℚ),
           (-4920206262287731537/1488463866101760000 : ℚ),
           (785186019984284713/1488463866101760000 : ℚ),
           (-5113189875945923449/125344325566464000000 : ℚ),
           (4128636853665577/48962627174400 : ℚ), (244182391974943/501377302265856 : ℚ)],
         [(-480875893/44826624 : ℚ), (317191354401379/250688651132928 : ℚ),
           (316820369054197227/8796093022208 : ℚ), (-8798684975203023/668503069687808 : ℚ),
           (-654495771340517/2005509209063424 : ℚ), (-231482764004113/633318697598976 : ℚ),
           (606435013480115/1649267441664 : ℚ), (130798921552055/35184372088832 : ℚ)],
         [(9476937057487/739328000000 : ℚ), (-4920206262287731537/1488463866101760000 : ℚ),
           (-8798684975203023/668503069687808 : ℚ),
           (1981785849440797767345467/95261687430512640000 : ℚ),
           (27478631577735514171/47630843715256320000 : ℚ),
           (529500445973910082847/1504131906797568000000 : ℚ),
           (-429924778414947219/1044536046387200 : ℚ),
           (-504805392541769159/120330552543805440 : ℚ)],
         [(-544889826367/6653952000000 : ℚ), (785186019984284713/1488463866101760000 : ℚ),
           (-654495771340517/2005509209063424 : ℚ),
           (27478631577735514171/47630843715256320000 : ℚ),
           (911389079472558264878773/1016124665925468160000 : ℚ),
           (286395673724901315763/6016527627190272000000 : ℚ),
           (-20630630810471057/3133608139161600 : ℚ),
           (-586582551320313/21392098230009856 : ℚ)],
         [(81350480294797/186777600000000 : ℚ),
           (-5113189875945923449/125344325566464000000 : ℚ),
           (-231482764004113/633318697598976 : ℚ),
           (529500445973910082847/1504131906797568000000 : ℚ),
           (286395673724901315763/6016527627190272000000 : ℚ),
           (1436969389942989394346591177/23749451159961600000000 : ℚ),
           (159275932095970307/5497558138880000 : ℚ),
           (-850686336184393/4503599627370496 : ℚ)],
         [(-79091844343/218880000 : ℚ), (4128636853665577/48962627174400 : ℚ),
           (606435013480115/1649267441664 : ℚ), (-429924778414947219/1044536046387200 : ℚ),
           (-20630630810471057/3133608139161600 : ℚ),
           (159275932095970307/5497558138880000 : ℚ),
           (23224492492223096324479/103079215104 : ℚ), (86974692183729/1099511627776 : ℚ)],
         [(-94846883/29884416 : ℚ), (244182391974943/501377302265856 : ℚ),
           (130798921552055/35184372088832 : ℚ),
           (-504805392541769159/120330552543805440 : ℚ),
           (-586582551320313/21392098230009856 : ℚ),
           (-850686336184393/4503599627370496 : ℚ), (86974692183729/1099511627776 : ℚ),
           (80485325196460133477/6333186975989760 : ℚ)]] }

/-- **The certificate is accepted for the box.** -/
theorem ampBox_check : ampCert.check ampBox ampParsed = true := by decide +kernel

/-- **Every instance is exponentially stable**, with the same constants. -/
theorem ampBox_stable : ∃ M α : ℝ, 0 < α ∧ ∀ θ, ampBox.Admits θ →
    ∃ z₀ : Fin (ampBox.substitute θ ampParsed).netlist.size → ℝ,
      (ampBox.substitute θ ampParsed).netlist.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j))
        (fun _ b => z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      ∀ φ i, (ampBox.substitute θ ampParsed).netlist.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ := by
  obtain ⟨M, α, hα, h⟩ := NetlistBoxCert.exists_stable_of_check ampBox_check
  exact ⟨M, α, hα, fun θ hθ => (h θ hθ).imp fun _ hz => ⟨hz.1, hz.2.2⟩⟩

/-- A certificate without the multipliers of the ranges is rejected. -/
example : ({ ampCert with lyap := match ampCert.lyap with
    | .leaf d => .leaf { d with mult := [] }
    | t => t } : NetlistBoxCert).check ampBox ampParsed = false := by decide +kernel

/-- A box that names a source is rejected. -/
example : ampCert.check (⟨[("V1".toList, 1)], 1, 2⟩ :: ampBox) ampParsed = false := by
  decide +kernel

/-! ### A box with an unstable instance -/

/-- **A wider box**: `R2` down to `1 kΩ` and `CQ` down to `10 pF`. -/
abbrev wideBox : ToleranceDecl :=
  [⟨[("R2".toList, 1)], 1000, 100000⟩,
   ⟨[("RQ".toList, 1)], 10000, 100000⟩,
   ⟨[("RA".toList, 1)], 2000, 20000⟩,
   ⟨[("CQ".toList, 1)], (1/100000000000 : ℚ), (1/1000000000 : ℚ)⟩]

/-- The parameter values of the unstable instance. -/
abbrev badθ : List ℚ := [1000, 100000, 20000, (1/100000000000 : ℚ)]

/-- The structured decoupling of the unstable instance. -/
def badDec : SparseDecouplingCert :=
  { ampDec with
    UE := [[(0, (1/100000000000 : ℚ))],
     [(1, (1/62500000000 : ℚ))],
     [(2, (1/62500000000 : ℚ))],
     [(3, (1/10000000000 : ℚ))]]
    LF := [[(0, 1)],
     [(1, 1)],
     [(2, 1)],
     [(3, 1)],
     [(4, 1)],
     [(5, 1)],
     [(6, 1)],
     [(7, 1)],
     [(8, 1)],
     [(9, 1)],
     [(10, 1)],
     [(11, 1)],
     [(12, 1)],
     [(13, 1)],
     [(13, (-1)), (14, 1)],
     [(15, 1)],
     [(7, (1/100000 : ℚ)), (16, 1)],
     [(17, 1)],
     [(6, (-1)), (18, 1)],
     [(19, 1)],
     [(7, (-1/100000 : ℚ)), (16, (-1)), (18, (-1/10000 : ℚ)), (19, (-1/1000 : ℚ)), (20, 1)],
     [(10, (-1)), (20, (10000/11 : ℚ)), (21, 1)],
     [(17, 10000), (22, 1)],
     [(22, (-1)), (23, 1)]]
    UF := [[(0, (-1)), (18, (-1))],
     [(1, (-1)), (14, 1), (15, (-1)), (19, (-1)), (23, (-1))],
     [(2, (-1)), (8, 1), (9, (-1))],
     [(3, (-1)), (21, (-1))],
     [(4, (-1)), (11, 1), (12, (-1))],
     [(5, (-1)), (14, (-1))],
     [(6, (-1))],
     [(7, (-100000))],
     [(8, (-1)), (20, (-1/1000 : ℚ))],
     [(9, (-100000000))],
     [(10, (-1))],
     [(11, (-1)), (20, (1/1000 : ℚ)), (22, (-1/1000 : ℚ))],
     [(12, (-100000000))],
     [(13, (-1))],
     [(14, (-50))],
     [(15, (-2000))],
     [(16, (-1)), (21, 1)],
     [(17, (-1)), (23, 1)],
     [(18, (-10000)), (20, (-1))],
     [(19, (-1000)), (20, (-1))],
     [(20, (-11/10000 : ℚ)), (21, 1)],
     [(21, (-11100/11 : ℚ))],
     [(22, 1), (23, (-10000))],
     [(23, (-30000))]]
    K := [[(0, (1/11100 : ℚ)), (1, (-1/11100 : ℚ)), (3, (-1/111000 : ℚ))],
     [(0, (1/1110 : ℚ)), (1, (-1/1110 : ℚ)), (2, (-1/50 : ℚ)), (3, (3967/185000 : ℚ))],
     [(0, (-1/1110 : ℚ)), (1, (10000111/11100000000 : ℚ)), (3, (1/11100 : ℚ))],
     [(0, (-11/11100 : ℚ)), (1, (11/11100 : ℚ)), (3, (-1/1110 : ℚ))],
     [(0, (-11/111000 : ℚ)), (1, (-1/1110 : ℚ)), (2, (1/100000000 : ℚ)), (3, (9/37000 : ℚ))],
     [(2, (1/50 : ℚ)), (3, (-1/50 : ℚ))],
     [],
     [(0, (-1/100000 : ℚ))],
     [(0, (-1/1110 : ℚ)), (1, (1/1110 : ℚ)), (3, (1/11100 : ℚ))],
     [(1, (-1/100000000 : ℚ))],
     [(1, (-1))],
     [(0, (-11/111000 : ℚ)), (1, (-1/1110 : ℚ)), (3, (9/37000 : ℚ))],
     [(2, (-1/100000000 : ℚ))],
     [(2, (-1))],
     [(2, (-1/50 : ℚ)), (3, (1/50 : ℚ))],
     [(3, (-1/2000 : ℚ))],
     [(0, (11111/11100000 : ℚ)), (1, (-11/11100 : ℚ)), (3, (1/1110 : ℚ))],
     [(3, (-1/30000 : ℚ))],
     [(0, (-1/11100 : ℚ)), (1, (1/11100 : ℚ)), (3, (1/111000 : ℚ))],
     [(0, (-1/1110 : ℚ)), (1, (1/1110 : ℚ)), (3, (-101/111000 : ℚ))],
     [(0, (-11/111 : ℚ)), (1, (-100/111 : ℚ)), (3, (-10/111 : ℚ))],
     [(0, (11/11100 : ℚ)), (1, (-11/11100 : ℚ)), (3, (1/1110 : ℚ))],
     [(3, (-1/3 : ℚ))],
     [(3, (-1/30000 : ℚ))]]
    A := [[(-11111000000/111 : ℚ), (11000000000/111 : ℚ), 0, (-10000000000/111 : ℚ)],
     [(6250000000/111 : ℚ), (-6250069375/111 : ℚ), 0, (-625000000/111 : ℚ)],
     [(687500000/111 : ℚ), (6250000000/111 : ℚ), (-625), (-562500000/37 : ℚ)],
     [(-1000000000/111 : ℚ), (1000000000/111 : ℚ), 200000000, (-7934000000/37 : ℚ)]] }

/-- The instability certificate of that instance. -/
def badCert : NetlistInstabilityCert where
  dec := badDec
  z₀ := [1, (303343131/912124667982991 : ℚ), (-90909089999545/912124667982991 : ℚ),
    (-30304008787869/912124667982991 : ℚ), (-30334313100000/912124667982991 : ℚ),
    (-30334313100000/912124667982991 : ℚ), (-90909089999545/2736374003948973 : ℚ),
    (-293636406200000/2736374003948973 : ℚ), (-293636406200000/2736374003948973 : ℚ),
    (-45606218231993/456062333991495500 : ℚ), (45606218231993/456062333991495500 : ℚ),
    (-22727348335669/228031166995747750 : ℚ), (-30304312131/91212466798299100 : ℚ), 0,
    (-303343131/912124667982991000 : ℚ), (-303343131/912124667982991000 : ℚ), 0,
    (30304312131/91212466798299100 : ℚ), (-30304312131/91212466798299100 : ℚ),
    (-18181817999909/5472748007897946000 : ℚ), (-18181817999909/5472748007897946000 : ℚ),
    (-1468182031/1368187001974486500 : ℚ), (-1468182031/1368187001974486500 : ℚ), 0,
    (4181827240273/27363740039489730 : ℚ), (-4181827240273/27363740039489730 : ℚ), 0,
    (-18181817999909/364849867193196400 : ℚ)]
  P := [[(-12636343/262144 : ℚ), (-2827585/32768 : ℚ), (4385517/262144 : ℚ),
     (5777429/262144 : ℚ)],
   [(-2827585/32768 : ℚ), (-5496945/32768 : ℚ), (-1714093/65536 : ℚ), (10739259/262144 : ℚ)],
   [(4385517/262144 : ℚ), (-1714093/65536 : ℚ), (-13209191/65536 : ℚ),
     (-9742221/8388608 : ℚ)],
   [(5777429/262144 : ℚ), (10739259/262144 : ℚ), (-9742221/8388608 : ℚ),
     (-2562351/262144 : ℚ)]]
  inst := ⟨675840, [(-177/512 : ℚ), (-25/32 : ℚ), (-249/512 : ℚ), (181/1024 : ℚ)],
    ⟨[[1],
      [(137697965/139563638880184 : ℚ), 1],
      [(641930407/1116509111041472 : ℚ),
        (3388430913825897301879/51941419603539796763171510120 : ℚ), 1],
      [(-1099118641/1116509111041472 : ℚ),
        (-169951405893288507693259/155824258810619390289514530360 : ℚ),
        (6518834512877313092119569342771716413/6269535372593804728594530565688369049536936 : ℚ),
        1]],
      [(87227274300115/454656 : ℚ),
        (32463387252212372976982193825/169209188796557164544 : ℚ),
        (783691921574225591074316320711046131192117/4084839450165100944805449704669184 : ℚ),
        (90810809250043906242039616777587368603534091984881356052285/
          473334071245410339870533170736201803043081438625792 : ℚ)]⟩⟩

/-- **The instance is unstable**, with a positive rate. -/
theorem bad_check : badCert.check (wideBox.substitute badθ ampParsed).netlist = true := by
  decide +kernel

/-- **No certificate is accepted for the wider box**, subdivided or not. -/
theorem wideBox_check_eq_false (cert : NetlistBoxCert) :
    cert.check wideBox ampParsed = false :=
  cert.check_eq_false_of_instability (θ := badθ) (by decide +kernel) bad_check (by decide +kernel)

/-! ### A subdivided box -/

/-- A series RLC circuit. -/
def rlcText : String := ".title Series RLC circuit
V1 in 0 dc 1 ac
R1 in a 100
L1 a b 1u
C1 b 0 1n
.end
"

/-- The netlist that `rlcText` describes. -/
abbrev rlcParsed : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 1 (some 0)⟩, ⟨1, 2, .resistor 100⟩,
                 ⟨2, 3, .inductor (1/1000000)⟩, ⟨3, 0, .capacitor (1/1000000000)⟩] }
  probes := []
  nodeNames := ["in".toList, "a".toList, "b".toList]
  branchNames := ["V1".toList, "R1".toList, "L1".toList, "C1".toList]

/-- The ranges of the three elements. -/
abbrev rlcBox : ToleranceDecl :=
  [⟨[("R1".toList, 1)], 10, 1000⟩,
   ⟨[("L1".toList, 1)], (1/1000000 : ℚ), (1/100000 : ℚ)⟩,
   ⟨[("C1".toList, 1)], (1/1000000000 : ℚ), (1/100000000 : ℚ)⟩]

/-- The structured decoupling of the centre. -/
def rlcDec : SparseDecouplingCert where
  k := 2
  r := 5
  T := [[(5, 1)],
   [(6, 1)],
   [(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)]]
  Tᵢ := [[(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(5, 1)],
   [(6, 1)],
   [(0, 1)],
   [(1, 1)]]
  U := [[(5, 1)],
   [(6, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(0, 1)],
   [(4, 1)]]
  Uᵢ := [[(5, 1)],
   [(2, 1)],
   [(3, 1)],
   [(4, 1)],
   [(6, 1)],
   [(0, 1)],
   [(1, 1)]]
  LE := [[(0, 1)],
   [(1, 1)]]
  UE := [[(0, (1/500000 : ℚ))],
   [(1, (1/500000000 : ℚ))]]
  LF := [[(0, 1)],
   [(1, 1)],
   [(2, 1)],
   [(3, 1)],
   [(1, (-100)), (3, (-1)), (4, 1)]]
  UF := [[(0, (-1)), (1, (-1))],
   [(1, 1)],
   [(2, (-1))],
   [(3, (-1))],
   [(4, (-1))]]
  K := [[(0, 1)],
   [(0, (-1))],
   [(0, (-1))],
   [],
   [(0, 100)]]
  A := [[(-50000000), (-500000)],
   [500000000, 0]]

/-- Two certificates for `rlcBox`, for `R1 ≥ 100 Ω` (gain `100 - R1 ≤ 0`) and for
`R1 ≤ 100 Ω`. -/
def rlcCert : NetlistBoxCert where
  centre := [100, (1/500000 : ℚ), (1/500000000 : ℚ)]
  dec := rlcDec
  real := ⟨[[],
   [],
   [],
   [],
   [(0, (-1))]],
    [[(0, 500000), (1, 500000)],
    [(2, 500000000)]]⟩
  lyap := .split 0 0
    (.leaf
      { P := [[(36413/256 : ℚ), (5619/8192 : ℚ)],
           [(5619/8192 : ℚ), (36035/262144 : ℚ)]]
        storage := [(-63797/131072 : ℚ), (-50737152), (-68677632)]
        mult := [149528, 198088, 84332544]
        energy := ⟨[[1],
           [(133485/16777216 : ℚ), 1]],
          [(706231/8192 : ℚ), (995727/16777216 : ℚ)]⟩
        energyRem := [[(677285169/128000000 : ℚ), (-68331/137438953472 : ℚ)],
           [(-68331/137438953472 : ℚ),
             (17913868069147418757653/4503599627370496000000000 : ℚ)]]
        decay := ⟨[[1],
           [(-681045/2147483648 : ℚ), 1],
           [(332195/268435456 : ℚ), (-681829/1048576 : ℚ), 1],
           [(-895363/536870912 : ℚ), (-545285/524288 : ℚ), (778765/4194304 : ℚ), 1],
           [(-660143/16777216 : ℚ), (-154565/262144 : ℚ), (437251/131072 : ℚ),
             (-91321/16384 : ℚ), 1]],
          [9251897344, 286840, (816639/8 : ℚ), 151827, 185774848]⟩
        decayRem := [[(2489481713/16 : ℚ), (-85105/131072 : ℚ), (20055/16384 : ℚ),
             (114169/32768 : ℚ), (179549/1024 : ℚ)],
           [(-85105/131072 : ℚ), (553540922880692229/281474976710656 : ℚ),
             (-3766852689523/35184372088832 : ℚ), (-24615594485677/70368744177664 : ℚ),
             (-21394969921/2199023255552 : ℚ)],
           [(20055/16384 : ℚ), (-3766852689523/35184372088832 : ℚ),
             (11237954534369141/4398046511104 : ℚ), (2158021387019/8796093022208 : ℚ),
             (25992921119/274877906944 : ℚ)],
           [(114169/32768 : ℚ), (-24615594485677/70368744177664 : ℚ),
             (2158021387019/8796093022208 : ℚ), (544064500677174097/140737488355328 : ℚ),
             (-1271617341585/4398046511104 : ℚ)],
           [(179549/1024 : ℚ), (-21394969921/2199023255552 : ℚ),
             (25992921119/274877906944 : ℚ), (-1271617341585/4398046511104 : ℚ),
             (656938910342989569/137438953472 : ℚ)]] })
    (.leaf
      { P := [[(11435/512 : ℚ), (3265/65536 : ℚ)],
           [(3265/65536 : ℚ), (22273/1048576 : ℚ)]]
        storage := [(-58243/8388608 : ℚ), (-10605312), (-10593024)]
        mult := [253440, 14229, 11436288]
        energy := ⟨[[1],
           [(641451/134217728 : ℚ), 1]],
          [(170793/16384 : ℚ), (163721/16777216 : ℚ)]⟩
        energyRem := [[(44526163393/65536000000 : ℚ), (-120163/2199023255552 : ℚ)],
           [(-120163/2199023255552 : ℚ),
             (375583279244545644999163/576460752303423488000000000 : ℚ)]]
        decay := ⟨[[1],
           [(878521/8589934592 : ℚ), 1],
           [(-22471/2097152 : ℚ), (845387/8388608 : ℚ), 1],
           [(-236091/2147483648 : ℚ), (-33081/32768 : ℚ), (-294205/33554432 : ℚ), 1],
           [(-994759/67108864 : ℚ), (-306809/262144 : ℚ), (-148465/8192 : ℚ),
             (-587415/262144 : ℚ), 1]],
          [1873367040, (338077/16 : ℚ), (260487/16 : ℚ), (874145/64 : ℚ), 22160224]⟩
        decayRem := [[(353136027/128 : ℚ), (81235/2097152 : ℚ), (-334755/65536 : ℚ),
             (-73129/524288 : ℚ), (-85613/16384 : ℚ)],
           [(81235/2097152 : ℚ), (3828756666618552315/18014398509481984 : ℚ),
             (1081870715/4398046511104 : ℚ), (-67242484362785/4503599627370496 : ℚ),
             (-1442233309317/140737488355328 : ℚ)],
           [(-334755/65536 : ℚ), (1081870715/4398046511104 : ℚ),
             (389779063798262347/1125899906842624 : ℚ), (1123166275/4398046511104 : ℚ),
             (-4281955675769/35184372088832 : ℚ)],
           [(-73129/524288 : ℚ), (-67242484362785/4503599627370496 : ℚ),
             (1123166275/4398046511104 : ℚ), (6389454514279618033/18014398509481984 : ℚ),
             (1113530706567/35184372088832 : ℚ)],
           [(-85613/16384 : ℚ), (-1442233309317/140737488355328 : ℚ),
             (-4281955675769/35184372088832 : ℚ), (1113530706567/35184372088832 : ℚ),
             (2524698956571001351/4398046511104 : ℚ)]] })

/-- The reading of the text. -/
theorem rlcText_parse : parse rlcText = .ok rlcParsed := by
  decide_parse

/-- **The subdivided certificate is accepted.** -/
theorem rlcBox_check : rlcCert.check rlcBox rlcParsed = true := by decide +kernel

/-! ### Completeness for a given reduction -/

/-- A smaller box for the RLC circuit: `R1` from `50 Ω` to `200 Ω`, across the cut of `rlcCert`, and
`L1` fixed at `2 µH`. -/
abbrev rlcSub : ToleranceDecl :=
  [⟨[("R1".toList, 1)], 50, 200⟩,
   ⟨[("L1".toList, 1)], (1/500000 : ℚ), (1/500000 : ℚ)⟩,
   ⟨[("C1".toList, 1)], (1/500000000 : ℚ), (1/200000000 : ℚ)⟩]

/-- The instance that `rlcCert` reduces. -/
abbrev rlcCentre : Netlist := (rlcBox.substitute rlcCert.centre rlcParsed).netlist

/-- The smaller box lies in the larger one. -/
theorem mem_rlcBox_of_mem_rlcSub {v : ℕ → ℝ} (hv : ∀ r ∈ rlcSub.valueRanges rlcParsed,
    (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) :
    ∀ r ∈ rlcBox.valueRanges rlcParsed, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi := by
  intro r hr
  have hsub : ∀ r ∈ rlcBox.valueRanges rlcParsed, ∃ r' ∈ rlcSub.valueRanges rlcParsed,
      r'.branch = r.branch ∧ r.lo ≤ r'.lo ∧ r'.hi ≤ r.hi := by decide +kernel
  obtain ⟨r', hr', hb, hlo, hhi⟩ := hsub r hr
  have := hv r' hr'
  rw [hb] at this
  exact ⟨(Rat.cast_le.2 hlo).trans this.1, this.2.trans (Rat.cast_le.2 hhi)⟩

/-- **A certificate exists for the smaller box**, with the same reduction: the circuit is stable at
all its values, because `rlcCert` is accepted for the larger one. -/
theorem rlcSub_exists_check : ∃ t, { rlcCert.toValueRangeCert with lyap := t }.check rlcCentre
    (rlcSub.valueRanges rlcParsed) = true := by
  refine (ValueRangeCert.exists_check_iff (by decide +kernel)).2 fun v hv => ?_
  obtain ⟨M, α, hα, h⟩ := ValueRangeCert.exists_stable_of_check_real rlcBox_check
  exact ⟨M, α, hα, h v (mem_rlcBox_of_mem_rlcSub hv)⟩

/-- **The wider amplifier box contains real values at which the circuit is not stable**: otherwise
some certificate would be accepted. -/
theorem wideBox_exists_not_stable :
    let rs := wideBox.valueRanges ampParsed
    ∃ v : ℕ → ℝ, (∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) ∧
      ∀ M α : ℝ, 0 < α → ¬Cslib.ForMathlib.DescriptorSystem.IsStableWith
        ((wideBox.substitute ampCert.centre ampParsed).netlist.mnaWithValues (rs.map (·.branch)) v)
        (realOfSparse ampCert.dec.k _ ampCert.dec.Uᵢ) M α := by
  intro rs
  have hr : ampCert.checkReduction (wideBox.substitute ampCert.centre ampParsed).netlist rs =
      true := by decide +kernel
  by_contra! h
  obtain ⟨t, ht⟩ := (ValueRangeCert.exists_check_iff hr).2 h
  have hf := wideBox_check_eq_false { ampCert with lyap := t }
  rw [NetlistBoxCert.check] at hf
  exact Bool.false_ne_true (hf.symm.trans ht)

/-- **Swapped ends are rejected**: the ranges of `rlcBox` with only the ends of `R1` exchanged. With
the ends in order the same reduction is accepted. -/
example : rlcCert.checkReduction rlcCentre
      [⟨1, 1000, 10⟩, ⟨2, 1/1000000, 1/100000⟩, ⟨3, 1/1000000000, 1/100000000⟩] = false ∧
    rlcCert.checkReduction rlcCentre
      [⟨1, 10, 1000⟩, ⟨2, 1/1000000, 1/100000⟩, ⟨3, 1/1000000000, 1/100000000⟩] = true := by
  decide +kernel

/-! ### The criterion without a reduction -/

/-- **A certificate exists for the smaller RLC box**, with some reduction. -/
theorem rlcSub_exists_cert : ∃ cert : NetlistBoxCert, cert.check rlcSub rlcParsed = true := by
  have hP : rlcParsed.netlist.check = true := by decide +kernel
  refine (NetlistBoxCert.exists_check_iff hP).2 ⟨by decide +kernel, fun v hv => ?_⟩
  exact ((NetlistBoxCert.exists_check_iff hP).1 ⟨_, rlcBox_check⟩).2 v
    (mem_rlcBox_of_mem_rlcSub hv)

/-- **The wider amplifier box contains real values at which the circuit is not stable from every
differential state.** The statement mentions no certificate. -/
theorem wideBox_exists_not_stable' :
    ∃ v : ℕ → ℝ, (∀ r ∈ wideBox.valueRanges ampParsed, (r.lo : ℝ) ≤ v r.branch ∧
        v r.branch ≤ r.hi) ∧
      ∀ M α : ℝ, 0 < α → ¬Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState
        (ampParsed.netlist.mnaWithValues ((wideBox.valueRanges ampParsed).map (·.branch)) v)
        M α := by
  by_contra! h
  obtain ⟨cert, hc⟩ := (NetlistBoxCert.exists_check_iff (by decide +kernel)).2
    ⟨by decide +kernel, h⟩
  exact Bool.false_ne_true ((wideBox_check_eq_false cert).symm.trans hc)

/-- A capacitor across a voltage source. The source fixes its voltage, so not every voltage starts a
trajectory: the equations have index two. -/
abbrev capSource : Netlist :=
  { nodes := 1, inputs := 0, branches := [⟨1, 0, .voltageSource 1 none⟩, ⟨1, 0, .capacitor 1⟩] }

/-- **The index condition is not idle**: a circuit of index two has no certificate. -/
theorem capSource_check_eq_false (cert : ValueRangeCert) :
    cert.check capSource [⟨1, 1, 2⟩] = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨-, -, hidx, -⟩ := ValueRangeCert.exists_check_iff_isStable.1 ⟨cert, h⟩
  set E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 1, 0, 0] with hE'
  set F : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, -1; -1, 0, 0; 0, 0, 1] with hF'
  have hE : capSource.mna.E = E := by
    ext i j
    refine (Netlist.E_apply _ _).trans ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [Netlist.eEntry, Netlist.branch, Element.stamp, vrow, crow, hE']
  have hF : capSource.mna.F = F := by
    ext i j
    refine (Netlist.F_apply _ _).trans ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [Netlist.fEntry, Netlist.branch, Element.stamp, vrow, crow, Branch.incidence, hF']
  -- no voltage, and a unit current from the source into the capacitor
  have h₁ : E.mulVec ![0, -1, 1] = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hE']
  have h₂ : F.mulVec ![0, -1, 1] = E.mulVec ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hE', hF']
  rw [Cslib.ForMathlib.DescriptorSystem.HasIndexLEOne, hE, hF] at hidx
  simpa using congrFun (hidx _ _ h₁ h₂) (1 : Fin 3)

end CslibFrontierTests.NetlistBoxStability
