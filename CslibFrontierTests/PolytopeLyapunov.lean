/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.PolytopeLyapunovCertificate

/-! # Tests for common Lyapunov certificates on parameter boxes

Every component of each circuit has a tolerance of ±5 %. Values are in SI units (ohms, farads,
henries, siemens, seconds); rates are in `1/s`.

* **A three-stage RC ladder** driven by a grounded (zero-input) voltage source: `R₁` from the
  source to node 1, `R₂` from node 1 to node 2, `R₃` from node 2 to node 3, and a capacitor
  `Cᵢ` from node `i` to ground, nominally `1 kΩ` and `1 µF`. KCL at the nodes gives
  `Cᵢ v̇ᵢ = ∑ gⱼ (v_other - vᵢ)` with `gⱼ = 1 / Rⱼ`, so `A` is multi-affine in the six
  parameters `(g₁, g₂, g₃, 1/C₁, 1/C₂, 1/C₃)` (`ladder_eq_toMatrix`). `P = 1` and the rate
  `α = 100` are certified at all `2⁶ = 64` vertices.
* **A series RLC circuit** (`10 Ω`, `1 mH`, `10 µF`, nominal damping ratio `1/2`), state
  `(v_C, i_L)`: `C v̇ = i`, `L i̇ = -v - R i`. The matrix `!![0, 1/C; -1/L, -R/L]` is
  multi-affine in `(R, 1/L, 1/C)` (the series resistance itself is the parameter), and the rate
  `α = 3000` is certified at the `8` vertices with one `P`.
* **A rejected circuit**: a parallel tank `R ‖ L ‖ C` with a VCCS of transconductance `gm`
  supplying `gm v` into the node (a negative conductance), nominally `R = 1 kΩ`
  (`g = 1 mS`), `gm = 0.96 mS`, `C = 1 µF`, `L = 1 mH`. The nominal circuit is stable
  (a dense Lyapunov certificate), but at the vertex `g = 1/1050`, `gm = 1.008 mS` the net
  conductance `g - gm` is negative and an instability certificate of rate `0` shows that this
  frozen circuit is not asymptotically stable, so no certificate for the box exists at all
  (`tank_not_exists_checkBox`).
* **Malformed boxes**: reversed and missing bounds are rejected, even where the vertex
  witnesses pass, as they do for a constant matrix.

The models `A (θ)` are stated here from the KCL equations; they are not derived from the
Kirchhoff semantics of `CslibFrontier.Languages.Electrical.LinearCircuit`.

Kernel replay times are recorded in the PR description.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolytopeLyapunov

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-! ### A three-stage RC ladder -/

/-- The terms of `ladder`. -/
def ladderF : MultiaffineRows 6 where
  terms := [⟨[0, 3], [[-1, 0, 0], [0, 0, 0], [0, 0, 0]]⟩,
    ⟨[1, 4], [[0, 0, 0], [1, -1, 0], [0, 0, 0]]⟩,
    ⟨[1, 3], [[-1, 1, 0], [0, 0, 0], [0, 0, 0]]⟩,
    ⟨[2, 5], [[0, 0, 0], [0, 0, 0], [0, 1, -1]]⟩,
    ⟨[2, 4], [[0, 0, 0], [0, -1, 1], [0, 0, 0]]⟩]

/-- The lower ends of the parameter box of `ladder`. -/
def ladderLo : List ℚ := [(1/1050 : ℚ), (1/1050 : ℚ), (1/1050 : ℚ), (20000000/21 : ℚ),
    (20000000/21 : ℚ), (20000000/21 : ℚ)]

/-- The upper ends of the parameter box of `ladder`. -/
def ladderHi : List ℚ := [(1/950 : ℚ), (1/950 : ℚ), (1/950 : ℚ), (20000000/19 : ℚ),
    (20000000/19 : ℚ), (20000000/19 : ℚ)]

/-- The common Lyapunov matrix of `ladder`. -/
def ladderP : List (List ℚ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

/-- The certificate for `ladder`: rate `100` and one witness per vertex. -/
def ladderCert : PolytopeLyapunovCert where
  rate := 100
  P := ⟨[[1], [0, 1], [0, 0, 1]], [1, 1, 1]⟩
  vertices := [
    ⟨[[1], [(-4000/7559 : ℚ), 1], [0, (-30236000/41138481 : ℚ), 1]], [(1511800/441 : ℚ),
      (2742565400/1111173 : ℚ), (5093570775800/18142070121 : ℚ)]⟩,
    ⟨[[1], [(-76000/151621 : ℚ), 1], [0, (-606484000/842103139 : ℚ), 1]], [(30324200/8379 : ℚ),
      (168420627800/66864861 : ℚ), (5439134016200/17684165919 : ℚ)]⟩,
    ⟨[[1], [(-84000/151621 : ℚ), 1], [0, (-606484000/838575139 : ℚ), 1]], [(30324200/8379 : ℚ),
      (167715027800/66864861 : ℚ), (5319551616200/17610077919 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-577676000/816471221 : ℚ), 1]], [(1520200/399 : ℚ),
      (163294244200/63688779 : ℚ), (5667781671800/17145895641 : ℚ)]⟩,
    ⟨[[1], [(-4000/7559 : ℚ), 1], [0, (-634956000/842103139 : ℚ), 1]], [(1511800/441 : ℚ),
      (168420627800/63336861 : ℚ), (5185151616200/17684165919 : ℚ)]⟩,
    ⟨[[1], [(-76000/151621 : ℚ), 1], [0, (-606484000/819663221 : ℚ), 1]], [(30324200/8379 : ℚ),
      (163932644200/60496779 : ℚ), (5533381671800/17212927641 : ℚ)]⟩,
    ⟨[[1], [(-84000/151621 : ℚ), 1], [0, (-606484000/816471221 : ℚ), 1]], [(30324200/8379 : ℚ),
      (163294244200/60496779 : ℚ), (5412388071800/17145895641 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-30404000/41775201 : ℚ), 1]], [(1520200/399 : ℚ),
      (2785013400/1010933 : ℚ), (5763299760200/16668305199 : ℚ)]⟩,
    ⟨[[1], [(-80000/159621 : ℚ), 1], [0, (-12131196000/16524927641 : ℚ), 1]], [(1520200/399 : ℚ),
      (3304985528200/1337464359 : ℚ), (2057486694863800/7287493089681 : ℚ)]⟩,
    ⟨[[1], [(-1520000/3200799 : ℚ), 1], [0, (-12803196000/17794839641 : ℚ), 1]],
      [(30483800/7581 : ℚ), (3558967928200/1411552359 : ℚ), (2423810056463800/7847524281681 : ℚ)]⟩,
    ⟨[[1], [(-80000/152419 : ℚ), 1], [0, (-220093036000/304688502781 : ℚ), 1]],
      [(30483800/7581 : ℚ), (60937700556200/24265257219 : ℚ), (647664245706600/2132819519467 : ℚ)]⟩,
    ⟨[[1], [(-80000/160419 : ℚ), 1], [0, (-11030716000/15606423561 : ℚ), 1]], [(1527800/361 : ℚ),
      (1040428237400/405378813 : ℚ), (2284079490719800/6882432790401 : ℚ)]⟩,
    ⟨[[1], [(-80000/159621 : ℚ), 1], [0, (-13408164000/17801895641 : ℚ), 1]], [(1520200/399 : ℚ),
      (3560379128200/1337464359 : ℚ), (2094394040648200/7102956360759 : ℚ)]⟩,
    ⟨[[1], [(-1520000/3200799 : ℚ), 1], [0, (-268867116000/363708345179 : ℚ), 1]],
      [(30483800/7581 : ℚ), (72741669035800/26819494821 : ℚ),
      (2465739863048200/7637875248759 : ℚ)]⟩,
    ⟨[[1], [(-80000/152419 : ℚ), 1], [0, (-11583844000/15612199561 : ℚ), 1]],
      [(30483800/7581 : ℚ), (446062844600/165069777 : ℚ), (658943641277400/2076422541613 : ℚ)]⟩,
    ⟨[[1], [(-80000/160419 : ℚ), 1], [0, (-12191844000/16767551561 : ℚ), 1]], [(1527800/361 : ℚ),
      (3353510312200/1216136439 : ℚ), (2322515434232200/6690253072839 : ℚ)]⟩,
    ⟨[[1], [(-80000/143621 : ℚ), 1], [0, (-11489680000/16524927641 : ℚ), 1]], [(1511800/441 : ℚ),
      (3304985528200/1203400359 : ℚ), (231880388318200/809721454409 : ℚ)]⟩,
    ⟨[[1], [(-80000/151621 : ℚ), 1], [0, (-12129680000/17801895641 : ℚ), 1]],
      [(30324200/8379 : ℚ), (3560379128200/1270432359 : ℚ),
      (46681517028012200/149162083575939 : ℚ)]⟩,
    ⟨[[1], [(-1680000/2880799 : ℚ), 1], [0, (-4378814480000/6398458558401 : ℚ), 1]],
      [(30324200/8379 : ℚ), (60937700556200/21839337219 : ℚ),
      (867000081869831800/2821720224254841 : ℚ)]⟩,
    ⟨[[1], [(-80000/144419 : ℚ), 1], [0, (-219516880000/327856190781 : ℚ), 1]],
      [(1520200/399 : ℚ), (446062844600/156405777 : ℚ), (48511716597915800/144584580134421 : ℚ)]⟩,
    ⟨[[1], [(-80000/143621 : ℚ), 1], [0, (-12699120000/17794839641 : ℚ), 1]], [(1511800/441 : ℚ),
      (3558967928200/1203400359 : ℚ), (40315106679515800/134902679318421 : ℚ)]⟩,
    ⟨[[1], [(-80000/151621 : ℚ), 1], [0, (-254723280000/363708345179 : ℚ), 1]],
      [(30324200/8379 : ℚ), (72741669035800/24138214821 : ℚ),
      (901339773760400200/2757272964801999 : ℚ)]⟩,
    ⟨[[1], [(-1680000/2880799 : ℚ), 1], [0, (-230463920000/327734894781 : ℚ), 1]],
      [(30324200/8379 : ℚ), (3121284712200/1039968439 : ℚ),
      (41959791221276200/130766223017619 : ℚ)]⟩,
    ⟨[[1], [(-80000/144419 : ℚ), 1], [0, (-11553520000/16767551561 : ℚ), 1]], [(1520200/399 : ℚ),
      (3353510312200/1094840439 : ℚ), (782236878077400/2230084357613 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-608080000/877279221 : ℚ), 1]], [(1520200/399 : ℚ),
      (2785013400/1010933 : ℚ), (2135219640648200/7350722592759 : ℚ)]⟩,
    ⟨[[1], [(-76000/152419 : ℚ), 1], [0, (-12193520000/17945273199 : ℚ), 1]],
      [(30483800/7581 : ℚ), (170907363800/60815181 : ℚ), (47599143797915800/150363444134421 : ℚ)]⟩,
    ⟨[[1], [(-84000/152419 : ℚ), 1], [0, (-12193520000/17878241199 : ℚ), 1]],
      [(30483800/7581 : ℚ), (170268963800/60815181 : ℚ), (46692589623515800/149801783006421 : ℚ)]⟩,
    ⟨[[1], [(-4000/7639 : ℚ), 1], [0, (-11611280000/17394903561 : ℚ), 1]], [(1527800/361 : ℚ),
      (165665748200/57911259 : ℚ), (2603772354719800/7671152470401 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-608080000/854536819 : ℚ), 1]], [(1520200/399 : ℚ),
      (170907363800/57623181 : ℚ), (1964030923832200/6478243624839 : ℚ)]⟩,
    ⟨[[1], [(-76000/152419 : ℚ), 1], [0, (-12193520000/17455551561 : ℚ), 1]],
      [(30483800/7581 : ℚ), (166243348200/55023259 : ℚ), (43761956450411800/132330536383941 : ℚ)]⟩,
    ⟨[[1], [(-84000/152419 : ℚ), 1], [0, (-12193520000/17394903561 : ℚ), 1]],
      [(30483800/7581 : ℚ), (165665748200/55023259 : ℚ), (42932061348011800/131870763895941 : ℚ)]⟩,
    ⟨[[1], [(-4000/7639 : ℚ), 1], [0, (-611120000/889440741 : ℚ), 1]], [(1527800/361 : ℚ),
      (8470864200/2757679 : ℚ), (2393009211695800/6742850257521 : ℚ)]⟩,
    ⟨[[1], [(-4000/7559 : ℚ), 1], [0, (-604720000/781631139 : ℚ), 1]], [(1511800/441 : ℚ),
      (2742565400/1111173 : ℚ), (2146025672463800/6549287313681 : ℚ)]⟩,
    ⟨[[1], [(-76000/151621 : ℚ), 1], [0, (-12129680000/15999959641 : ℚ), 1]],
      [(30324200/8379 : ℚ), (168420627800/66864861 : ℚ), (47911709602412200/134063661831939 : ℚ)]⟩,
    ⟨[[1], [(-84000/151621 : ℚ), 1], [0, (-12129680000/15932927641 : ℚ), 1]],
      [(30324200/8379 : ℚ), (167715027800/66864861 : ℚ), (46897904228012200/133502000703939 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-608080000/816471221 : ℚ), 1]], [(1520200/399 : ℚ),
      (163294244200/63688779 : ℚ), (2619194040648200/6841212360759 : ℚ)]⟩,
    ⟨[[1], [(-4000/7559 : ℚ), 1], [0, (-12699120000/15999959641 : ℚ), 1]], [(1511800/441 : ℚ),
      (168420627800/63336861 : ℚ), (1969250626719800/5775985430401 : ℚ)]⟩,
    ⟨[[1], [(-76000/151621 : ℚ), 1], [0, (-12129680000/15573601199 : ℚ), 1]],
      [(30324200/8379 : ℚ), (163932644200/60496779 : ℚ), (43948926005276200/118063470689619 : ℚ)]⟩,
    ⟨[[1], [(-84000/151621 : ℚ), 1], [0, (-12129680000/15512953199 : ℚ), 1]],
      [(30324200/8379 : ℚ), (163294244200/60496779 : ℚ), (43021994102876200/117603698201619 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-608080000/793728819 : ℚ), 1]], [(1520200/399 : ℚ),
      (2785013400/1010933 : ℚ), (2401912523832200/6017258176839 : ℚ)]⟩,
    ⟨[[1], [(-80000/159621 : ℚ), 1], [0, (-12769680000/16524927641 : ℚ), 1]], [(1520200/399 : ℚ),
      (3304985528200/1337464359 : ℚ), (723990962349400/2197815376253 : ℚ)]⟩,
    ⟨[[1], [(-1520000/3200799 : ℚ), 1], [0, (-256063920000/338101953179 : ℚ), 1]],
      [(30483800/7581 : ℚ), (3558967928200/1411552359 : ℚ),
      (48404706679515800/134902679318421 : ℚ)]⟩,
    ⟨[[1], [(-80000/152419 : ℚ), 1], [0, (-231676880000/304688502781 : ℚ), 1]],
      [(30483800/7581 : ℚ), (60937700556200/24265257219 : ℚ),
      (901339773760400200/2552984964801999 : ℚ)]⟩,
    ⟨[[1], [(-80000/160419 : ℚ), 1], [0, (-11611280000/15606423561 : ℚ), 1]], [(1527800/361 : ℚ),
      (1040428237400/405378813 : ℚ), (50254191221276200/130766223017619 : ℚ)]⟩,
    ⟨[[1], [(-80000/159621 : ℚ), 1], [0, (-268163280000/338236017179 : ℚ), 1]],
      [(1520200/399 : ℚ), (3560379128200/1337464359 : ℚ), (41853293302876200/122103202201619 : ℚ)]⟩,
    ⟨[[1], [(-1520000/3200799 : ℚ), 1], [0, (-5377342320000/6910458558401 : ℚ), 1]],
      [(30483800/7581 : ℚ), (72741669035800/26819494821 : ℚ),
      (932409018804247800/2494675539582761 : ℚ)]⟩,
    ⟨[[1], [(-80000/152419 : ℚ), 1], [0, (-12193520000/15612199561 : ℚ), 1]],
      [(30483800/7581 : ℚ), (446062844600/165069777 : ℚ), (43517415650411800/118356084871941 : ℚ)]⟩,
    ⟨[[1], [(-80000/160419 : ℚ), 1], [0, (-12833520000/16767551561 : ℚ), 1]], [(1527800/361 : ℚ),
      (3353510312200/1216136439 : ℚ), (2425504026095800/6053086113521 : ℚ)]⟩,
    ⟨[[1], [(-80000/143621 : ℚ), 1], [0, (-12064164000/16524927641 : ℚ), 1]], [(1511800/441 : ℚ),
      (3304985528200/1203400359 : ℚ), (2249921687048200/6593446128759 : ℚ)]⟩,
    ⟨[[1], [(-80000/151621 : ℚ), 1], [0, (-12736164000/17801895641 : ℚ), 1]],
      [(30324200/8379 : ℚ), (3560379128200/1270432359 : ℚ), (2631994040648200/7102956360759 : ℚ)]⟩,
    ⟨[[1], [(-1680000/2880799 : ℚ), 1], [0, (-218940724000/304688502781 : ℚ), 1]],
      [(30324200/8379 : ℚ), (60937700556200/21839337219 : ℚ),
      (2108765738232200/5789081552839 : ℚ)]⟩,
    ⟨[[1], [(-80000/144419 : ℚ), 1], [0, (-10975844000/15612199561 : ℚ), 1]], [(1520200/399 : ℚ),
      (446062844600/156405777 : ℚ), (2463230923832200/6229267624839 : ℚ)]⟩,
    ⟨[[1], [(-80000/143621 : ℚ), 1], [0, (-13334076000/17794839641 : ℚ), 1]], [(1511800/441 : ℚ),
      (3558967928200/1203400359 : ℚ), (2283823490719800/6423937110401 : ℚ)]⟩,
    ⟨[[1], [(-80000/151621 : ℚ), 1], [0, (-267459444000/363708345179 : ℚ), 1]],
      [(30324200/8379 : ℚ), (72741669035800/24138214821 : ℚ),
      (2670493601119800/6910458558401 : ℚ)]⟩,
    ⟨[[1], [(-1680000/2880799 : ℚ), 1], [0, (-11523196000/15606423561 : ℚ), 1]],
      [(30324200/8379 : ℚ), (3121284712200/1039968439 : ℚ), (2139798267695800/5633918905521 : ℚ)]⟩,
    ⟨[[1], [(-80000/144419 : ℚ), 1], [0, (-12131196000/16767551561 : ℚ), 1]], [(1520200/399 : ℚ),
      (3353510312200/1094840439 : ℚ), (2498467226095800/6053086113521 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-30404000/41775201 : ℚ), 1]], [(1520200/399 : ℚ),
      (2785013400/1010933 : ℚ), (5763299760200/16668305199 : ℚ)]⟩,
    ⟨[[1], [(-76000/152419 : ℚ), 1], [0, (-609676000/854536819 : ℚ), 1]], [(30483800/7581 : ℚ),
      (170907363800/60815181 : ℚ), (6080791287800/16236199561 : ℚ)]⟩,
    ⟨[[1], [(-84000/152419 : ℚ), 1], [0, (-609676000/851344819 : ℚ), 1]], [(30483800/7581 : ℚ),
      (170268963800/60815181 : ℚ), (5971320887800/16175551561 : ℚ)]⟩,
    ⟨[[1], [(-4000/7639 : ℚ), 1], [0, (-580564000/828328741 : ℚ), 1]], [(1527800/361 : ℚ),
      (165665748200/57911259 : ℚ), (6291007584200/15738246079 : ℚ)]⟩,
    ⟨[[1], [(-4000/7601 : ℚ), 1], [0, (-638484000/854536819 : ℚ), 1]], [(1520200/399 : ℚ),
      (170907363800/57623181 : ℚ), (5849720887800/16236199561 : ℚ)]⟩,
    ⟨[[1], [(-76000/152419 : ℚ), 1], [0, (-609676000/831216741 : ℚ), 1]], [(30483800/7581 : ℚ),
      (166243348200/55023259 : ℚ), (6169407584200/15793118079 : ℚ)]⟩,
    ⟨[[1], [(-84000/152419 : ℚ), 1], [0, (-609676000/828328741 : ℚ), 1]], [(30483800/7581 : ℚ),
      (165665748200/55023259 : ℚ), (6058781984200/15738246079 : ℚ)]⟩,
    ⟨[[1], [(-4000/7639 : ℚ), 1], [0, (-30556000/42354321 : ℚ), 1]], [(1527800/361 : ℚ),
      (8470864200/2757679 : ℚ), (6380674823800/15289909881 : ℚ)]⟩]
theorem ladderCert_ok : ladderCert.checkBox 3 ladderF ladderLo ladderHi ladderP = true := by
  decide +kernel

/-- The state matrix of the RC ladder, from KCL at its three nodes. -/
noncomputable def ladder (R₁ R₂ R₃ C₁ C₂ C₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / R₁ + 1 / R₂) / C₁, 1 / R₂ / C₁, 0;
    1 / R₂ / C₂, -(1 / R₂ + 1 / R₃) / C₂, 1 / R₃ / C₂;
    0, 1 / R₃ / C₃, -(1 / R₃) / C₃]

/-- The ladder matrix is `ladderF` at the conductances and inverse capacitances. -/
theorem ladder_eq_toMatrix (R₁ R₂ R₃ C₁ C₂ C₃ : ℝ) :
    ladder R₁ R₂ R₃ C₁ C₂ C₃ = ladderF.toMatrix 3 ![R₁⁻¹, R₂⁻¹, R₃⁻¹, C₁⁻¹, C₂⁻¹, C₃⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ladder, ladderF, MultiaffineRows.toMatrix, ofLists_apply, ofList_apply] <;> ring

/-- A tolerance of ±5 % on a positive nominal value, as a real interval. -/
def Within (x₀ x : ℝ) : Prop := x ∈ Icc (x₀ * (1 - 1 / 20)) (x₀ * (1 + 1 / 20))

private theorem inv_bounds {x₀ x : ℝ} {l h : ℚ} (hx₀ : 0 < x₀) (hx : Within x₀ x)
    (hl : (x₀ * (1 + 1 / 20))⁻¹ = (l : ℝ)) (hh : (x₀ * (1 - 1 / 20))⁻¹ = (h : ℝ)) :
    (l : ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ h := by
  have := inv_mem_Icc_of_tolerance hx₀ (by norm_num) hx
  rw [hl, hh] at this
  exact this

/-- Component values within ±5 % of `1 kΩ` and `1 µF` give a parameter in the box. -/
theorem ladder_mem_box {R₁ R₂ R₃ C₁ C₂ C₃ : ℝ} (hR₁ : Within 1000 R₁) (hR₂ : Within 1000 R₂)
    (hR₃ : Within 1000 R₃) (hC₁ : Within (1 / 1000000) C₁) (hC₂ : Within (1 / 1000000) C₂)
    (hC₃ : Within (1 / 1000000) C₃) :
    ![R₁⁻¹, R₂⁻¹, R₃⁻¹, C₁⁻¹, C₂⁻¹, C₃⁻¹] ∈
      Icc (fun j : Fin 6 => (ladderLo.getD j 0 : ℝ)) (fun j => (ladderHi.getD j 0 : ℝ)) := by
  have g := fun {R : ℝ} (h : Within 1000 R) =>
    inv_bounds (l := 1 / 1050) (h := 1 / 950) (by norm_num) h (by norm_num) (by norm_num)
  have cc := fun {C : ℝ} (h : Within (1 / 1000000) C) =>
    inv_bounds (l := 20000000 / 21) (h := 20000000 / 19) (by norm_num) h (by norm_num)
      (by norm_num)
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;>
    first
      | exact (g hR₁).1
      | exact (g hR₁).2
      | exact (g hR₂).1
      | exact (g hR₂).2
      | exact (g hR₃).1
      | exact (g hR₃).2
      | exact (cc hC₁).1
      | exact (cc hC₁).2
      | exact (cc hC₂).1
      | exact (cc hC₂).2
      | exact (cc hC₃).1
      | exact (cc hC₃).2

/-- **Quadratic stability of the RC ladder under ±5 % tolerances.** There is a constant `M` such
that, for every way the six component values vary in time within ±5 % of nominal, every solution
of `ẋ = A (R (t), C (t)) x` decays as `‖x t‖ ≤ M exp (-100 t) ‖x 0‖`. -/
theorem ladder_quadraticStability :
    ∃ M : ℝ, ∀ (R C : ℝ → Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
      (∀ t, 0 ≤ t → ∀ i, Within 1000 (R t i) ∧ Within (1 / 1000000) (C t i)) →
      ContinuousOn x (Ici 0) →
      (∀ t, 0 ≤ t → HasDerivWithinAt x
        (ladder (R t 0) (R t 1) (R t 2) (C t 0) (C t 1) (C t 2) *ᵥ x t) (Ici t) t) →
      ∀ t, 0 ≤ t → ‖WithLp.toLp 2 (x t)‖ ≤ M * Real.exp (-(100 * t)) * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨M, hM⟩ := PolytopeLyapunovCert.exists_norm_le_exp_of_checkBox ladderCert_ok
  refine ⟨M, fun R C x hRC hc hx t ht => ?_⟩
  have h := hM (fun t => ![(R t 0)⁻¹, (R t 1)⁻¹, (R t 2)⁻¹, (C t 0)⁻¹, (C t 1)⁻¹, (C t 2)⁻¹]) x
    (fun t ht => ladder_mem_box (hRC t ht 0).1 (hRC t ht 1).1 (hRC t ht 2).1 (hRC t ht 0).2
      (hRC t ht 1).2 (hRC t ht 2).2) hc (fun t ht => by rw [← ladder_eq_toMatrix]; exact hx t ht)
    t ht
  simpa [ladderCert] using h

/-- **Frozen-parameter stability of the RC ladder.** For fixed component values within ±5 % of
nominal, `ẋ = A x` is exponentially stable. -/
theorem ladder_isExponentiallyStable {R₁ R₂ R₃ C₁ C₂ C₃ : ℝ} (hR₁ : Within 1000 R₁)
    (hR₂ : Within 1000 R₂) (hR₃ : Within 1000 R₃) (hC₁ : Within (1 / 1000000) C₁)
    (hC₂ : Within (1 / 1000000) C₂) (hC₃ : Within (1 / 1000000) C₃) :
    (toEuclideanCLM (𝕜 := ℝ) (ladder R₁ R₂ R₃ C₁ C₂ C₃)).IsExponentiallyStable := by
  rw [ladder_eq_toMatrix]
  exact PolytopeLyapunovCert.isExponentiallyStable_of_checkBox ladderCert_ok
    (ladder_mem_box hR₁ hR₂ hR₃ hC₁ hC₂ hC₃)

/-- A corrupted vertex witness is rejected. -/
example : ({ ladderCert with vertices := ladderCert.vertices.tail } : PolytopeLyapunovCert).checkBox
    3 ladderF ladderLo ladderHi ladderP = false := by decide +kernel

/-- Rate `200` with the same vertex witnesses is rejected. This shows only that these witnesses
do not certify rate `200`; it does not show that the box has no common Lyapunov function with
that rate, nor what the largest certifiable rate is. -/
example : ({ ladderCert with rate := 200 } : PolytopeLyapunovCert).checkBox
    3 ladderF ladderLo ladderHi ladderP = false := by decide +kernel

/-- The ladder box with its bounds swapped is rejected. -/
example : ladderCert.checkBox 3 ladderF ladderHi ladderLo ladderP = false := by decide +kernel

/-! ### A series RLC circuit -/

/-- The terms of `rlc`. -/
def rlcF : MultiaffineRows 3 where
  terms := [⟨[2], [[0, 1], [0, 0]]⟩,
    ⟨[1], [[0, 0], [-1, 0]]⟩,
    ⟨[0, 1], [[0, 0], [0, -1]]⟩]

/-- The lower ends of the parameter box of `rlc`. -/
def rlcLo : List ℚ := [(19/2 : ℚ), (20000/21 : ℚ), (2000000/21 : ℚ)]

/-- The upper ends of the parameter box of `rlc`. -/
def rlcHi : List ℚ := [(21/2 : ℚ), (20000/19 : ℚ), (2000000/19 : ℚ)]

/-- The common Lyapunov matrix of `rlc`. -/
def rlcP : List (List ℚ) := [[(3/250 : ℚ), (53/1000 : ℚ)], [(53/1000 : ℚ), 1]]

/-- The certificate for `rlc`: rate `3000` and one witness per vertex. -/
def rlcCert : PolytopeLyapunovCert where
  rate := 3000
  P := ⟨[[1], [(53/12 : ℚ), 1]], [(3/250 : ℚ), (9191/12000 : ℚ)]⟩
  vertices := [
    ⟨[[1], [-1, 1]], [(608/21 : ℚ), (41392/21 : ℚ)]⟩,
    ⟨[[1], [(113/152 : ℚ), 1]], [(608/21 : ℚ), (3103231/798 : ℚ)]⟩,
    ⟨[[1], [(4049/1316 : ℚ), 1]], [(752/19 : ℚ), (463398797/131271 : ℚ)]⟩,
    ⟨[[1], [(1476/329 : ℚ), 1]], [(752/19 : ℚ), (684370352/131271 : ℚ)]⟩,
    ⟨[[1], [(-1861/361 : ℚ), 1]], [(608/21 : ℚ), (8062576/48013 : ℚ)]⟩,
    ⟨[[1], [(-9853/2888 : ℚ), 1]], [(608/21 : ℚ), (721666391/288078 : ℚ)]⟩,
    ⟨[[1], [(7/188 : ℚ), 1]], [(752/19 : ℚ), (2537951/893 : ℚ)]⟩,
    ⟨[[1], [(68/47 : ℚ), 1]], [(752/19 : ℚ), (4344016/893 : ℚ)]⟩]
theorem rlcCert_ok : rlcCert.checkBox 2 rlcF rlcLo rlcHi rlcP = true := by
  decide +kernel

/-- The series RLC matrix is `rlcF` at `(R, 1/L, 1/C)`. -/
theorem rlc_eq_toMatrix (R L C : ℝ) :
    !![0, 1 / C; -(1 / L), -(R / L)] = rlcF.toMatrix 2 ![R, L⁻¹, C⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rlcF, MultiaffineRows.toMatrix, ofLists_apply, ofList_apply]
  ring

/-- **Frozen-parameter stability of the series RLC circuit**: for `(R, 1/L, 1/C)` in the box,
`ẋ = A x` is exponentially stable. -/
example {R L C : ℝ}
    (h : ![R, L⁻¹, C⁻¹] ∈
      Icc (fun j : Fin 3 => (rlcLo.getD j 0 : ℝ)) (fun j => (rlcHi.getD j 0 : ℝ))) :
    (toEuclideanCLM (𝕜 := ℝ) !![0, 1 / C; -(1 / L), -(R / L)]).IsExponentiallyStable := by
  rw [rlc_eq_toMatrix]
  exact PolytopeLyapunovCert.isExponentiallyStable_of_checkBox rlcCert_ok h

/-! ### Reversed and missing bounds

A constant stable matrix `A = !![-1]` has the same corner matrices for every pair of bounds, so
the same witnesses pass the vertex check for the reversed bounds `lo = [1]`, `hi = [0]`, which
describe an empty box. `checkBox` rejects them, and also a missing upper bound. -/

/-- The constant matrix `!![-1]` as a matrix in one parameter that it does not use. -/
def constF : MultiaffineRows 1 where
  terms := [⟨[], [[-1]]⟩]

/-- `P = 1`, rate `1/2`: the shifted residual is `1`, at both corners. -/
def constCert : PolytopeLyapunovCert where
  rate := 1/2
  P := ⟨[[1]], [1]⟩
  vertices := [⟨[[1]], [1]⟩, ⟨[[1]], [1]⟩]

example : constCert.checkBox 1 constF [0] [1] [[1]] = true := by decide +kernel

/-- The vertex check alone accepts the corners of the reversed bounds. -/
example : constCert.check 1 ((Cslib.BitString.enumList 1).map fun v =>
    constF.evalRows 1 (vertexAt [1] [0] v)) [[1]] = true := by decide +kernel

/-- **Reversed bounds are rejected.** -/
example : constCert.checkBox 1 constF [1] [0] [[1]] = false := by decide +kernel

/-- **A missing bound is rejected**, rather than read as `0`. -/
example : constCert.checkBox 1 constF [0] [] [[1]] = false := by decide +kernel

/-! ### A circuit that is stable at the nominal values but not on the box -/

/-- The terms of `tank`. -/
def tankF : MultiaffineRows 4 where
  terms := [⟨[0, 2], [[-1, 0], [0, 0]]⟩,
    ⟨[1, 2], [[1, 0], [0, 0]]⟩,
    ⟨[2], [[0, -1], [0, 0]]⟩,
    ⟨[3], [[0, 0], [1, 0]]⟩]

/-- The lower ends of the parameter box of `tank`. -/
def tankLo : List ℚ := [(1/1050 : ℚ), (57/62500 : ℚ), (20000000/21 : ℚ), (20000/21 : ℚ)]

/-- The upper ends of the parameter box of `tank`. -/
def tankHi : List ℚ := [(1/950 : ℚ), (63/62500 : ℚ), (20000000/19 : ℚ), (20000/19 : ℚ)]

/-- The nominal tank matrix `!![-40, -10⁶; 1000, 0]`. -/
theorem tank_nominal :
    tankF.evalRows 2 ![(1/1000 : ℚ), (24/25000 : ℚ), 1000000, 1000] =
      [[-40, -1000000], [1000, 0]] := by decide +kernel

/-- A nominal Lyapunov certificate, `P = !![10⁻⁶, 1/(5·10⁷); 1/(5·10⁷), 10⁻³]`. -/
def tankNominalCert : LyapunovCert :=
  ⟨⟨[[1], [(1/50 : ℚ), 1]], [(1/1000000 : ℚ), (2499999/2500000000 : ℚ)]⟩,
    ⟨[[1], [(1/50 : ℚ), 1]], [(1/25000 : ℚ), (2499999/62500000 : ℚ)]⟩⟩

/-- **The nominal tank is exponentially stable.** -/
example : (toEuclideanCLM (𝕜 := ℝ) ((ofLists 2 2
    (tankF.evalRows 2 ![(1/1000 : ℚ), (24/25000 : ℚ), 1000000, 1000])).map
      ((↑) : ℚ → ℝ))).IsExponentiallyStable :=
  LyapunovCert.isExponentiallyStable_of_check (P := [[(1/1000000 : ℚ), (1/50000000 : ℚ)],
    [(1/50000000 : ℚ), (1/1000 : ℚ)]]) (c := tankNominalCert) (by decide +kernel)

/-- The failing vertex: `g` at its lower end, `gm` at its upper end, `1/C` and `1/L` low. -/
def tankBad : List Bool := [false, true, false, false]

/-- A rate-`0` instability certificate at the failing vertex, with `P = -diag (C, L)`: the
residual is `diag (2 (gm - g), 0) ⪰ 0` and `x₀ = (1, 0)` has negative energy. -/
def tankBadCert : InstabilityCert := ⟨0, [1, 0], ⟨[[1], [0, 1]], [(73/656250 : ℚ), 0]⟩⟩

theorem tankBadCert_ok : tankBadCert.check 2 (tankF.evalRows 2 (vertexAt tankLo tankHi tankBad))
    [[(-21/20000000 : ℚ), 0], [0, (-21/20000 : ℚ)]] = true := by decide +kernel

/-- **No certificate covers the tank's box.** The frozen circuit at the failing vertex is not
asymptotically stable, while any accepted box certificate would make it exponentially stable. -/
theorem tank_not_exists_checkBox :
    ¬∃ (c : PolytopeLyapunovCert) (P : List (List ℚ)),
      c.checkBox 2 tankF tankLo tankHi P = true := by
  rintro ⟨c, P, h⟩
  have hq : ∀ j : Fin 4, tankLo.getD j 0 ≤ vertexAt tankLo tankHi tankBad j ∧
      vertexAt tankLo tankHi tankBad j ≤ tankHi.getD j 0 := by decide +kernel
  have hs := PolytopeLyapunovCert.isExponentiallyStable_of_checkBox h
    (θ := fun j => (vertexAt tankLo tankHi tankBad j : ℝ))
    ⟨fun j => Rat.cast_le.2 (hq j).1, fun j => Rat.cast_le.2 (hq j).2⟩
  rw [← MultiaffineRows.map_ofLists_evalRows] at hs
  exact InstabilityCert.not_isAsymptoticallyStable_of_check tankBadCert_ok le_rfl
    hs.isAsymptoticallyStable

end CslibFrontierTests.PolytopeLyapunov
