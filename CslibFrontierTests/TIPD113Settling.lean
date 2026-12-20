/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `CslibFrontierTests.TIPD113` has no public section, so `import all` is needed to read its
-- circuit (`acqText`, `acqParsed`, `acqCert` and their checks), `tAcq`, `AcqStart` and the start
-- sets `fullReset`, `partialReset`, `stepWithin` with `chargeShare_mem_partialReset`.
import all CslibFrontierTests.TIPD113
import CslibFrontier.Algorithms.LinearAlgebra.FreeResponseCertificate
import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate

/-! # TIPD113: settling of the ADS8881 sampling capacitors at the end of the acquisition

The settling certificate of the TIPD113 pilot (#9375, milestone 3, first two items), for the
circuit of `CslibFrontierTests.TIPD113` (#9820): both OPA320 macromodels as unity-gain buffers,
`RFLT = 22 Ω` in each leg, `CFLT = 2.2 nF` across the ADC inputs, the 4 pF pin capacitances, and
the sampling branches `96 Ω + 55 pF` of the ADS8881 (`acqText`). Every certificate below was
produced by an untrusted exact generator and is checked by the kernel (`decide +kernel`).

## The model and its assumptions (the trust boundary)

* **The phase.** The acquisition phase alone, `t ∈ [0, t_ACQ]` with `t_ACQ = 290 ns`
  (`tAcq`), as the fixed LTI circuit `acqText` with Kirchhoff semantics. The switching, the
  conversion phase, the switch's nonlinearity and charge injection, the ESD diodes and slew-rate
  limits are outside the model (#9375, "Out of scope"); so are the macromodel's own limits
  (#9820).
* **The input.** The two non-inverting inputs are held at `vcm ± v / 2` during the phase
  (`acqInput`): the differential input `v` and the common mode `vcm` of `AcqStart`.
* **The start (`StartsAt`).** The driver and the ADC inputs are at their equilibrium with the
  held input: the internal nodes of each macromodel, its output node and the ADC input of its leg
  at `κ0 (vcm ± v / 2)` with `κ0 = A0 / (1 + A0) = 1412538 / 1412539` (the DC gain of the
  buffer), no current in the output inductances; the sampling capacitors hold `shP`, `shN`. This
  is the kickback state of #9375: `CFLT` has recovered during the conversion, and the sampling
  capacitors start from the kickback-state sets of #9820 (`fullReset`, `partialReset`). Whether
  the driver recovers within the conversion time is not certified here (milestone 5).

## What is certified

* `sample_sub_eq`: for every trajectory of the circuit with that input and that start, the
  differential voltage on the sampling capacitors at `t_ACQ` is exactly
  `v - v / 1412539 + κ (shP - shN - κ0 v)`, where `kickGain` (`κ`) is the free response of the
  circuit at `t_ACQ` from a unit differential deviation of the sampling capacitors. The first
  error term is the buffers' DC gain error, the second the settling error.
* `kickGain_mem`: `κ ∈ [1.5084, 1.5091] · 10⁻⁴`. The certificate `settleCert` steps a rational
  Taylor enclosure of `exp (t A)` (#9372) along 50 steps of `5.8 ns` with order 30, in the
  energy norm of a decay certificate, for the 5-state differential mode `Gd` of the circuit.
  An untrusted computation (mpmath, 60 digits) gives `κ = 1.508763 · 10⁻⁴`.
* The mode decomposition: the circuit's state matrix maps the differential-mode subspace
  (`Vd`, leg A minus leg B) and the common-mode subspace (`Vc`) into themselves, with the
  matrices `Gd.A` and `Ac`, and the differential output does not see the common mode. So the
  common mode and the common-mode kickback (`shP + shN`) do not enter the error at all, exactly.
* **Full reset** (`fullReset`, SBAA531 §3.2): the error is `-v (1 / 1412539 + κ0 κ)`, so ½ LSB
  (17.2 µV) is certified for `|v| ≤ 0.113 V` (`fullReset_settles`) and refuted for every
  `|v| ≥ 0.114 V` (`fullReset_fails`). The negative client of #9375 is `fullReset_step2_fails`:
  the start `vcm = 2.25 V`, `v = 2 V` from `vPrev = 0` lies in `fullReset ∩ stepWithin 2`, and
  its error lies in `[-303.4, -303] µV`, about 9 LSB.
* **Partial reset** (`partialReset`, SBAA531 §2.2): when the previous leg voltages lie in
  `[0, L]`, `|v| ≤ L` and the input moved by at most `ΔV`, with `L / 10 + ΔV ≤ 0.1 V`, the error
  is at most 17.2 µV (`partialReset_settles`). At the issue's 2 V test point (`vcm = 2.25 V`,
  `v = vPrev = 2 V`, reset by charge sharing with `Cres = 5.5 pF`) it is in
  `[-28.9, -28.8] µV` (`partialReset_2V_fails`).

So with the #9820 macromodel the acquisition settles to ½ LSB only for small inputs and steps,
in both kickback models; the issue's quick check (single-pole driver, 11.5 µV for the 10 % reset)
does not carry over. The slowest closed-loop mode of the differential mode is at
`-1.565 · 10⁷ ± 7.76 · 10⁶ i` per second (numerical), the series resonance of the buffer's
inductive closed-loop output impedance with `2 CFLT`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIPD113Settling

open Set Matrix NormedSpace Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.Electrical
  Cslib.Electrical.Text CslibFrontierTests.TIPD113

/-! ### The differential mode and its certificate -/

/-- The DC gain `A0 / (1 + A0)` of the OPA320 macromodel as a unity-gain buffer. -/
def κ0 : ℚ := 1412538 / 1412539

/-- The differential mode of the acquisition phase: the state is leg A minus leg B of the
voltages on `CP` and `CQ` of the macromodels, the current of their output inductances, the
voltages on the sampling capacitors and at the ADC inputs. The output is the differential voltage
on the sampling capacitors, twice the fourth state. -/
def Gd : RatLTI 5 1 1 where
  A := [[(-50000000000/496507107 : ℚ), 0, (-2200000000000/703 : ℚ), 0, (-100000000000/703 : ℚ)],
    [(1000000000000/637 : ℚ), (-1000000000000/637 : ℚ), 0, 0, 0], [0, (1000000000/207 : ℚ),
    (-113000000000/207 : ℚ), 0, (-1000000000/207 : ℚ)], [0, 0, 0, (-6250000000/33 : ℚ),
    (6250000000/33 : ℚ)], [0, 0, (250000000000/1101 : ℚ), (7812500000/3303 : ℚ), (-7812500000/3303
    : ℚ)]]
  B := [[0], [0], [0], [0], [0]]
  C := [[0, 0, 0, 2, 0]]
  D := [[0]]

/-- The decay certificate of the differential mode. Only the non-expansion of its energy norm and
its output bound are used; its rate is small. -/
def dmDecay : DecayCert where
  α := 94208
  lo := (1496221/4503599627370496 : ℚ)
  hi := (194657/17179869184 : ℚ)
  γ := 1536621568
  β := 0
  P := [[(471022576833/9223372036854775808 : ℚ), (-376014563651/1180591620717411303424 : ℚ),
    (-537392566065/2305843009213693952 : ℚ), (-1258042567205/18889465931478580854784 : ℚ),
    (-1351160661703/36893488147419103232 : ℚ)], [(-376014563651/1180591620717411303424 : ℚ),
    (117671909901/295147905179352825856 : ℚ), (961368040617/36893488147419103232 : ℚ),
    (1781073918717/37778931862957161709568 : ℚ), (570086787979/147573952589676412928 : ℚ)],
    [(-537392566065/2305843009213693952 : ℚ), (961368040617/36893488147419103232 : ℚ),
    (1588791700767/144115188075855872 : ℚ), (563623336309/36893488147419103232 : ℚ),
    (1466591307271/1152921504606846976 : ℚ)], [(-1258042567205/18889465931478580854784 : ℚ),
    (1781073918717/37778931862957161709568 : ℚ), (563623336309/36893488147419103232 : ℚ),
    (113664035149/36893488147419103232 : ℚ), (651200520373/18446744073709551616 : ℚ)],
    [(-1351160661703/36893488147419103232 : ℚ), (570086787979/147573952589676412928 : ℚ),
    (1466591307271/1152921504606846976 : ℚ), (651200520373/18446744073709551616 : ℚ),
    (190412516027/72057594037927936 : ℚ)]]
  decayW := ⟨[[1], [(167762144772155728900530821/2768676180082322904270859888296 : ℚ), 1],
    [(5631537742953735686995425804620 / 127013019761276563233425697375579 : ℚ),
    (-324514444287455020467767048422658335848289880469711055431296 /
    66055406449267525308110758428021654887820200401725009144021755 : ℚ), 1],
    [(7093295495612842919833479397615 / 559829212666050994537033195528117248 : ℚ),
    (-319773034546994819558332978342296171205188531163070585652045649 /
    35993326752580077470288319824395287661753675918098350582540878212480 : ℚ),
    ((-(84973917398653834129279 * 10 ^ 60 +
    674613664799161393900782032467657028064239769780830445745303)) /
    (295085442920974448532779831299 * 10 ^ 60 +
    133841899757964051529797469471285339126096618698837592199168) : ℚ), 1],
    [(89713439125626089936329275173616559 / 12876071891319172874351763497146696704 : ℚ),
    (-26215193514886386787669992454066072525793171960952539259764327927 /
    35993326752580077470288319824395287661753675918098350582540878212480 : ℚ),
    ((-(7083138660906626683550849 * 10 ^ 60 +
    748214049044451087701946800326886008828962836107438144311369)) /
    (295085442920974448532779831299 * 10 ^ 60 +
    133841899757964051529797469471285339126096618698837592199168) : ℚ),
    ((-(2774387395455771271104018295592707932196076864027388 * 10 ^ 60 +
    422930565093723613570817964080328868534510224790564404112979)) /
    (416861213200300351995307075314736285779623656615842702 * 10 ^ 60 +
    491136769487003717624465483324884983935654944613831005753619) : ℚ), 1]],
    [(15047153152621320131906847219/15193345007571902956323209216 : ℚ),
    (7739461791058592883511614747697360109472121572954156384721895 /
    7740043244955609405586329485703821882292531337757711583412224 : ℚ), ((2183101347367531135570400
    * 10 ^ 60 + 30326215094547215051280848998797579940068108550978773360501) /
    (218355534241114267787 * 10 ^ 60 +
    187993706156558383759439837448406380329097978910309949112320) : ℚ),
    ((416861213200300351995307075314736285779623656615842702 * 10 ^ 60 +
    491136769487003717624465483324884983935654944613831005753619) /
    (417103335947519428898206343868416838107839353624444227 * 10 ^ 60 +
    188831958115995980546412836071828042832496096661905225023488) : ℚ), (((277943897983103 * 10 ^
    60 + 10363377740665372961357880490967706580787294333782216627684) * 10 ^ 60 +
    103315097528972222232009057064057106931308169331651670233663) / ((553660712219665 * 10 ^ 60 +
    38777353147651091490725776043266711044476164146919122540734) * 10 ^ 60 +
    91003667149169446881810453168603732840082029617231469477888) : ℚ)]⟩
  loW := ⟨[[1], [(-376014563651/59898664476800 : ℚ), 1], [(-429914052852/93591663245 : ℚ),
    (579750216574130803333680640/1519466312782235314084733 : ℚ), 1],
    [(-251608513441/191675726325760 : ℚ), (52868932205842497348467345/72934383013547295076067184 :
    ℚ), (-2562844002729009394213074297136629723 / 510733392692821491582129660110040166400 : ℚ), 1],
    [(-1351160661703/1871833264900 : ℚ), (85640567704747041808417568/1519466312782235314084733 :
    ℚ), (-49469690555539272781688736285386161 / 99752615760316697574634699240242220 : ℚ),
    (28221541953362892060231380525783405143531314951843840 /
    2442330931473278442664145413373115855588646854708161 : ℚ), 1]],
    [(467958316225/9223372036854775808 : ℚ),
    (4558398938346705942254199/70715861373473743371657935008563200 : ℚ),
    (124690769700395871968293374050302775 / 218978173441539087480281550083895303602176 : ℚ),
    (2442330931473278442664145413373115855588646854708161 /
    904451345750580294107522283005185772580839374569026774630400 : ℚ),
    (5379234677079713267780740533418435116968041858201553594895826575 /
    2815815852262014258082946544597560473121254853716625504905702865371136 : ℚ)]⟩
  hiW := ⟨[[1], [(376014563651/13316436293164928 : ℚ), 1], [(2149570264260/104034658540351 : ℚ),
    (-136589113024649439740005691904 / 59374689106702454933135853017981 : ℚ), 1],
    [(66212766695/11213841088980992 : ℚ), (-11859251728333231849591244143 /
    2849985077121717836790520944863088 : ℚ), (-535491397532434389158022907447312097955395621 /
    10556514521533364386551091038470481970523181056 : ℚ), 1], [(71113719037/21902033376916 : ℚ),
    (-60748452944351244764008248992 / 178124067320107364799407559053943 : ℚ),
    (-43565405841194715953392410775539872008962955 / 10309096212434926158741299842256330049339044 :
    ℚ), (-1866966539453916962770952986886588768049250470689336730128384 /
    211745338566758849233368251435519369472939958878104114738884289 : ℚ), 1]],
    [(104034658540351/9223372036854775808 : ℚ), (178124067320107364799407559053943 /
    15721273105527739192745469978683113472 : ℚ), (2577274053108731539685324960564082512334761 /
    8556794487557895169668216650720421020570780434432 : ℚ),
    (211745338566758849233368251435519369472939958878104114738884289 /
    18694398882155943581514440162302363544458723152418316982887557103616 : ℚ), ((807603039334416 *
    10 ^ 60 + 537417395497420503194133083908998514335273262109310064239265) /
    (244125754333873835254 * 10 ^ 60 +
    777953209398592151926213045522276508084876398299616393560064) : ℚ)]⟩
  outputW := ⟨[[1], [(-376014563651/60290889834624 : ℚ), 1], [(-716523421420/157007525611 : ℚ),
    (1751316983281802348904638976/28236789673806316542399095 : ℚ), 1],
    [(-1258042567205/964654237353984 : ℚ), (53218223383382381956463249/451788634780901064678385520
    : ℚ), (201264064875211579788791788703101823087 / 140592472051034481641108579563530483683328 :
    ℚ), 1], [(-1351160661703/1884090307332 : ℚ),
    (258710523069487510199634272/28236789673806316542399095 : ℚ),
    (14315974863364568945764332477741337249 / 137297335987338360977645097230010237972 : ℚ),
    (4180300065711831869164042544169961571888778220258875362840576 /
    56649388075460985237754381737522024775187563006270614128383 : ℚ), 1]],
    [(706819775953637631/9007199254740992 : ℚ), (42372324242041475247739878750665 /
    69510663422220357530986714497024 : ℚ), (51507335865987963962895269104758493293112251 /
    3973974857909162389924344968150945628160 : ℚ),
    (56649388075460985237754381737522024775187563006270614128383 /
    81046042206737377921031042316661743796906925696178469208064 : ℚ), ((1397843357449541 * 10 ^ 60
    + 570465034869671431102627885389655359874099865934388741097695) / (63781540756853 * 10 ^ 60 +
    178163552283274341712524511106925296806948304461591312596992) : ℚ)]⟩
  inputW := ⟨[[1]], [0]⟩

private structure FreeStepZ where
  h : ℚ
  c : List ℤ
  D : ℕ
  r : ℚ

private def FreeStepZ.toFreeStep (s : FreeStepZ) : FreeStep :=
  ⟨s.h, ratOfZ s.D s.c, s.r⟩

private def settleZ : StepBandCert.IntData where
  A := [
    [(-8871913050000000000), 0, (-275702114948059800000000000), 0, (-12531914315820900000000000)],
    [138303544176171000000000000, (-138303544176171000000000000), 0, 0, 0],
    [0, 425600761546961000000000, (-48092886054806593000000000), 0, (-425600761546961000000000)],
    [0, 0, 0, (-16685484401556993750000000), 16685484401556993750000000],
    [0, 0, 20004395467806750000000000, 208379119456320312500000, (-208379119456320312500000)]]
  a := 88099357640220927
  P := [
    [1929308474707968, (-12032466036832), (-8804639802408960), (-2516085134410),
      (-1383588517583872)],
    [(-12032466036832), 15062004467328, 984440873591808, 1781073918717, 145942217722624],
    [(-8804639802408960), 984440873591808, 416492211605864448, 577150296380416,
      48057263956656128],
    [(-2516085134410), 1781073918717, 577150296380416, 116391971992576, 1333658665723904],
    [(-1383588517583872), 145942217722624, 48057263956656128, 1333658665723904, 99830997202763776]]
  p := 2 ^ 75

private def settleStepsZ : List FreeStepZ := [
  ⟨(29/5000000000 : ℚ), [(-30702141006), (-25649752750), (-623178128),
    2965184267555, 72478177283], 2 ^ 44, (12374077/18446744073709551616 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-83736351261), (-77759686894), (-1330965395),
    1047184421765, 95127956381], 2 ^ 44, (202763510429/302231454903657293676544 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-135795627096), (-130336094607), (-1890177582),
    415280848546, 100883552531], 2 ^ 44, (50696395303/75557863725914323419136 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-180742263886), (-176157544880), (-2328268583),
    205809198421, 100709915105], 2 ^ 44, (405596607451/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-217450465896), (-213766614550), (-2668060739),
    134871846612, 98295945979], 2 ^ 44, (405617578327/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-246325412055), (-243469545896), (-2925161471),
    109198576431, 94925115832], 2 ^ 44, (405653411633/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-268193687086), (-266068963816), (-3111715777),
    98190364859, 91080206092], 2 ^ 44, (202842829645/302231454903657293676544 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-283946803804), (-282456301153), (-3237960434),
    91846071218, 86972118721], 2 ^ 44, (202877745133/302231454903657293676544 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-294430469463), (-293484351042), (-3312815556),
    86928975541, 82714702224], 2 ^ 44, (202891419807/302231454903657293676544 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-300414145604), (-299931379895), (-3344142070),
    82419013625, 78383091524], 2 ^ 44, (50725548561/75557863725914323419136 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-302586588782), (-302494922274), (-3338884166),
    78018236952, 74033666800], 2 ^ 44, (50729044261/75557863725914323419136 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-301559534478), (-301794933859), (-3303169639),
    73660151681, 69711319647], 2 ^ 44, (50737117043/75557863725914323419136 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-297873677033), (-298379637925), (-3242392322),
    69349079677, 65452478790], 2 ^ 44, (101482706641/151115727451828646838272 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-292005041634), (-292731892495), (-3161284798),
    65107970369, 61286679724], 2 ^ 44, (405958551339/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-284371141173), (-285275382568), (-3063984271),
    60961811836, 57237598703], 2 ^ 44, (406032172683/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-275336737403), (-276380427798), (-2954092774),
    56932691019, 53323858303], 2 ^ 44, (406108862723/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-265219165871), (-266369355532), (-2834732294),
    53038632363, 49559709906], 2 ^ 44, (406177084583/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-254293229982), (-255521441466), (-2708595210),
    49293631183, 45955631788], 2 ^ 44, (406228113951/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-242795684193), (-244077436964), (-2577990385),
    45708036182, 42518859317], 2 ^ 44, (406298179939/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-230929330595), (-232243707017), (-2444885182),
    42289006867, 39253856225], 2 ^ 44, (406352294081/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-218866754128), (-220196004081), (-2310943725),
    39040959186, 36162733204], 2 ^ 44, (101593573103/151115727451828646838272 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-206753721092), (-208082902515), (-2177561634),
    35965974180, 33245618917], 2 ^ 44, (406392980793/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-194712264995), (-196028917778), (-2045897522),
    33064164378, 30500987954], 2 ^ 44, (406465686117/604462909807314587353088 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-182843482638), (-184137333375), (-1916901480),
    30333999039, 27925949832], 2 ^ 44, (812953728511/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-171230062334), (-172492757585), (-1791340793),
    27772591206, 25516502804], 2 ^ 44, (812992956815/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-159938564990), (-161163430833), (-1669823094),
    25375949942, 23267755946], 2 ^ 44, (813085683303/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-149021477740), (-150203303482), (-1552817178),
    23139201086, 21174122707], 2 ^ 44, (813225888919/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-138519058571), (-139653902656), (-1440671657),
    21056779647, 19229488843], 2 ^ 44, (813363506455/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-128460989393), (-129546005628), (-1333631648),
    19122596742, 17427357416], 2 ^ 44, (813444801143/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-118867853814), (-119901136177), (-1231853658),
    17330183719, 15760973306], 2 ^ 44, (813468196359/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-109752454901), (-110732899298), (-1135418833),
    15672815922, 14223429465], 2 ^ 44, (813611970895/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-101120987091), (-102048168545), (-1044344708),
    14143618294, 12807756956], 2 ^ 44, (813682231267/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-92974075519), (-93848139384), (-958595610),
    12735654865, 11507000619], 2 ^ 44, (813721079389/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-85307694991), (-86129260877), (-878091824),
    11442003945, 10314282039], 2 ^ 44, (813823146817/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-78113980004), (-78884057205), (-802717657),
    10255820697, 9222851346], 2 ^ 44, (813912622697/1208925819614629174706176 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-71381936274), (-72101849592), (-732328499),
    9170388599, 8226129196], 2 ^ 44, (1627842849041/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-65098063458), (-65769388373), (-666756979),
    8179161156, 7317740190], 2 ^ 44, (1628111432289/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-59246897997), (-59871404260), (-605818319),
    7275795089, 6491538824], 2 ^ 44, (1628176437123/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-53811484211), (-54391086976), (-549314954),
    6454176107, 5741628975], 2 ^ 44, (1628244579271/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-48773781187), (-49310498896), (-497040512),
    5708438251, 5062377811], 2 ^ 44, (1628531712839/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-44115012268), (-44610930561), (-448783214),
    5032977694, 4448424919], 2 ^ 44, (1628669324551/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-39815963400), (-40273204384), (-404328754),
    4422461790, 3894687363], 2 ^ 44, (1628841378799/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-35857236065), (-36277932350), (-363462736),
    3871834077, 3396361300], 2 ^ 44, (1628929268631/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-32219459911), (-32605732856), (-325972695),
    3376315859, 2948920704], 2 ^ 44, (1629183755175/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-28883469835), (-29237411508), (-291649772),
    2931404915, 2548113700], 2 ^ 44, (1629299008335/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-25830451722), (-26154110139), (-260290077),
    2532871833, 2189956932], 2 ^ 44, (1629395841247/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-23042060678), (-23337427900), (-231695773),
    2176754386, 1870728347], 2 ^ 44, (1629598663567/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-20500515248), (-20769517982), (-205675930),
    1859350347, 1586958728], 2 ^ 44, (1629783067175/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-18188670686), (-18433163060), (-182047168),
    1577209043, 1335422254], 2 ^ 44, (1629988946631/2417851639229258349412352 : ℚ)⟩,
  ⟨(29/5000000000 : ℚ), [(-16090074087), (-16311832307), (-160634124),
    1327121964, 1113126355], 2 ^ 44, (1630155750295/2417851639229258349412352 : ℚ)⟩]

/-- The enclosure of the free response of the differential mode at `t_ACQ` from half a volt on
each sampling capacitor (a unit differential deviation). -/
def settleCert : FreeResponseCert where
  decay := dmDecay
  order := 30
  g := (642248949/16384 : ℚ)
  steps := settleStepsZ.map FreeStepZ.toFreeStep

/-- The initial state of the enclosure: a unit differential deviation of the sampling
capacitors. -/
def wDiff : List ℚ := [0, 0, 0, 1 / 2, 0]

private def freeStepsOkZ (n : ℕ) (z : StepBandCert.IntData) (order : ℕ) :
    List ℤ → ℕ → ℚ → List FreeStepZ → Bool
  | _, _, _, [] => true
  | cq, D, r, s :: ss =>
    decide (0 ≤ s.h) && decide (r ≤ s.r) && decide (0 < D) && decide (0 < s.D) &&
      tayOkZ n z.A z.a z.P z.p order s.h cq D s.c s.D (s.r - r) &&
      freeStepsOkZ n z order s.c s.D s.r ss

private def freeStepsTakeOkZ (n : ℕ) (z : StepBandCert.IntData) (order : ℕ) :
    ℕ → List ℤ → ℕ → ℚ → List FreeStepZ → Bool
  | 0, _, _, _, _ => true
  | _ + 1, _, _, _, [] => true
  | k + 1, cq, D, r, s :: ss =>
    decide (0 ≤ s.h) && decide (r ≤ s.r) && decide (0 < D) && decide (0 < s.D) &&
      tayOkZ n z.A z.a z.P z.p order s.h cq D s.c s.D (s.r - r) &&
      freeStepsTakeOkZ n z order k s.c s.D s.r ss

private def endC : ℕ → List ℤ → List FreeStepZ → List ℤ
  | 0, cq, _ => cq
  | _ + 1, cq, [] => cq
  | k + 1, _, s :: ss => endC k s.c ss

private def endD : ℕ → ℕ → List FreeStepZ → ℕ
  | 0, D, _ => D
  | _ + 1, D, [] => D
  | k + 1, _, s :: ss => endD k s.D ss

private def endR : ℕ → ℚ → List FreeStepZ → ℚ
  | 0, r, _ => r
  | _ + 1, r, [] => r
  | k + 1, _, s :: ss => endR k s.r ss

private theorem freeStepsOkZ_of_take {n : ℕ} {z : StepBandCert.IntData} {order : ℕ} :
    ∀ (k : ℕ) (cq : List ℤ) (D : ℕ) (r : ℚ) (ss : List FreeStepZ),
      freeStepsTakeOkZ n z order k cq D r ss = true →
      freeStepsOkZ n z order (endC k cq ss) (endD k D ss) (endR k r ss) (ss.drop k) = true →
      freeStepsOkZ n z order cq D r ss = true
  | 0, _, _, _, _, _, hr => hr
  | _ + 1, _, _, _, [], _, _ => rfl
  | k + 1, cq, D, r, s :: ss, h, hr => by
    simp only [freeStepsTakeOkZ, Bool.and_eq_true] at h
    simp only [freeStepsOkZ, Bool.and_eq_true]
    exact ⟨h.1, freeStepsOkZ_of_take k s.c s.D s.r ss h.2 hr⟩

private theorem stepsOk_of_freeStepsOkZ {n : ℕ} {G : RatLTI n 1 1} {P : List (List ℚ)}
    {z : StepBandCert.IntData} {order : ℕ} (hz : z.scales G P = true) :
    ∀ (cq : List ℤ) (D : ℕ) (r : ℚ) (ss : List FreeStepZ),
      freeStepsOkZ n z order cq D r ss = true →
      FreeResponseCert.stepsOk n G.A P order (ratOfZ D cq) r
        (ss.map FreeStepZ.toFreeStep) = true
  | _, _, _, [], _ => rfl
  | cq, D, r, s :: ss, h => by
    obtain ⟨ha, hp, hA, hP⟩ := StepBandCert.IntData.scales_spec hz
    simp only [freeStepsOkZ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hh, hr⟩, hD⟩, hD'⟩, ht⟩, hss⟩ := h
    simp only [List.map_cons, FreeResponseCert.stepsOk, FreeStepZ.toFreeStep,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hh, hr⟩, ?_⟩, stepsOk_of_freeStepsOkZ hz _ _ _ _ hss⟩
    rw [hA, hP]
    exact tayOkZ_sound ha hp hD hD' ht

private theorem settle_head :
    settleCert.decay.check Gd = true ∧ 0 ≤ settleCert.g ∧
      settleCert.decay.γ ≤ settleCert.g ^ 2 ∧ settleZ.scales Gd dmDecay.P = true := by
  decide +kernel

private theorem settle_steps0 :
    freeStepsTakeOkZ 5 settleZ 30 5 [0, 0, 0, 1, 0] 2 0 settleStepsZ = true := by
  decide +kernel

private theorem settle_steps1 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 5 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 5 2 settleStepsZ) (endR 5 0 settleStepsZ) (settleStepsZ.drop 5) = true := by
  decide +kernel

private theorem settle_steps2 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 10 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 10 2 settleStepsZ) (endR 10 0 settleStepsZ) (settleStepsZ.drop 10) = true := by
  decide +kernel

private theorem settle_steps3 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 15 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 15 2 settleStepsZ) (endR 15 0 settleStepsZ) (settleStepsZ.drop 15) = true := by
  decide +kernel

private theorem settle_steps4 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 20 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 20 2 settleStepsZ) (endR 20 0 settleStepsZ) (settleStepsZ.drop 20) = true := by
  decide +kernel

private theorem settle_steps5 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 25 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 25 2 settleStepsZ) (endR 25 0 settleStepsZ) (settleStepsZ.drop 25) = true := by
  decide +kernel

private theorem settle_steps6 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 30 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 30 2 settleStepsZ) (endR 30 0 settleStepsZ) (settleStepsZ.drop 30) = true := by
  decide +kernel

private theorem settle_steps7 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 35 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 35 2 settleStepsZ) (endR 35 0 settleStepsZ) (settleStepsZ.drop 35) = true := by
  decide +kernel

private theorem settle_steps8 :
    freeStepsTakeOkZ 5 settleZ 30 5 (endC 40 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 40 2 settleStepsZ) (endR 40 0 settleStepsZ) (settleStepsZ.drop 40) = true := by
  decide +kernel

private theorem settle_steps9 :
    freeStepsOkZ 5 settleZ 30 (endC 45 [0, 0, 0, 1, 0] settleStepsZ)
      (endD 45 2 settleStepsZ) (endR 45 0 settleStepsZ) (settleStepsZ.drop 45) = true := by
  decide +kernel

/-- **The enclosure is accepted.** -/
theorem settleCert_check : settleCert.check Gd wDiff = true := by
  obtain ⟨hd, hg, hγ, hz⟩ := settle_head
  simp only [FreeResponseCert.check, hd, hg, hγ, decide_true, Bool.true_and]
  have hw : wDiff = ratOfZ 2 [0, 0, 0, 1, 0] := by norm_num [wDiff, ratOfZ]
  rw [hw]
  refine stepsOk_of_freeStepsOkZ hz [0, 0, 0, 1, 0] 2 0 settleStepsZ ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps0 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps1 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps2 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps3 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps4 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps5 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps6 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps7 ?_
  refine freeStepsOkZ_of_take 5 _ _ _ _ settle_steps8 ?_
  exact settle_steps9

/-- The steps add up to `t_ACQ`, and the enclosure lies in `[1.5084, 1.5091] · 10⁻⁴`. -/
theorem settleCert_bounds : settleCert.time = tAcq ∧
    15084 / 10 ^ 8 ≤ settleCert.mid Gd wDiff 0 - settleCert.width ∧
    settleCert.mid Gd wDiff 0 + settleCert.width ≤ 15091 / 10 ^ 8 := by decide +kernel

/-- **The kickback gain**: the differential voltage on the sampling capacitors at `t_ACQ` in the
free response from a unit differential deviation of their voltages. -/
noncomputable def kickGain : ℝ :=
  (Gd.toSystem.C *ᵥ (exp ((tAcq : ℝ) • Gd.toSystem.A) *ᵥ realOfList 5 wDiff)) 0

/-- **The certified kickback gain**, `κ ∈ [1.5084, 1.5091] · 10⁻⁴`. -/
theorem kickGain_mem : kickGain ∈ Icc (15084 / 10 ^ 8 : ℝ) (15091 / 10 ^ 8) := by
  obtain ⟨ht, hlo, hhi⟩ := settleCert_bounds
  have h := settleCert.mem_Icc (o := 0) settleCert_check
  rw [ht] at h
  have hlo : ((15084 / 10 ^ 8 : ℚ) : ℝ) ≤
      ((settleCert.mid Gd wDiff 0 - settleCert.width : ℚ) : ℝ) := by exact_mod_cast hlo
  have hhi : ((settleCert.mid Gd wDiff 0 + settleCert.width : ℚ) : ℝ) ≤
      ((15091 / 10 ^ 8 : ℚ) : ℝ) := by exact_mod_cast hhi
  push_cast at hlo hhi h
  exact ⟨hlo.trans h.1, h.2.trans hhi⟩

/-! ### The mode decomposition of the acquisition phase -/

/-- The input matrix of the checked realization of `acqText`. -/
def acqB : List (List ℚ) := [[100000000000 / 703, 0], [0, 0], [0, 100000000000 / 703], [0, 0],
  [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]

/-- The differential-mode basis: leg A minus leg B, in the state order of the realization
(`ap`, `aq`, `bp`, `bq`, `i(LOA)`, `i(LOB)`, `ainn`, `shp`, `shn`, `ainp`). -/
def VdRows : List (List ℚ) := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, 0, 0, 0, 0],
  [0, -1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, -1, 0, 0], [0, 0, 0, 0, -1], [0, 0, 0, 1, 0],
  [0, 0, 0, -1, 0], [0, 0, 0, 0, 1]]

/-- The common-mode basis: leg A plus leg B. -/
def VcRows : List (List ℚ) := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

/-- The state matrix of the common mode. -/
def AcRows : List (List ℚ) := [[-50000000000 / 496507107, 0, -2200000000000 / 703, 0,
  -100000000000 / 703], [1000000000000 / 637, -1000000000000 / 637, 0, 0, 0],
  [0, 1000000000 / 207, -113000000000 / 207, 0, -1000000000 / 207],
  [0, 0, 0, -6250000000 / 33, 6250000000 / 33], [0, 0, 250000000000, 7812500000 / 3,
  -7812500000 / 3]]

/-- **The two modes are invariant**, exactly: `A Vd = Vd Ad` and `A Vc = Vc Ac`. -/
theorem modes_rows : rowsMul 10 10 5 acqCert.dec.A VdRows = rowsMul 10 5 5 VdRows Gd.A ∧
    rowsMul 10 10 5 acqCert.dec.A VcRows = rowsMul 10 5 5 VcRows AcRows := by decide +kernel

/-- The state matrix of the acquisition phase over `ℝ`. -/
noncomputable abbrev acqA : Matrix (Fin 10) (Fin 10) ℝ := realOfRows 10 10 acqCert.dec.A

theorem acqA_mul_Vd : acqA * realOfRows 10 5 VdRows = realOfRows 10 5 VdRows * Gd.toSystem.A := by
  rw [realOfRows_mul, modes_rows.1, ← realOfRows_mul]
  rfl

theorem acqA_mul_Vc :
    acqA * realOfRows 10 5 VcRows = realOfRows 10 5 VcRows * realOfRows 5 5 AcRows := by
  rw [realOfRows_mul, modes_rows.2, ← realOfRows_mul]

/-- The differential output of the differential-mode basis. -/
theorem Vd_mulVec_sub (y : Fin 5 → ℝ) :
    (realOfRows 10 5 VdRows *ᵥ y) 7 - (realOfRows 10 5 VdRows *ᵥ y) 8 = 2 * y 3 := by
  simp [mulVec, dotProduct, Fin.sum_univ_five, realOfRows, ofLists_apply, ofList_apply, VdRows]
  ring

/-- The common mode has no differential output. -/
theorem Vc_mulVec_sub (y : Fin 5 → ℝ) :
    (realOfRows 10 5 VcRows *ᵥ y) 7 - (realOfRows 10 5 VcRows *ᵥ y) 8 = 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_five, realOfRows, ofLists_apply, ofList_apply, VcRows]

/-- **The differential output of the free response** of the acquisition phase from a deviation
`dP`, `dN` of the sampling capacitors is `(dP - dN) κ`: the common mode drops out exactly. -/
theorem free_sub (dP dN : ℝ) :
    (exp ((tAcq : ℝ) • acqA) *ᵥ (realOfRows 10 5 VdRows *ᵥ ![0, 0, 0, (dP - dN) / 2, 0] +
        realOfRows 10 5 VcRows *ᵥ ![0, 0, 0, (dP + dN) / 2, 0])) 7 -
      (exp ((tAcq : ℝ) • acqA) *ᵥ (realOfRows 10 5 VdRows *ᵥ ![0, 0, 0, (dP - dN) / 2, 0] +
        realOfRows 10 5 VcRows *ᵥ ![0, 0, 0, (dP + dN) / 2, 0])) 8 = (dP - dN) * kickGain := by
  rw [mulVec_add, exp_smul_mulVec_mulVec_of_mul_eq acqA_mul_Vd,
    exp_smul_mulVec_mulVec_of_mul_eq acqA_mul_Vc, Pi.add_apply, Pi.add_apply,
    show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring,
    Vd_mulVec_sub, Vc_mulVec_sub, add_zero]
  have hw : (![0, 0, 0, (dP - dN) / 2, 0] : Fin 5 → ℝ) = (dP - dN) • realOfList 5 wDiff := by
    funext j
    fin_cases j <;> simp [realOfList, ofList_apply, wDiff]
    ring
  rw [hw, mulVec_smul, kickGain]
  simp [mulVec, dotProduct, Fin.sum_univ_five, RatLTI.toSystem, Gd, ofLists_apply, ofList_apply]
  ring

/-! ### The circuit -/

/-- The input during the acquisition: the non-inverting inputs at `vcm ± v / 2`. -/
noncomputable def acqInput (s : AcqStart) : ℝ → Fin acqParsed.netlist.inputs → ℝ :=
  fun _ => ![s.vcm + s.v / 2, s.vcm - s.v / 2]

/-- **The declared start of the acquisition phase.** The driver and the ADC inputs are at their
equilibrium with the input: the nodes `ap`, `aq`, `ainp` of leg A at `κ0 (vcm + v / 2)`, the nodes
`bp`, `bq`, `ainn` of leg B at `κ0 (vcm - v / 2)`, no current in `LOA` and `LOB`; the sampling
capacitors hold `shP` and `shN`. Only the state of the circuit is constrained; the other
potentials and currents follow from it. -/
def StartsAt (s : AcqStart) (φ : ℝ → Fin acqParsed.netlist.nodes → ℝ)
    (i : ℝ → Fin acqParsed.netlist.branches.length → ℝ) : Prop :=
  φ 0 2 = κ0 * (s.vcm + s.v / 2) ∧ φ 0 4 = κ0 * (s.vcm + s.v / 2) ∧
    φ 0 7 = κ0 * (s.vcm + s.v / 2) ∧ φ 0 8 = κ0 * (s.vcm - s.v / 2) ∧
    φ 0 10 = κ0 * (s.vcm - s.v / 2) ∧ φ 0 13 = κ0 * (s.vcm - s.v / 2) ∧ i 0 10 = 0 ∧
    i 0 20 = 0 ∧ φ 0 14 = s.shP ∧ φ 0 15 = s.shN

/-- The state coordinates of the realization: `ap`, `aq`, `bp`, `bq`, `i(LOA)`, `i(LOB)`, `ainn`,
`shp`, `shn`, `ainp`, among all node potentials and branch currents. -/
def sel : Fin 10 → Fin 45 := ![2, 4, 8, 10, 26, 36, 13, 14, 15, 7]

private theorem Ui_all : (List.finRange 10).all (fun j => (List.finRange 45).all fun l =>
    ofSparse 10 45 acqCert.dec.Uᵢ j l == if l = sel j then 1 else 0) = true := by decide +kernel

theorem Ui_eq (j : Fin 10) (l : Fin 45) :
    ofSparse 10 45 acqCert.dec.Uᵢ j l = if l = sel j then 1 else 0 := by
  have := Ui_all
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at this
  exact this j l

private theorem z₀_zero : sumIsZero 45 acqCert.z₀ [] = true := by decide +kernel

theorem z₀_eq (l : Fin 45) : ofList 45 acqCert.z₀ l = 0 := by
  have := sumIsZero_iff.1 z₀_zero l l.is_lt
  simpa [ofList_apply] using this

theorem B_eq : ofSparse 10 2 acqCert.real.B = ofLists 10 2 acqB := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

/-- The state of the realization is read off the potentials and currents. -/
theorem state_apply (v : Fin 45 → ℝ) (j : Fin 10) :
    (realOfSparse 10 45 acqCert.dec.Uᵢ *ᵥ (v - realOfList 45 acqCert.z₀)) j = v (sel j) := by
  simp only [mulVec, dotProduct, realOfSparse, map_apply, Ui_eq, Pi.sub_apply, realOfList,
    z₀_eq, Rat.cast_zero, sub_zero, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The equilibrium state of the realization for a unit input on leg A. -/
def xa : List ℚ := [κ0, κ0, 0, 0, 0, 0, 0, κ0, 0, κ0]

/-- The equilibrium state of the realization for a unit input on leg B. -/
def xb : List ℚ := [0, 0, κ0, κ0, 0, 0, κ0, 0, κ0, 0]

theorem equilibrium_rows :
    sumIsZero 10 (rowsMulVec 10 10 acqCert.dec.A xa) (rowsMulVec 10 2 acqB [1, 0]) = true ∧
      sumIsZero 10 (rowsMulVec 10 10 acqCert.dec.A xb) (rowsMulVec 10 2 acqB [0, 1]) = true := by
  decide +kernel

private theorem real_add_eq_zero {a b : List ℚ} (h : sumIsZero 10 a b = true) :
    realOfList 10 a + realOfList 10 b = 0 := by
  funext j
  have := sumIsZero_iff.1 h j j.is_lt
  simp only [Pi.add_apply, Pi.zero_apply, realOfList, ofList_apply]
  exact_mod_cast this

/-- The equilibrium of the acquisition phase for the input `acqInput s`. -/
theorem acq_equilibrium (s : AcqStart) :
    acqA *ᵥ ![κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm - s.v / 2),
        κ0 * (s.vcm - s.v / 2), 0, 0, κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm + s.v / 2),
        κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm + s.v / 2)] +
      realOfRows 10 2 acqB *ᵥ ![s.vcm + s.v / 2, s.vcm - s.v / 2] = 0 := by
  have hx : (![κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm - s.v / 2),
        κ0 * (s.vcm - s.v / 2), 0, 0, κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm + s.v / 2),
        κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm + s.v / 2)] : Fin 10 → ℝ) =
      (s.vcm + s.v / 2) • realOfList 10 xa + (s.vcm - s.v / 2) • realOfList 10 xb := by
    funext j; fin_cases j <;> simp [realOfList, ofList_apply, xa, xb] <;> ring
  have hu : (![s.vcm + s.v / 2, s.vcm - s.v / 2] : Fin 2 → ℝ) =
      (s.vcm + s.v / 2) • realOfList 2 [1, 0] + (s.vcm - s.v / 2) • realOfList 2 [0, 1] := by
    funext j; fin_cases j <;> simp [realOfList, ofList_apply]
  have ha := real_add_eq_zero equilibrium_rows.1
  have hb := real_add_eq_zero equilibrium_rows.2
  rw [← realOfRows_mulVec, ← realOfRows_mulVec] at ha hb
  rw [hx, hu, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
    show ∀ (a b : ℝ) (p q r t : Fin 10 → ℝ), a • p + b • q + (a • r + b • t) =
      a • (p + r) + b • (q + t) from fun _ _ _ _ _ _ => by
        simp only [smul_add]; abel, ha, hb]
  simp

/-- The state of the realization along a trajectory: the potentials and currents listed by
`sel`. -/
noncomputable def acqState (φ : ℝ → Fin acqParsed.netlist.nodes → ℝ)
    (i : ℝ → Fin acqParsed.netlist.branches.length → ℝ) (t : ℝ) : Fin 10 → ℝ :=
  realOfSparse 10 45 acqCert.dec.Uᵢ *ᵥ (Fin.append (φ t) (i t) - realOfList 45 acqCert.z₀)

theorem acqState_eq (φ : ℝ → Fin acqParsed.netlist.nodes → ℝ)
    (i : ℝ → Fin acqParsed.netlist.branches.length → ℝ) (t : ℝ) :
    acqState φ i t =
      ![φ t 2, φ t 4, φ t 8, φ t 10, i t 10, i t 20, φ t 13, φ t 14, φ t 15, φ t 7] := by
  funext j
  rw [acqState, state_apply]
  fin_cases j <;> rfl

/-- The real system of the acquisition phase: the state and input matrices of the checked
realization of `acqText` (its outputs are not used). -/
noncomputable def acqSys : LTISystem (Fin 10) (Fin 2) (Fin 1) :=
  ⟨acqA, realOfRows 10 2 acqB, 0, 0⟩

/-- **The state of every circuit trajectory solves the realization.** -/
theorem acqState_isSolutionOn {s : AcqStart} {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
    {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ}
    (h : acqParsed.netlist.IsTrajectoryOn (acqInput s) φ i (Ici 0)) :
    acqSys.IsSolutionOn (fun _ => ![s.vcm + s.v / 2, s.vcm - s.v / 2]) (acqState φ i)
      (Ici 0) := by
  have hck : acqCert.check acqParsed.netlist = true := by
    have h0 := acqText_check
    unfold checkText at h0
    rw [acqText_parse] at h0
    exact h0
  unfold NetlistCert.check at hck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨hc, hd⟩, he⟩, hz⟩, -⟩ := hck
  have hsol := ((Netlist.isTrajectoryOn_iff_sparseRealization hc hd he hz acqParsed.probes
    (uniqueDiffOn_Ici 0)).1 h).2
  have hB : (acqParsed.netlist.sparseRealization acqCert.dec acqCert.real acqParsed.probes).B =
      realOfRows 10 2 acqB := congrArg (Matrix.map · _) B_eq
  intro t ht
  have := hsol t ht
  rw [hB] at this
  exact this

/-- **The acquisition phase from a declared start.** For every trajectory on `[0, ∞)` of the
circuit described by `acqText`, driven by `acqInput s` and starting at `StartsAt s`, the
differential voltage on the sampling capacitors at `t_ACQ` differs from the input `v` by the DC
gain error `-v / 1412539` and the settling error `κ (shP - shN - κ0 v)`. -/
theorem sample_sub_eq {s : AcqStart} {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
    {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ}
    (h : acqParsed.netlist.IsTrajectoryOn (acqInput s) φ i (Ici 0)) (h₀ : StartsAt s φ i) :
    φ tAcq 14 - φ tAcq 15 - s.v =
      -s.v / 1412539 + kickGain * (s.shP - s.shN - κ0 * s.v) := by
  have hS := acqState_isSolutionOn h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h₀
  set dP := s.shP - κ0 * (s.vcm + s.v / 2)
  set dN := s.shN - κ0 * (s.vcm - s.v / 2)
  have hX0 : acqState φ i 0 - ![κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm + s.v / 2),
        κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm - s.v / 2), 0, 0, κ0 * (s.vcm - s.v / 2),
        κ0 * (s.vcm + s.v / 2), κ0 * (s.vcm - s.v / 2), κ0 * (s.vcm + s.v / 2)] =
      realOfRows 10 5 VdRows *ᵥ ![0, 0, 0, (dP - dN) / 2, 0] +
        realOfRows 10 5 VcRows *ᵥ ![0, 0, 0, (dP + dN) / 2, 0] := by
    rw [acqState_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    funext j
    fin_cases j <;>
      simp [mulVec, dotProduct, Fin.sum_univ_five, realOfRows, ofLists_apply, ofList_apply,
        VdRows, VcRows, dP, dN] <;> ring
  have e := Cslib.ForMathlib.LTISystem.IsSolutionOn.eq_add_exp_smul_mulVec (acq_equilibrium s) hS
    (t := tAcq) (by norm_num [tAcq])
  rw [hX0] at e
  have hf := free_sub dP dN
  have e7 := congrFun e 7
  have e8 := congrFun e 8
  rw [acqState_eq] at e7 e8
  simp only [Pi.add_apply] at e7 e8
  change φ tAcq 14 = _ at e7
  change φ tAcq 15 = _ at e8
  have hf' : (exp ((tAcq : ℝ) • acqSys.A) *ᵥ
        (realOfRows 10 5 VdRows *ᵥ ![0, 0, 0, (dP - dN) / 2, 0] +
          realOfRows 10 5 VcRows *ᵥ ![0, 0, 0, (dP + dN) / 2, 0])) 7 -
      (exp ((tAcq : ℝ) • acqSys.A) *ᵥ
        (realOfRows 10 5 VdRows *ᵥ ![0, 0, 0, (dP - dN) / 2, 0] +
          realOfRows 10 5 VcRows *ᵥ ![0, 0, 0, (dP + dN) / 2, 0])) 8 = (dP - dN) * kickGain := hf
  rw [e7, e8]
  simp only [Matrix.cons_val]
  simp only [dP, dN, κ0] at hf' ⊢
  push_cast at hf' ⊢
  linear_combination hf'

/-! ### Full reset -/

/-- **Full reset: certified ½ LSB for `|v| ≤ 0.113 V`.** -/
theorem fullReset_settles {s : AcqStart} (hs : s ∈ fullReset) (hv : |s.v| ≤ 113 / 1000)
    {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
    {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ}
    (h : acqParsed.netlist.IsTrajectoryOn (acqInput s) φ i (Ici 0)) (h₀ : StartsAt s φ i) :
    |φ tAcq 14 - φ tAcq 15 - s.v| ≤ 172 / 10 ^ 7 := by
  obtain ⟨hP, hN⟩ := hs
  obtain ⟨klo, khi⟩ := kickGain_mem
  rw [sample_sub_eq h h₀, hP, hN,
    show -s.v / 1412539 + kickGain * (0 - 0 - (κ0 : ℝ) * s.v) =
      -(s.v * (1 / 1412539 + κ0 * kickGain)) by ring, abs_neg, abs_mul]
  have hk : 0 ≤ 1 / 1412539 + (κ0 : ℝ) * kickGain := by
    norm_num [κ0]; nlinarith
  rw [abs_of_nonneg hk]
  calc |s.v| * (1 / 1412539 + κ0 * kickGain) ≤ 113 / 1000 * (1 / 1412539 + κ0 * (15091 / 10 ^ 8)) :=
        mul_le_mul hv (by norm_num [κ0]; linarith) hk (by norm_num)
    _ ≤ 172 / 10 ^ 7 := by norm_num [κ0]

/-- **Full reset: ½ LSB fails for every `|v| ≥ 0.114 V`.** -/
theorem fullReset_fails {s : AcqStart} (hs : s ∈ fullReset) (hv : 114 / 1000 ≤ |s.v|)
    {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
    {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ}
    (h : acqParsed.netlist.IsTrajectoryOn (acqInput s) φ i (Ici 0)) (h₀ : StartsAt s φ i) :
    172 / 10 ^ 7 < |φ tAcq 14 - φ tAcq 15 - s.v| := by
  obtain ⟨hP, hN⟩ := hs
  obtain ⟨klo, khi⟩ := kickGain_mem
  rw [sample_sub_eq h h₀, hP, hN,
    show -s.v / 1412539 + kickGain * (0 - 0 - (κ0 : ℝ) * s.v) =
      -(s.v * (1 / 1412539 + κ0 * kickGain)) by ring, abs_neg, abs_mul]
  have hk : 1 / 1412539 + (κ0 : ℝ) * (15084 / 10 ^ 8) ≤ 1 / 1412539 + κ0 * kickGain := by
    norm_num [κ0]; linarith
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num [κ0]) hk)]
  calc (172 / 10 ^ 7 : ℝ) < 114 / 1000 * (1 / 1412539 + κ0 * (15084 / 10 ^ 8)) := by
        norm_num [κ0]
    _ ≤ |s.v| * (1 / 1412539 + κ0 * kickGain) :=
        mul_le_mul hv hk (by norm_num [κ0]) (abs_nonneg _)

/-- The start of the negative client: inputs at `2.25 V ± 1 V`, previously at `2.25 V`, both
sampling capacitors empty. -/
noncomputable def step2Start : AcqStart := ⟨9 / 4, 2, 0, 0, 0⟩

/-- **The negative client** (#9375, milestone 3): the start `step2Start` lies in the full-reset
set with an input step of `2 V`, and for every trajectory from it the error at `t_ACQ` lies in
`[-303.4, -303] µV`, wholly outside `±17.2 µV`. -/
theorem fullReset_step2_fails : step2Start ∈ fullReset ∧ step2Start ∈ stepWithin 2 ∧
    ∀ {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
      {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ},
      acqParsed.netlist.IsTrajectoryOn (acqInput step2Start) φ i (Ici 0) →
      StartsAt step2Start φ i →
      φ tAcq 14 - φ tAcq 15 - step2Start.v ∈ Icc (-3034 / 10 ^ 7 : ℝ) (-303 / 10 ^ 6) := by
  refine ⟨⟨rfl, rfl⟩, by norm_num [stepWithin, step2Start], fun h h₀ => ?_⟩
  obtain ⟨klo, khi⟩ := kickGain_mem
  rw [sample_sub_eq h h₀]
  simp only [step2Start, κ0]
  push_cast
  constructor <;> nlinarith

/-! ### Partial reset -/

/-- **Partial reset: certified ½ LSB for small inputs and steps.** If the legs were in `[0, L]`
at the previous sample, `|v| ≤ L`, the input moved by at most `ΔV`, and `L / 10 + ΔV ≤ 0.1 V`
(for instance `L = 1 V` without a step, or `L = 0.5 V` with `ΔV = 50 mV`), the error at `t_ACQ`
is at most ½ LSB. -/
theorem partialReset_settles {s : AcqStart} {L ΔV : ℝ} (hs : s ∈ partialReset)
    (hstep : s ∈ stepWithin ΔV) (hp₀ : 0 ≤ s.vcm + s.vPrev / 2) (hp : s.vcm + s.vPrev / 2 ≤ L)
    (hq₀ : 0 ≤ s.vcm - s.vPrev / 2) (hq : s.vcm - s.vPrev / 2 ≤ L) (hv : |s.v| ≤ L)
    (hL : L / 10 + ΔV ≤ 1 / 10)
    {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
    {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ}
    (h : acqParsed.netlist.IsTrajectoryOn (acqInput s) φ i (Ici 0)) (h₀ : StartsAt s φ i) :
    |φ tAcq 14 - φ tAcq 15 - s.v| ≤ 172 / 10 ^ 7 := by
  obtain ⟨rP, ⟨hrP₁, hrP₂⟩, rN, ⟨hrN₁, hrN₂⟩, hP, hN⟩ := hs
  have hΔ : |s.v - s.vPrev| ≤ ΔV := hstep
  obtain ⟨klo, khi⟩ := kickGain_mem
  rw [sample_sub_eq h h₀, hP, hN]
  set p := s.vcm + s.vPrev / 2
  set q := s.vcm - s.vPrev / 2
  have hpq : p - q = s.vPrev := by simp only [p, q]; ring
  -- the deviation of the sampling capacitors
  have a₁ : 0 ≤ (1 - rP) * p := mul_nonneg (by linarith) hp₀
  have a₂ : (1 - rP) * p ≤ 1 / 10 * L := mul_le_mul (by linarith) hp (by linarith) (by norm_num)
  have b₁ : 0 ≤ (1 - rN) * q := mul_nonneg (by linarith) hq₀
  have b₂ : (1 - rN) * q ≤ 1 / 10 * L := mul_le_mul (by linarith) hq (by linarith) (by norm_num)
  have hX : |rP * p - rN * q - (κ0 : ℝ) * s.v| ≤ L / 10 + ΔV + |s.v| / 1412539 := by
    have e : rP * p - rN * q - (κ0 : ℝ) * s.v =
        (1 - rN) * q - (1 - rP) * p - (s.v - s.vPrev) + s.v / 1412539 := by
      rw [← hpq]; norm_num [κ0]; ring
    rw [e]
    have := abs_le.1 hΔ
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg s.v, neg_abs_le s.v, le_abs_self s.v]
  have hL1 : L ≤ 1 := by have := abs_nonneg s.v; have : 0 ≤ ΔV := (abs_nonneg _).trans hΔ; linarith
  calc |-s.v / 1412539 + kickGain * (rP * p - rN * q - κ0 * s.v)|
      ≤ |s.v| / 1412539 + kickGain * |rP * p - rN * q - κ0 * s.v| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < kickGain), neg_div, abs_neg, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 1412539)]
    _ ≤ |s.v| / 1412539 + 15091 / 10 ^ 8 * (L / 10 + ΔV + |s.v| / 1412539) := by
        gcongr
    _ ≤ 172 / 10 ^ 7 := by nlinarith [abs_nonneg s.v]

/-- The issue's test point for the partial reset: inputs at `2.25 V ± 1 V`, unchanged since the
previous sample, each sampling capacitor reset by charge sharing with `Cres = 5.5 pF` to `10/11`
of its leg voltage (`chargeShare_mem_partialReset`). -/
noncomputable def partial2Start : AcqStart := ⟨9 / 4, 2, 2, 65 / 22, 25 / 22⟩

/-- **The partial reset fails at 2 V**: `partial2Start` lies in the partial-reset set with no
input step, and for every trajectory from it the error at `t_ACQ` lies in `[-28.9, -28.8] µV`,
outside `±17.2 µV`. -/
theorem partialReset_2V_fails : partial2Start ∈ partialReset ∧ partial2Start ∈ stepWithin 0 ∧
    ∀ {φ : ℝ → Fin acqParsed.netlist.nodes → ℝ}
      {i : ℝ → Fin acqParsed.netlist.branches.length → ℝ},
      acqParsed.netlist.IsTrajectoryOn (acqInput partial2Start) φ i (Ici 0) →
      StartsAt partial2Start φ i →
      φ tAcq 14 - φ tAcq 15 - partial2Start.v ∈ Icc (-289 / 10 ^ 7 : ℝ) (-288 / 10 ^ 7) := by
  refine ⟨⟨10 / 11, by norm_num, 10 / 11, by norm_num, by norm_num [partial2Start],
    by norm_num [partial2Start]⟩, by norm_num [stepWithin, partial2Start], fun h h₀ => ?_⟩
  obtain ⟨klo, khi⟩ := kickGain_mem
  rw [sample_sub_eq h h₀]
  simp only [partial2Start, κ0]
  push_cast
  constructor <;> nlinarith

/-! ### Rejections -/

/-- A step set that does not reach `t_ACQ` is not mistaken for it. -/
example : ({ settleCert with steps := settleCert.steps.dropLast } : FreeResponseCert).time ≠
    tAcq := by decide +kernel

/-- A corrupted center: the enclosure is not accepted. -/
example : ({ settleCert with
    steps := settleCert.steps.set 0 ⟨tAcq / 50, [0, 0, 0, 0, 0], 1 / 10 ^ 12⟩ } :
      FreeResponseCert).check Gd wDiff = false := by
  decide +kernel

/-- Another model, with one entry of the last row of `Gd.A` perturbed: the enclosure is not
accepted. -/
example : settleCert.check ({ Gd with A := Gd.A.set 4 [0, 0, 250000000000 / 1101,
    7812500000 / 3303, -7812500001 / 3303] } : RatLTI 5 1 1) wDiff = false := by decide +kernel

end CslibFrontierTests.TIPD113Settling
