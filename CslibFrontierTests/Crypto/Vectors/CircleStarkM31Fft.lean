/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.CircleSTARK.CircleFFT

/-!
# Kernel-verified Circle STARKs Mersenne-31 (`M31`) Circle FFT test vectors

Pure-kernel (`decide` / `decide +kernel`, default heartbeats) test vector suite exercising the
canonical Mersenne-31 (`M31 = ZMod (2^31 - 1)`) Circle STARK definitions directly with zero local
redefinitions:

1. **Mersenne-31 subgroup generators:** exact `(x, y)` coordinates of `m31SubgroupGen n` for
   `n = 2, 3, 4, 5` (orders `4, 8, 16, 32`).
2. **Standard twin-coset domains & halving tower:** exact `pointPos`, `pointNeg`, `xCoord`, and
   `yCoord` tables on `m31StandardCoset 1` (size `4`), `m31StandardCoset 2` (size `8`), and
   `m31StandardCoset 3` (size `16`), plus the `TwinCoset.halve` squaring-map twiddle progression
   and kernel-evaluated `cosetX = 0`.
3. **Executable `circleFFT`, `circleIFFT`, `circleFFTX`, `circleIFFTX` over `M31`:** exact forward
   and inverse outputs on sizes `4`, `8`, and `16`, including large `M31` residues near `2^31 - 1`
   exercising modular wrap-around.
4. **Direct `CirclePoly.eval` & ring checks:** direct `CirclePoly.eval` expansion checks on
   `fftCirclePoly` (sizes `4` and `8`) and component-level `CirclePoly` addition, multiplication,
   scalar multiplication, conjugation (`CirclePoly.conj`), and norm (`CirclePoly.normPoly`)
   evaluations on `M31`.
5. **Sensitivity witness:** single-coefficient perturbation (`c[3] → c[3] + 1`) changing the
   size-`8` `circleFFT` evaluation vector at every domain point, with exact `circleIFFT` recovery.

## Relationship to existing tests on `main`

This suite complements `CslibFrontierTests.Crypto.CircleSTARK` (which tests `ZMod 7`, `ZMod 31`,
and the constant-`1` polynomial `![1, 0, 0, 0, 0, 0, 0, 0]` on `m31StandardCoset 2`) and
`CslibFrontier.Crypto.Protocols.CircleSTARK.Mersenne31` (which proves `mersenne31_val`,
`m31Generator_x`, `m31Generator_y`, and `orderOf_m31SubgroupGen`) without duplicating any check.
Universal round-trip and equivalence laws (`circleFFT_eq_eval`, `circleIFFT_circleFFT`,
`circleFFT_circleIFFT`, `circleFFTEquiv`) live in
`CslibFrontier.Crypto.Protocols.CircleSTARK.CircleFFT` and are not re-wrapped here.

All numerical vectors were independently computed and cross-checked in Python against the defining
equations of [HabockLevitPapini2024] (locator not verified) before kernel verification in Lean.
-/

-- This test module verifies the exported Circle STARK M31 FFT API and exports no fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.CircleStarkM31Fft

open Cslib.Crypto.Protocols.CircleSTARK

/-! ### Helper utilities for canonical `M31` point & twin-coset reduction -/

/-- Convert `f : Fin m → M31` to its explicit `List M31` of evaluations for kernel checking. -/
private def finVals {m : ℕ} (f : Fin m → M31) : List M31 :=
  List.ofFn f

/-- Convert a `Fin m → CirclePoint M31` function to its list of `(x, y)` coordinate pairs. -/
private def finCoords {m : ℕ} (f : Fin m → CirclePoint M31) : List (M31 × M31) :=
  List.ofFn fun i => ((f i).x, (f i).y)

/-- Lift a `List M31` of concrete `M31` residues into `Fin m → M31`. -/
private def vecOfList (m : ℕ) (xs : List M31) : Fin m → M31 :=
  fun i => xs.getD i.val 0

/-- Equality of two `Fin m → M31` vectors from equality of their `List.ofFn` representations. -/
private theorem funext_of_finVals {m : ℕ} {f g : Fin m → M31} (h : finVals f = finVals g) :
    f = g := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) h
  simpa only [finVals, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some] using hi

/-- Two `TwinCoset M31 n` domains with equal `shift` and `gen` are equal (remaining fields are
`Prop`s). -/
private theorem twinCoset_eq_of_shift_gen {n : ℕ} (D₁ D₂ : TwinCoset M31 n)
    (hs : D₁.shift = D₂.shift) (hg : D₁.gen = D₂.gen) : D₁ = D₂ := by
  cases D₁ with
  | mk s₁ g₁ h2₁ ho₁ hd₁ =>
    cases D₂ with
    | mk s₂ g₂ h2₂ ho₂ hd₂ =>
      dsimp only at hs hg
      subst hs hg
      rfl

/-- Concrete `CirclePoint M31` literal `(x, y)` with kernel-checked `x² + y² = 1`. -/
private def mkM31Pt (x y : M31) (h : x ^ 2 + y ^ 2 = 1 := by decide) : CirclePoint M31 :=
  ⟨x, y, h⟩

/-- Concrete exact coordinates of `m31SubgroupGen 5` (order 32). -/
private def ptGen5 : CirclePoint M31 := mkM31Pt 1179735656 1241207368

/-- Concrete exact coordinates of `m31SubgroupGen 4` (order 16). -/
private def ptGen4 : CirclePoint M31 := mkM31Pt 590768354 978592373

/-- Concrete exact coordinates of `m31SubgroupGen 3` (order 8). -/
private def ptGen3 : CirclePoint M31 := mkM31Pt 32768 2147450879

/-- Concrete exact coordinates of `m31SubgroupGen 2` (order 4). -/
private def ptGen2 : CirclePoint M31 := mkM31Pt 0 2147483646

/-- Concrete exact coordinates of `CirclePoint.negOne` on `M31`. -/
private def ptNegOne : CirclePoint M31 := mkM31Pt 2147483646 0

/-- Stepping `CirclePoint.pi` one step at a time on `M31` via `pi_x` and `pi_y`. -/
private def piPairM31 (p : M31 × M31) : M31 × M31 :=
  (CirclePoint.piX p.1, 2 * p.1 * p.2)

private theorem piPairM31_iterate (k : ℕ) (P : CirclePoint M31) :
    piPairM31^[k] (P.x, P.y) = ((CirclePoint.pi^[k] P).x, (CirclePoint.pi^[k] P).y) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : piPairM31 (P.x, P.y) = ((CirclePoint.pi P).x, (CirclePoint.pi P).y) := by
      simp only [piPairM31, CirclePoint.pi_x, CirclePoint.pi_y]
    rw [hstep, ih]

/-! ### 1. Mersenne-31 exact subgroup generator coordinates (`n = 2, 3, 4, 5`) -/

private theorem m31SubgroupGen_5_eq : m31SubgroupGen 5 = ptGen5 := by
  rw [m31SubgroupGen, show 31 - 5 = 26 from rfl, ← CirclePoint.pi_iterate_eq_pow]
  have hpair : piPairM31^[26] (m31Generator.x, m31Generator.y) = (ptGen5.x, ptGen5.y) := by
    decide +kernel
  rw [piPairM31_iterate] at hpair
  obtain ⟨hx, hy⟩ := Prod.mk.inj hpair
  exact CirclePoint.ext hx hy

private theorem m31SubgroupGen_4_eq : m31SubgroupGen 4 = ptGen4 := by
  have hsq : m31SubgroupGen 4 = CirclePoint.pi (m31SubgroupGen 5) := by
    rw [m31SubgroupGen, m31SubgroupGen, CirclePoint.pi_eq_sq, ← pow_mul]
    rfl
  rw [hsq, m31SubgroupGen_5_eq]
  decide

private theorem m31SubgroupGen_3_eq : m31SubgroupGen 3 = ptGen3 := by
  have hsq : m31SubgroupGen 3 = CirclePoint.pi (m31SubgroupGen 4) := by
    rw [m31SubgroupGen, m31SubgroupGen, CirclePoint.pi_eq_sq, ← pow_mul]
    rfl
  rw [hsq, m31SubgroupGen_4_eq]
  decide

private theorem m31SubgroupGen_2_eq : m31SubgroupGen 2 = ptGen2 := by
  have hsq : m31SubgroupGen 2 = CirclePoint.pi (m31SubgroupGen 3) := by
    rw [m31SubgroupGen, m31SubgroupGen, CirclePoint.pi_eq_sq, ← pow_mul]
    rfl
  rw [hsq, m31SubgroupGen_3_eq]
  decide

/-- Exact `(x, y)` coordinate table for canonical `M31` subgroup generators `m31SubgroupGen n`
(`n = 2, 3, 4, 5`, orders `4, 8, 16, 32`). -/
theorem m31_subgroup_generator_coords :
    ((m31SubgroupGen 2).x, (m31SubgroupGen 2).y) = (0, 2147483646) ∧
    ((m31SubgroupGen 3).x, (m31SubgroupGen 3).y) = (32768, 2147450879) ∧
    ((m31SubgroupGen 4).x, (m31SubgroupGen 4).y) = (590768354, 978592373) ∧
    ((m31SubgroupGen 5).x, (m31SubgroupGen 5).y) = (1179735656, 1241207368) := by
  rw [m31SubgroupGen_2_eq, m31SubgroupGen_3_eq, m31SubgroupGen_4_eq, m31SubgroupGen_5_eq]
  decide

/-! ### 2. Standard twin-cosets (`n = 1, 2, 3`) & `TwinCoset.halve` progression -/

private def cosetM31_1 : TwinCoset M31 1 := m31StandardCoset 1 (by decide)
private def cosetM31_2 : TwinCoset M31 2 := m31StandardCoset 2 (by decide)
private def cosetM31_3 : TwinCoset M31 3 := m31StandardCoset 3 (by decide)

private theorem cosetM31_1_shift : cosetM31_1.shift = ptGen3 := m31SubgroupGen_3_eq

private theorem cosetM31_1_gen : cosetM31_1.gen = ptNegOne := by
  change (m31SubgroupGen 3) ^ 4 = ptNegOne
  rw [m31SubgroupGen_3_eq]
  decide

private theorem cosetM31_2_shift : cosetM31_2.shift = ptGen4 := m31SubgroupGen_4_eq

private theorem cosetM31_2_gen : cosetM31_2.gen = ptGen2 := by
  change (m31SubgroupGen 4) ^ 4 = ptGen2
  rw [m31SubgroupGen_4_eq]
  decide

private theorem cosetM31_3_shift : cosetM31_3.shift = ptGen5 := m31SubgroupGen_5_eq

private theorem cosetM31_3_gen : cosetM31_3.gen = ptGen3 := by
  change (m31SubgroupGen 5) ^ 4 = ptGen3
  rw [m31SubgroupGen_5_eq]
  decide

private def cosetM31_1_eval : TwinCoset M31 1 :=
  ⟨ptGen3, ptNegOne, cosetM31_1.h2,
    by rw [← cosetM31_1_gen]; exact cosetM31_1.horder,
    fun k => by rw [← cosetM31_1_shift, ← cosetM31_1_gen]; exact cosetM31_1.hdisj k⟩

private def cosetM31_2_eval : TwinCoset M31 2 :=
  ⟨ptGen4, ptGen2, cosetM31_2.h2,
    by rw [← cosetM31_2_gen]; exact cosetM31_2.horder,
    fun k => by rw [← cosetM31_2_shift, ← cosetM31_2_gen]; exact cosetM31_2.hdisj k⟩

private def cosetM31_3_eval : TwinCoset M31 3 :=
  ⟨ptGen5, ptGen3, cosetM31_3.h2,
    by rw [← cosetM31_3_gen]; exact cosetM31_3.horder,
    fun k => by rw [← cosetM31_3_shift, ← cosetM31_3_gen]; exact cosetM31_3.hdisj k⟩

private theorem cosetM31_1_eq : cosetM31_1 = cosetM31_1_eval :=
  twinCoset_eq_of_shift_gen cosetM31_1 cosetM31_1_eval cosetM31_1_shift cosetM31_1_gen

private theorem cosetM31_2_eq : cosetM31_2 = cosetM31_2_eval :=
  twinCoset_eq_of_shift_gen cosetM31_2 cosetM31_2_eval cosetM31_2_shift cosetM31_2_gen

private theorem cosetM31_3_eq : cosetM31_3 = cosetM31_3_eval :=
  twinCoset_eq_of_shift_gen cosetM31_3 cosetM31_3_eval cosetM31_3_shift cosetM31_3_gen

/-- Exact `pointPos`, `pointNeg`, `xCoord`, and `yCoord` vectors on `m31StandardCoset 1`
(domain size `4`). -/
theorem m31StandardCoset_1_coords :
    finCoords cosetM31_1.pointPos =
      [(32768, 2147450879), (2147450879, 32768)] ∧
    finCoords cosetM31_1.pointNeg =
      [(32768, 32768), (2147450879, 2147450879)] ∧
    finVals cosetM31_1.xCoord = [32768, 2147450879] ∧
    finVals cosetM31_1.yCoord = [2147450879, 32768] := by
  rw [cosetM31_1_eq]
  decide +kernel

/-- Exact `pointPos`, `pointNeg`, `xCoord`, and `yCoord` vectors on `m31StandardCoset 2`
(domain size `8`). -/
theorem m31StandardCoset_2_coords :
    finCoords cosetM31_2.pointPos =
      [(590768354, 978592373), (978592373, 1556715293),
       (1556715293, 1168891274), (1168891274, 590768354)] ∧
    finCoords cosetM31_2.pointNeg =
      [(590768354, 1168891274), (978592373, 590768354),
       (1556715293, 978592373), (1168891274, 1556715293)] ∧
    finVals cosetM31_2.xCoord = [590768354, 978592373, 1556715293, 1168891274] ∧
    finVals cosetM31_2.yCoord = [978592373, 1556715293, 1168891274, 590768354] := by
  rw [cosetM31_2_eq]
  decide +kernel

/-- Exact `pointPos`, `pointNeg`, `xCoord`, and `yCoord` vectors on `m31StandardCoset 3`
(domain size `16`). -/
theorem m31StandardCoset_3_coords :
    finCoords cosetM31_3.pointPos =
      [(1179735656, 1241207368), (1415090252, 2112881577),
       (1241207368, 967747991), (2112881577, 732393395),
       (967747991, 906276279), (732393395, 34602070),
       (906276279, 1179735656), (34602070, 1415090252)] ∧
    finCoords cosetM31_3.pointNeg =
      [(1179735656, 906276279), (1415090252, 34602070),
       (1241207368, 1179735656), (2112881577, 1415090252),
       (967747991, 1241207368), (732393395, 2112881577),
       (906276279, 967747991), (34602070, 732393395)] ∧
    finVals cosetM31_3.xCoord =
      [1179735656, 1415090252, 1241207368, 2112881577,
       967747991, 732393395, 906276279, 34602070] ∧
    finVals cosetM31_3.yCoord =
      [1241207368, 2112881577, 967747991, 732393395,
       906276279, 34602070, 1179735656, 1415090252] := by
  rw [cosetM31_3_eq]
  decide +kernel

/-- Exact `TwinCoset.halve` squaring-map twiddle progression from `m31StandardCoset 3` (size `16`)
through sizes `8`, `4`, and `2`, matching `CirclePoint.piX` down to kernel-evaluated
`cosetX = 0`. -/
theorem m31StandardCoset_halve_progression :
    finVals cosetM31_3.halve.xCoord = [590768354, 978592373, 1556715293, 1168891274] ∧
    finVals cosetM31_3.halve.halve.xCoord = [32768, 2147450879] ∧
    finVals cosetM31_3.halve.halve.halve.xCoord = [0] ∧
    cosetM31_3.halve.shift = ptGen4 ∧
    cosetM31_3.halve.gen = ptGen2 ∧
    cosetM31_3.halve.halve.shift = ptGen3 ∧
    cosetM31_3.halve.halve.gen = ptNegOne ∧
    cosetM31_3.halve.halve.halve.shift = ptGen2 ∧
    cosetM31_3.halve.halve.halve.gen = 1 ∧
    cosetM31_3.cosetX = 0 := by
  rw [cosetM31_3_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ### 3. Executable `circleFFT`, `circleIFFT`, `circleFFTX`, `circleIFFTX` over `M31` -/

private def c4Small : List M31 := [1, 2, 3, 4]
private def v4Small : List M31 := [32767, 2147450878, 163843, 2147319810]

private def c4Wrap : List M31 := [2147483646, 2147483645, 1073741824, 2000000000]
private def v4Wrap : List M31 := [1147565566, 1147401726, 999950847, 1000049151]

private def c8Wrap : List M31 :=
  [2147483646, 3, 1073741824, 2147483640, 999999937, 1234567890, 2147483645, 42]
private def v8Wrap : List M31 :=
  [1062797651, 2113477043, 174847435, 943845119, 1541034472, 931429082, 1843635551, 2126351874]

private def c8Perturbed : List M31 :=
  [2147483646, 3, 1073741824, 2147483641, 999999937, 1234567890, 2147483645, 42]
private def v8Perturbed : List M31 :=
  [1062781267, 2113493427, 174831051, 943861503, 1541050856, 931412698, 1843651935, 2126335490]

private def c16Wrap : List M31 :=
  [1, 2147483646, 1073741824, 2147483645,
   123456789, 987654321, 2000000000, 1500000000,
   2147483640, 7, 13, 2147483600,
   555555555, 1111111111, 1999999999, 2147483646]
private def v16Wrap : List M31 :=
  [1950109352, 1837000286, 1373479964, 225674068,
   1515536959, 1021209018, 134377879, 532547071,
   785429785, 135603168, 201454834, 260176537,
   874654193, 2138611009, 1753056622, 293464800]

private def cx4Wrap : List M31 := [2147483646, 1073741824, 500000000, 2147483640]
private def vx4Wrap : List M31 := [1426283456, 591727545, 268230616, 2008725673]

private def cx8Wrap : List M31 :=
  [2147483646, 1, 2147483645, 1073741824, 987654321, 123456789, 2000000000, 42]
private def vx8Wrap : List M31 :=
  [140924997, 666410558, 1424165011, 1034509187, 1311911516, 1072997182, 635919424, 155613058]

/-- Size-`4` (`m31StandardCoset 1`) forward `circleFFT` on both small coefficients `![1, 2, 3, 4]`
and large wrap-around `M31` residues near `2^31 - 1`. -/
theorem m31_circleFFT_size4 :
    circleFFT cosetM31_1 (vecOfList 4 c4Small) = vecOfList 4 v4Small ∧
    circleFFT cosetM31_1 (vecOfList 4 c4Wrap) = vecOfList 4 v4Wrap := by
  rw [cosetM31_1_eq]
  exact ⟨funext_of_finVals (by decide +kernel), funext_of_finVals (by decide +kernel)⟩

/-- Size-`4` (`m31StandardCoset 1`) inverse `circleIFFT` evaluated directly in Lean's kernel on both
small and wrap-around `M31` evaluation vectors. -/
theorem m31_circleIFFT_size4_kernel :
    circleIFFT cosetM31_1 (vecOfList 4 v4Small) = vecOfList 4 c4Small ∧
    circleIFFT cosetM31_1 (vecOfList 4 v4Wrap) = vecOfList 4 c4Wrap := by
  rw [cosetM31_1_eq]
  exact ⟨funext_of_finVals (by decide +kernel), funext_of_finVals (by decide +kernel)⟩

/-- Size-`8` (`m31StandardCoset 2`) forward `circleFFT` on large wrap-around `M31` residues. -/
theorem m31_circleFFT_size8 :
    circleFFT cosetM31_2 (vecOfList 8 c8Wrap) = vecOfList 8 v8Wrap := by
  rw [cosetM31_2_eq]
  exact funext_of_finVals (by decide +kernel)

/-- Size-`8` (`m31StandardCoset 2`) inverse `circleIFFT` evaluated directly in Lean's kernel. -/
theorem m31_circleIFFT_size8_kernel :
    circleIFFT cosetM31_2 (vecOfList 8 v8Wrap) = vecOfList 8 c8Wrap := by
  rw [cosetM31_2_eq]
  exact funext_of_finVals (by decide +kernel)

/-- Size-`16` (`m31StandardCoset 3`) forward `circleFFT` on large wrap-around `M31` residues. -/
theorem m31_circleFFT_size16 :
    circleFFT cosetM31_3 (vecOfList 16 c16Wrap) = vecOfList 16 v16Wrap := by
  rw [cosetM31_3_eq]
  exact funext_of_finVals (by decide +kernel)

/-- Size-`16` (`m31StandardCoset 3`) inverse `circleIFFT` evaluated directly in Lean's kernel. -/
theorem m31_circleIFFT_size16_kernel :
    circleIFFT cosetM31_3 (vecOfList 16 v16Wrap) = vecOfList 16 c16Wrap := by
  rw [cosetM31_3_eq]
  exact funext_of_finVals (by decide +kernel)

/-- Univariate `x`-domain `circleFFTX` and `circleIFFTX` exact forward/inverse vectors on
`m31StandardCoset 2` (size `4` `x`-domain) and `m31StandardCoset 3` (size `8` `x`-domain). -/
theorem m31_circleFFTX_and_circleIFFTX :
    circleFFTX cosetM31_2 (vecOfList 4 cx4Wrap) = vecOfList 4 vx4Wrap ∧
    circleIFFTX cosetM31_2 (vecOfList 4 vx4Wrap) = vecOfList 4 cx4Wrap ∧
    circleFFTX cosetM31_3 (vecOfList 8 cx8Wrap) = vecOfList 8 vx8Wrap ∧
    circleIFFTX cosetM31_3 (vecOfList 8 vx8Wrap) = vecOfList 8 cx8Wrap := by
  rw [cosetM31_2_eq, cosetM31_3_eq]
  exact ⟨funext_of_finVals (by decide +kernel), funext_of_finVals (by decide +kernel),
    funext_of_finVals (by decide +kernel), funext_of_finVals (by decide +kernel)⟩

/-! ### 4. Direct `CirclePoly.eval` expansion & ring-operation evaluation on `M31` -/

/-- Direct `CirclePoly.eval` expansion check on `m31StandardCoset 1` (size `4`): expanding
`fftCirclePoly 1 (vecOfList 4 c4Wrap)` directly into `M31` arithmetic agrees pointwise with
`v4Wrap` at all four domain points. -/
theorem m31_size4_direct_circlePoly_eval (i : Fin 4) :
    CirclePoly.eval (cosetM31_1.point i) (fftCirclePoly 1 (vecOfList 4 c4Wrap)) =
      vecOfList 4 v4Wrap i := by
  simp only [fftCirclePoly, fftPolyX, CirclePoly.eval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [cosetM31_1_eq]
  fin_cases i <;> decide +kernel

/-- Direct `CirclePoly.eval` expansion check on `m31StandardCoset 2` (size `8`): expanding
`fftCirclePoly 2 (vecOfList 8 c8Wrap)` directly into `M31` arithmetic agrees pointwise with
`v8Wrap` at all eight domain points. -/
theorem m31_size8_direct_circlePoly_eval (i : Fin 8) :
    CirclePoly.eval (cosetM31_2.point i) (fftCirclePoly 2 (vecOfList 8 c8Wrap)) =
      vecOfList 8 v8Wrap i := by
  simp only [fftCirclePoly, fftPolyX, CirclePoly.eval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [cosetM31_2_eq]
  fin_cases i <;> decide +kernel

/-- Concrete `CirclePoly M31` test polynomial `1000000000 - X + 1234567890 · Y`. -/
private noncomputable def samplePolyF : CirclePoly M31 :=
  CirclePoly.C 1000000000 + (2147483646 : M31) • CirclePoly.X +
    (1234567890 : M31) • CirclePoly.Y

/-- Concrete `CirclePoly M31` test polynomial `2147483645 + 777777777 · X + 555555555 · Y`. -/
private noncomputable def samplePolyG : CirclePoly M31 :=
  CirclePoly.C 2147483645 + (777777777 : M31) • CirclePoly.X +
    (555555555 : M31) • CirclePoly.Y

/-- Concrete component-level `CirclePoly` evaluation checks (addition, multiplication, scalar
multiplication, conjugation, and norm polynomial) on `M31` at
`P₀ = (m31StandardCoset 2).point 0 = (590768354, 978592373)`, unfolded directly through
`evenY`/`oddY` rather than via `eval_add`/`eval_mul`/`eval_conj`/`eval_normPoly`. -/
theorem m31_circlePoly_ring_eval_checks :
    let P₀ : CirclePoint M31 := cosetM31_2.point ⟨0, by decide⟩
    CirclePoly.eval P₀ samplePolyF = 1220798112 ∧
    CirclePoly.eval P₀ samplePolyG = 984820931 ∧
    CirclePoly.eval P₀ (samplePolyF + samplePolyG) = 58135396 ∧
    CirclePoly.eval P₀ (samplePolyF * samplePolyG) = 1008389063 ∧
    CirclePoly.eval P₀ ((3 : M31) • samplePolyF) = 1514910689 ∧
    CirclePoly.eval P₀ (CirclePoly.conj samplePolyF) = 1745148827 ∧
    CirclePoly.eval (CirclePoint.J P₀) samplePolyF = 1745148827 ∧
    (CirclePoly.normPoly samplePolyF).eval P₀.x = 2055827768 := by
  intro P₀
  have hP₀ : P₀ = ptGen4 := by
    change cosetM31_2.point ⟨0, by decide⟩ = ptGen4
    rw [cosetM31_2_eq]
    decide
  rw [hP₀]
  have hfe : samplePolyF.evenY.eval ptGen4.x = 409231646 := by
    simp only [samplePolyF, CirclePoly.add_evenY, CirclePoly.smul_evenY, CirclePoly.C,
      CirclePoly.X_evenY, CirclePoly.Y_evenY, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    decide
  have hfo : samplePolyF.oddY.eval ptGen4.x = 1234567890 := by
    simp only [samplePolyF, CirclePoly.add_oddY, CirclePoly.smul_oddY, CirclePoly.C,
      CirclePoly.X_oddY, CirclePoly.Y_oddY, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
    decide
  have hge : samplePolyG.evenY.eval ptGen4.x = 1799407825 := by
    simp only [samplePolyG, CirclePoly.add_evenY, CirclePoly.smul_evenY, CirclePoly.C,
      CirclePoly.X_evenY, CirclePoly.Y_evenY, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    decide
  have hgo : samplePolyG.oddY.eval ptGen4.x = 555555555 := by
    simp only [samplePolyG, CirclePoly.add_oddY, CirclePoly.smul_oddY, CirclePoly.C,
      CirclePoly.X_oddY, CirclePoly.Y_oddY, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [CirclePoly.eval, hfe, hfo]
    decide
  · simp only [CirclePoly.eval, hge, hgo]
    decide
  · simp only [CirclePoly.eval, CirclePoly.add_evenY, CirclePoly.add_oddY, Polynomial.eval_add,
      hfe, hfo, hge, hgo]
    decide
  · simp only [CirclePoly.eval, CirclePoly.mul_evenY, CirclePoly.mul_oddY, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, hfe, hfo, hge, hgo]
    decide
  · simp only [CirclePoly.eval, CirclePoly.smul_evenY, CirclePoly.smul_oddY, Polynomial.eval_mul,
      Polynomial.eval_C, hfe, hfo]
    decide
  · simp only [CirclePoly.eval, CirclePoly.conj, Polynomial.eval_neg, hfe, hfo]
    decide
  · simp only [CirclePoly.eval, CirclePoint.J_x, CirclePoint.J_y, hfe, hfo]
    decide
  · simp only [CirclePoly.normPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, hfe, hfo]
    decide

/-! ### 5. Single-coefficient perturbation sensitivity witness on `M31` -/

/-- Sensitivity witness: incrementing a single coefficient (`c[3]`: `2147483640 → 2147483641`)
changes the size-`8` `circleFFT` evaluation vector at every domain point, and `circleIFFT` recovers
the exact perturbed coefficient vector (distinct from `c8Wrap`). -/
theorem m31_circleFFT_single_coeff_sensitivity :
    circleFFT cosetM31_2 (vecOfList 8 c8Perturbed) = vecOfList 8 v8Perturbed ∧
    (∀ i : Fin 8,
      circleFFT cosetM31_2 (vecOfList 8 c8Perturbed) i ≠
        circleFFT cosetM31_2 (vecOfList 8 c8Wrap) i) ∧
    circleIFFT cosetM31_2 (vecOfList 8 v8Perturbed) = vecOfList 8 c8Perturbed ∧
    vecOfList 8 c8Perturbed ≠ vecOfList 8 c8Wrap := by
  have hfwd : circleFFT cosetM31_2 (vecOfList 8 c8Perturbed) = vecOfList 8 v8Perturbed := by
    rw [cosetM31_2_eq]
    exact funext_of_finVals (by decide +kernel)
  have hinv : circleIFFT cosetM31_2 (vecOfList 8 v8Perturbed) = vecOfList 8 c8Perturbed := by
    rw [cosetM31_2_eq]
    exact funext_of_finVals (by decide +kernel)
  refine ⟨hfwd, ?_, hinv, ?_⟩
  · intro i
    rw [hfwd, m31_circleFFT_size8]
    fin_cases i <;> decide
  · intro heq
    have h3 := congrFun heq ⟨3, by decide⟩
    exact (by decide : vecOfList 8 c8Perturbed ⟨3, by decide⟩ ≠
      vecOfList 8 c8Wrap ⟨3, by decide⟩) h3

end CslibFrontierTests.Crypto.Vectors.CircleStarkM31Fft
