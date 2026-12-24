/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PuncturablePRF.Concrete
import CslibFrontier.Crypto.Primitives.PuncturablePRF
meta import CslibFrontier.Crypto.Primitives.PuncturablePRF
import Mathlib.Data.Fin.VecNotation

set_option linter.privateModule false

/-!
# Checked Tests for Finite and Word-Level GGM Puncturable PRFs and Selective Security

Exercises `CslibFrontier.Crypto.Primitives.PuncturablePRF` (absorbed from `PuncturablePRF`),
`CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme`, and
`CslibFrontier.Crypto.Computational.PuncturablePRF.Security` as a client:

1. **Finite depth-`3` and word-level depth-`2` puncturing & boundaries:** concrete depth-`3`
   `toyPRG3` puncturing (`ggmPuncture`, `ggmEvalPunc`) and localized co-path subtree corruption,
   plus depth-`2` `toyBitPRG` checks via `decide`, length-mismatch / malformed-copath rejection
   boundaries, and surplus-output truncation invariance.
2. **Encoding separation & out-of-domain stage-1 guard:** concrete `encPuncturedKeyWord` /
   `encPuncturedChallenge` separation checks, and `badLenAdversary` choosing `x*` of length
   `≠ inLen n` yielding `0` advantage in `pprfSelectiveRealGame` vs. `pprfSelectiveIdealGame`.
3. **Negative non-vacuity (`zeroDoubler`, `zeroStretcher`):** the constant-zero doubler
   `seed ↦ replicate (2 * seed.length) false` achieves advantage `≥ 1 / 2` for all `n ≥ 1`
   against `zeroTargetAdversary`, refuting `GGM.SelectivePuncturedSecure zeroDoubler id` and
   `ComputationallyIndistinguishable`, and witnessing nonzero `pprfHopDistinguisher` advantage.
   The strict-stretch constant-zero generator `zeroStretcher`
   (`seed ↦ replicate (2 * seed.length + 1) false`) satisfies all structural fields of
   `PseudorandomGenerator` (`polyTime`, `length_eq`, and `stretch` including `0 < 2 * 0 + 1`)
   and truncates to `zeroDoubler`, genuinely refuting
   `PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1)` via
   `PseudorandomGenerator.ggmSelectivePuncturedSecure`.
4. **Co-path boundary:** `pprfCopathRealGame` and `pprfCopathIdealGame` (Claim B.2 of Ghoshal, Zhou,
   Shi and Peng) both output `false` at a point of the wrong length, even when the second stage
   would accept.
5. **Finite-control extraction and parameter-regime check:** exercises
   `CslibFrontier.Crypto.Computational.PuncturablePRF.Concrete` (`WithinPPRFControl`,
   `TwoStage.IsPPT.exists_withinPPRFControl` on `zeroTargetAdversary`, and the `< 1`
   `dyadicSize` parameter-regime check).
6. **Executable depth-`32` and depth-`64` GGM puncturing regression (`#guard`):** verifies that
   `ggmPuncture` and `ggmEvalPunc` execute at `κ = 8` for depths `0`, `32`, and `64` (including
   divergence at the first bit, mid-depth, and last bit, plus localized co-path corruption) and
   agree with `GGM.eval (listGenerator _)`.
-/

namespace CslibFrontierTests.Crypto.PuncturablePRFSecurity

open Cslib Cslib.Crypto Cslib.Crypto.GGM Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite depth-3 puncturing, subtree corruption, and word-level boundaries -/

private def toyPRG3 : PRG.Generator (BitString 3) (BitString 6) where
  toFun s i :=
    if h : i.val < 3 then xor (s ⟨i.val, by omega⟩) (decide (i.val = 0))
    else xor (s ⟨(i.val - 3 + 1) % 3, Nat.mod_lt _ (by omega)⟩) (s ⟨i.val - 3, by omega⟩)

private def testSeed3 : BitString 3 := ![true, false, true]
private def testPoint3 : BitString 3 := ![true, false, true]

example :
    let pk := ggmPuncture toyPRG3 testSeed3 testPoint3
    let corruptCopath : Fin 3 → BitString 3 := fun i =>
      if i = 1 then fun b => if b = 0 then !(pk.copath i b) else pk.copath i b
      else pk.copath i
    let pkCorrupt : PuncturedKey 3 3 := ⟨pk.puncturedPoint, corruptCopath⟩
    (∀ x : BitString 3,
      ggmEvalPunc toyPRG3 pk x =
        if x = testPoint3 then none else some (GGM.evalBits toyPRG3 testSeed3 x)) ∧
      GGM.evalBits toyPRG3 testSeed3 ![false, false, false] ≠
        GGM.evalBits toyPRG3 testSeed3 testPoint3 ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![true, true, false] ≠
        some (GGM.evalBits toyPRG3 testSeed3 ![true, true, false]) ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![true, true, true] ≠
        some (GGM.evalBits toyPRG3 testSeed3 ![true, true, true]) ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![false, false, true] =
        some (GGM.evalBits toyPRG3 testSeed3 ![false, false, true]) := by
  decide

private def toyBitPRG : PRG.Generator (BitString 2) (BitString 4) :=
  ⟨fun s => Fin.cons (s 0) (Fin.cons (!(s 1)) (Fin.cons (!(s 0)) (Fin.cons (s 1) Fin.elim0)))⟩

private def toyGen : List Bool → List Bool :=
  listGenerator toyBitPRG

example :
    let pk := ggmPunctureWord toyGen [true, false] [false, true]
    pk.puncturedPoint = [false, true] ∧
      pk.copath.length = 2 ∧
      ggmEvalPuncWord toyGen pk [false, true] = none ∧
      ggmEvalPuncWord toyGen pk [false, false] =
        some (GGM.eval toyGen [true, false] [false, false]) ∧
      ggmEvalPuncWord toyGen pk [true, false] = some (GGM.eval toyGen [true, false] [true, false]) ∧
      ggmEvalPuncWord toyGen pk [true, true] = some (GGM.eval toyGen [true, false] [true, true]) ∧
      ggmEvalPuncWord toyGen pk [false] = none ∧
      ggmEvalPuncWord toyGen pk [false, true, false] = none ∧
      ggmEvalPuncWord toyGen ⟨[false, true], [[true, true]]⟩ [true, true] = none ∧
      ggmEvalPuncWord (fun s => toyGen s ++ [true, true])
        (ggmPunctureWord (fun s => toyGen s ++ [true, true]) [true, false] [false, true])
        [true, true] = some (GGM.eval toyGen [true, false] [true, true]) := by
  decide

/-! ### 2. Encoding separation and out-of-domain stage-1 target guard -/

example :
    encPuncturedKeyWord ⟨[false, true], [[true, false], [false, false]]⟩ ≠
        encPuncturedKeyWord ⟨[false], [[true, false], [false, false]]⟩ ∧
      encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, true]⟩ ≠
        encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, false]⟩ := by
  decide

private noncomputable def badLenAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool Unit := fun _ =>
  ⟨fun _ => pure ([], ()), fun _ _ => pure true⟩

private theorem twoStageIsPPT_badLenAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit badLenAdversary := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encProd encUnary encUnit) ([], ())).isPPTOn
  · exact (ComputableInPolyTime.const
      (encIn := encProd encUnary (encProd encUnit encPuncturedChallenge)) true).isPPTOn

private theorem advantage_badLenAdversary_eq_zero (generator : List Bool → List Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n)) =
      0 := by
  have hreal : ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n) =
      PMF.pure false := by
    simp [pprfSelectiveRealGame, badLenAdversary]
  have hideal :
      ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n) =
        PMF.pure false := by
    simp [pprfSelectiveIdealGame, badLenAdversary]
  simp [hreal, hideal, Game.advantage]

/-! ### 3. Negative non-vacuity check: constant-zero doubler and stretcher -/

/-- `zeroDoubler` is not computationally indistinguishable from uniform `2 * n`-bit words,
exercising `GGM.selectivePuncturedSecure_of_indistinguishable` against `zeroTargetAdversary`. -/
private theorem not_indistinguishable_zeroDoubler :
    ¬ ComputationallyIndistinguishable (generatorEnsemble zeroDoubler)
        (fun n => BitString.uniformList (2 * n)) := fun hind =>
  not_selectivePuncturedSecure_zeroDoubler
    (GGM.selectivePuncturedSecure_of_indistinguishable
      computableInPolyTime_zeroDoubler hind ComputableInPolyTime.id')

/-- Constant-zero generator with strict expansion `2 * n + 1` at every seed length (including
`n = 0`), matching `PseudorandomGenerator.exists_pseudorandomFunction`'s `2 * n + 1` convention. -/
private def zeroStretcher (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length + 1) false

/-- `zeroStretcher` satisfies all structural fields of `PseudorandomGenerator` (`polyTime`,
`length_eq`, and strict `stretch` at every `n`, including `0 < 2 * 0 + 1`), yet refutes
`PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1)` via `ggmSelectivePuncturedSecure`
because truncating to `2 * n` bits recovers `zeroDoubler`. -/
private theorem not_pseudorandomGenerator_zeroStretcher :
    ComputableInPolyTime zeroStretcher encBits encBits ∧
      (∀ word, (zeroStretcher word).length = 2 * word.length + 1) ∧
      (∀ n, n < 2 * n + 1) ∧
      ¬ PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1) := by
  refine ⟨?_, fun _ => List.length_replicate, fun _ => by omega, fun hprg => ?_⟩
  · change ComputableInPolyTime
      (fun seed : List Bool => List.replicate (2 * seed.length + 1) false) encBits encBits
    fun_prop
  · have htrunc : (fun seed => (zeroStretcher seed).take (2 * seed.length)) = zeroDoubler := by
      funext seed
      simp [zeroStretcher, zeroDoubler]
    have hsec : GGM.SelectivePuncturedSecure zeroStretcher id :=
      hprg.ggmSelectivePuncturedSecure (fun _ => by omega) ComputableInPolyTime.id'
    exact not_selectivePuncturedSecure_zeroDoubler fun encσ adversary hA => by
      simpa only [← htrunc, GGM.pprfSelectiveRealGame_truncate,
        GGM.pprfSelectiveIdealGame_truncate] using hsec encσ adversary hA

private theorem pprfHopDistinguisher_zeroDoubler_nonZero {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n)) = 0 ∧
        Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n)) = 0) := by
  intro ⟨h0, h1⟩
  have hle := advantage_pprfSelective_le zeroDoubler id zeroTargetAdversary n
  have hge := advantage_pprfSelective_zeroDoubler n
  rw [h0, h1, add_zero, mul_zero] at hle
  have hleR :
      (Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) : ℝ) ≤ 0 := by
    exact_mod_cast hle
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  linarith

/-! ### 4. Co-path experiments: wrong-length guard and negative non-vacuity -/

/-- An adversary that chooses the empty point and always accepts. -/
private noncomputable def badLenCopathAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool Unit := fun _ =>
  ⟨fun _ => pure ([], ()), fun _ _ => pure true⟩

/-- Both co-path experiments output `false` at a point of the wrong length, although the second
stage always accepts. -/
example (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (pprfCopathRealGame generator (fun m => m + 1) badLenCopathAdversary n) =
        PMF.pure false ∧
      ProbComp.eval (pprfCopathIdealGame (fun m => m + 1) badLenCopathAdversary n) =
        PMF.pure false := by
  constructor <;> simp [pprfCopathRealGame, pprfCopathIdealGame, badLenCopathAdversary]

/-! ### 5. Finite-control extraction and parameter-regime check -/

example :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
        ∀ n, WithinPPRFControl encPuncturedChallenge encUnit n B zeroTargetAdversary :=
  isPPT_zeroTargetAdversary.exists_withinPPRFControl

example : 2 * (Probability.dyadicSize 4 : ℝ) * (1 / 100) < 1 := by
  have hle : (Probability.dyadicSize 4 : ℝ) ≤ 2 * ((4 : ℝ) + 1) := by
    exact_mod_cast Probability.dyadicSize_le 4
  nlinarith

/-! ### 6. Executable depth-32 and depth-64 GGM puncturing regression -/

private def toyPRG8 : PRG.Generator (BitString 8) (BitString 16) where
  toFun s i :=
    if h : i.val < 8 then
      xor (s ⟨i.val, h⟩) (xor (s ⟨(i.val + 3) % 8, Nat.mod_lt _ (by omega)⟩) (decide (i.val = 0)))
    else
      let j := i.val - 8
      xor (s ⟨j, by omega⟩) (xor (s ⟨(j + 5) % 8, Nat.mod_lt _ (by omega)⟩) (decide (j % 2 = 0)))

private def testSeed8 : BitString 8 := fun i => i.val % 2 == 0

private def checkGGMPunctureAt (n mid : ℕ) (hn : 0 < n) : Bool :=
  let xStar : BitString n := fun i => i.val % 3 == 1
  let xDiff0 : BitString n := fun i => if i.val = 0 then !(xStar i) else xStar i
  let xDiffMid : BitString n := fun i => if i.val = mid then !(xStar i) else xStar i
  let xDiffLast : BitString n := fun i => if i.val + 1 = n then !(xStar i) else xStar i
  let pk := ggmPuncture toyPRG8 testSeed8 xStar
  let ref (x : BitString n) : List Bool :=
    GGM.eval (listGenerator toyPRG8) (List.ofFn testSeed8) (List.ofFn x)
  let corruptLast : PuncturedKey 8 n :=
    ⟨pk.puncturedPoint, fun i =>
      if i.val + 1 = n then fun b => if b.val = 0 then !(pk.copath i b) else pk.copath i b
      else pk.copath i⟩
  List.ofFn pk.puncturedPoint == List.ofFn xStar &&
    (ggmEvalPunc toyPRG8 pk xStar).isNone &&
    (ggmEvalPunc toyPRG8 pk xDiff0).map List.ofFn == some (ref xDiff0) &&
    (ggmEvalPunc toyPRG8 pk xDiffMid).map List.ofFn == some (ref xDiffMid) &&
    (ggmEvalPunc toyPRG8 pk xDiffLast).map List.ofFn == some (ref xDiffLast) &&
    List.ofFn (pk.copath ⟨n - 1, by omega⟩) != ref xStar &&
    (ggmEvalPunc toyPRG8 corruptLast xDiffLast).map List.ofFn != some (ref xDiffLast) &&
    (ggmEvalPunc toyPRG8 corruptLast xDiff0).map List.ofFn == some (ref xDiff0)

set_option linter.hashCommand false in
#guard (ggmEvalPunc toyPRG8 (ggmPuncture toyPRG8 testSeed8 Fin.elim0) Fin.elim0).isNone

set_option linter.hashCommand false in
#guard checkGGMPunctureAt 32 16 (by decide)

set_option linter.hashCommand false in
#guard checkGGMPunctureAt 64 32 (by decide)

end CslibFrontierTests.Crypto.PuncturablePRFSecurity
