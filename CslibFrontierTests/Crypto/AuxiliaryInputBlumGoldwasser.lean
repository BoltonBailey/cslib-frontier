/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.AuxiliaryInput
import CslibFrontier.Crypto.Computational.BlumGoldwasser
import CslibFrontier.Crypto.Computational.Pseudouniform
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
meta import CslibFrontier.Crypto.Computational.BlumGoldwasser

/-!
# Checked instances for `Pseudouniform`, `BlumGoldwasser`, and `AuxiliaryInput`

This test module uses ordinary `import` (not `import all`) to verify the public interface,
nonvacuity witnesses, and boundary cases of:

* `CslibFrontier.Crypto.Computational.Pseudouniform`: `id` is unconditionally `Pseudouniform`
  (showing `Pseudouniform` does not imply `OneWay`), while the all-`false` length-preserving map
  `fun v => List.replicate v.length false` fails `Pseudouniform` (`not_pseudouniform_constFalse`).
* `CslibFrontier.Crypto.Computational.BlumGoldwasser`: concrete checks on the Blum modulus
  `3 * 7 = 21` at message lengths `k = 0` and `k = 1`, verifying that for `k = 1` the transmitted
  `finalState` is `s_2 = s_1^2 ≠ s_1` and that `bgDecrypt` recovers the message and connects
  `blumSqrtExp` to `blumSqrt`.
* `CslibFrontier.Crypto.Computational.AuxiliaryInput`: nonvacuity witnesses refuting `IsAIOWF`,
  `IsDistAIOWF`, `IsAIPRG`, `IsAIPRF`, `IsIoOWF`, `IsIoPRG`, and `IsIoPRF` on trivially insecure
  instances, plus client checks of the public implication theorems.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.AuxiliaryInputBlumGoldwasser

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### `Pseudouniform`: positive and negative witnesses -/

/-- The identity map is unconditionally `Pseudouniform`, showing `Pseudouniform` does not imply
`OneWay`. -/
theorem pseudouniform_id : Pseudouniform id where
  polyTime := ComputableInPolyTime.id'
  length_eq _ := rfl
  secure := by
    have hEq : generatorEnsemble id = BitString.uniformList := by
      funext n
      simp [generatorEnsemble, PMF.map_id]
    rw [hEq]
    exact ComputationallyIndistinguishable.refl _

/-- Distinguisher returning the first bit of its input word (or `false` if empty). -/
private def firstBitDist : Distinguisher :=
  fun _ y => pure (y.headD false)

private theorem isPPT_firstBitDist : IsPPT encBool firstBitDist := by
  unfold firstBitDist
  ppt

private theorem bind_uniformList_succ_headD (n : ℕ) :
    (BitString.uniformList (n + 1)).bind (fun w => PMF.pure (w.headD false)) =
      PMF.uniformOfFintype Bool := by
  rw [BitString.uniformList_succ]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, List.headD_cons, PMF.bind_const]
  exact PMF.bind_pure _

private theorem eval_distinguishingGame_uniform_firstBit (n : ℕ) :
    distinguishingGame (BitString.uniformList (n + 1)) (firstBitDist (n + 1)) =
      PMF.uniformOfFintype Bool := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
  simpa only [firstBitDist, ProbComp.eval_pure] using bind_uniformList_succ_headD n

/-- The all-`false` length-preserving map is not `Pseudouniform`. -/
theorem not_pseudouniform_constFalse :
    ¬ Pseudouniform (fun v => List.replicate v.length false) := by
  intro hPU
  have hneg := hPU.secure firstBitDist isPPT_firstBitDist
  have hshift : Negligible fun n => Game.advantage
      (distinguishingGame (generatorEnsemble (fun v => List.replicate v.length false) (n + 1))
        (firstBitDist (n + 1)))
      (distinguishingGame (BitString.uniformList (n + 1)) (firstBitDist (n + 1))) :=
    hneg.shift 1
  have hreal : ∀ n,
      distinguishingGame (generatorEnsemble (fun v => List.replicate v.length false) (n + 1))
        (firstBitDist (n + 1)) = PMF.pure false := by
    intro n
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, generatorEnsemble, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun v hv => ?_).trans
      (PMF.bind_const _ _)
    have hvl := BitString.length_of_mem_support_uniformList hv
    simp [firstBitDist, hvl, List.replicate_succ]
  simp only [hreal, eval_distinguishingGame_uniform_firstBit] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-! ### `BlumGoldwasser`: concrete boundary checks at `p = 3`, `q = 7`, `k = 0`, and `k = 1` -/

private theorem isBlumModulus_3_7 : IsBlumModulus 3 7 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

/-- The unit `2 ∈ (ZMod (3 * 7))ˣ` (with inverse `11`). -/
private def seed2_21 : (ZMod (3 * 7))ˣ :=
  ⟨2, 11, by decide, by decide⟩

/-- For `p = 3`, `q = 7`, `s₀ = 2`, we have `s₁ = 4` and `s₂ = 16 ≠ 4` modulo `21`. -/
theorem bgState_two_ne_one_21 :
    bgState (3 * 7) seed2_21 2 ≠ bgState (3 * 7) seed2_21 1 := by
  intro h
  have hval := congrArg (fun u : (ZMod (3 * 7))ˣ => u.val) h
  revert hval
  decide

/-- At `k = 1`, `bgEncrypt` transmits `finalState = s₂ ≠ s₁`, never exposing the pad state `s₁`. -/
theorem bgEncrypt_k1_finalState_ne_s1 (x : List Bool) (m : Fin 1 → Bool) :
    (bgEncrypt (3 * 7) x seed2_21 m).finalState = bgState (3 * 7) seed2_21 2 ∧
    (bgEncrypt (3 * 7) x seed2_21 m).finalState ≠ bgState (3 * 7) seed2_21 1 ∧
    bgDecrypt 3 7 (bgEncrypt (3 * 7) x seed2_21 m) = m :=
  ⟨rfl, bgState_two_ne_one_21, bgDecrypt_bgEncrypt isBlumModulus_3_7 x seed2_21 m⟩

/-- At `k = 0`, `bgEncrypt` transmits `finalState = s₁` and `bgDecrypt` recovers `Fin.elim0`. -/
theorem bgEncrypt_k0_boundary (x : List Bool) :
    (bgEncrypt (3 * 7) x seed2_21 Fin.elim0).finalState = bgState (3 * 7) seed2_21 1 ∧
    bgDecrypt 3 7 (bgEncrypt (3 * 7) x seed2_21 Fin.elim0) = Fin.elim0 :=
  ⟨rfl, bgDecrypt_bgEncrypt isBlumModulus_3_7 x seed2_21 Fin.elim0⟩

/-- Concrete check of `blumOrder`, `blumSqrtExp`, `pow_blumSqrtExp_eq_blumSqrt`, and
`blum_sq_inv_explicit` on `3 * 7 = 21`. -/
example :
    blumOrder 3 7 = 3 ∧
    blumSqrtExp 3 7 = 2 ∧
    seed2_21 ^ blumSqrtExp 3 7 = blumSqrt 3 7 seed2_21 ∧
    Odd (blumOrder 3 7) := by
  have ⟨hodd, _, _⟩ := blum_sq_inv_explicit (p := 3) (q := 7) isBlumModulus_3_7
  exact ⟨by decide, by decide, pow_blumSqrtExp_eq_blumSqrt 3 7 seed2_21, hodd⟩

/-- Kernel check that `bgDecrypt` recovers a concrete 3-bit message on `3 * 7 = 21`. -/
example :
    List.ofFn (bgDecrypt 3 7 (bgEncrypt (3 * 7) [true, false, true] seed2_21
      (fun i : Fin 3 => decide (i.val ≠ 1)))) = [true, false, true] := by
  decide

private def seed2_10007_10039 : (ZMod (10007 * 10039))ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

private def mkLinearCiphertext (n k : ℕ) (mask : List Bool) (s₀ : (ZMod n)ˣ)
    (msg : Fin k → Bool) : BGCiphertext n k :=
  let rec go (rem : ℕ) (s : (ZMod n)ˣ) (acc : Array Bool) : (ZMod n)ˣ × Array Bool :=
    match rem with
    | 0 => (s, acc)
    | rem + 1 =>
      let idx := acc.size
      let mBit := if h : idx < k then msg ⟨idx, h⟩ else false
      go rem (s ^ 2) (acc.push (xor mBit (bgPadBit n mask s)))
  let (sFinal, ctArr) := go k (s₀ ^ 2) (Array.emptyWithCapacity k)
  ⟨mask, sFinal, fun i => ctArr.getD i.val false⟩

private def msg8000 (i : Fin 8000) : Bool :=
  decide (i.val % 3 = 0)

private def ct8000_allTrue : BGCiphertext (10007 * 10039) 8000 :=
  ⟨[true, false, true], seed2_10007_10039, fun _ => true⟩

private def ct0_10007_10039 : BGCiphertext (10007 * 10039) 0 :=
  ⟨[true, false, true], seed2_10007_10039, Fin.elim0⟩

private def ct0_zeroMod : BGCiphertext (0 * 7) 4 :=
  ⟨[true], (-1 : (ZMod (0 * 7))ˣ), fun i => decide (i.val % 2 = 0)⟩

-- Non-vacuous 1 KB (`k = 8000`) decryption regressions: both exact 8,000-bit round-trip recovery
-- and the all-true ciphertext Hamming weight require `Nat.powMod` and single-pass materialization.
#guard List.ofFn (bgDecrypt 10007 10039
  (mkLinearCiphertext (10007 * 10039) 8000 [true, false, true] seed2_10007_10039 msg8000)) ==
  List.ofFn msg8000
#guard (List.ofFn (bgDecrypt 10007 10039 ct8000_allTrue)).countP id == 3989
#guard List.ofFn (bgDecrypt 10007 10039 ct0_10007_10039) == []
#guard List.ofFn (bgDecrypt 0 7 ct0_zeroMod) == [false, true, false, true]

/-! ### `AuxiliaryInput`: nonvacuity witnesses and client checks -/

/-- The identity auxiliary-input family `f_z(x) = x` on `|z|`-bit inputs. -/
private def idAuxFamily : AuxInputFamily where
  inputLen := id
  outputLen := id
  eval _ x := x
  polyTime_inputLen := ComputableInPolyTime.id'
  polyTime_outputLen := ComputableInPolyTime.id'
  polyTime_eval := ComputableInPolyTime.snd encBits encBits
  length_eq _ _ hx := hx

/-- The identity auxiliary-input family fails `IsAIOWF`. -/
theorem not_isAIOWF_idAuxFamily : ¬ IsAIOWF idAuxFamily := by
  intro hf
  have hA : IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => (pure p.2 : ProbComp (List Bool))) := by ppt
  obtain ⟨z, _, hlt⟩ := hf 0 (fun _ y => pure y) hA 0
  have heval : ProbComp.eval (aiInversionGame idAuxFamily (fun _ y => pure y) z) =
      PMF.pure true := by
    simp only [aiInversionGame, idAuxFamily, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    simp [BitString.length_of_mem_support_uniformList hx]
  rw [heval] at hlt
  norm_num [Game.succProbability] at hlt

/-- The identity auxiliary-input family fails `IsDistAIOWF`. -/
theorem not_isDistAIOWF_idAuxFamily : ¬ IsDistAIOWF idAuxFamily := by
  rintro ⟨c, hc⟩
  have hA : IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => (pure p.2 : ProbComp (List Bool))) := by ppt
  obtain ⟨z, _, hnot⟩ := hc (fun _ y => pure y) hA 0
  apply hnot
  have heq : aiDistInverterJoint idAuxFamily (fun _ y => pure y) z = aiTrueJoint idAuxFamily z := by
    simp only [aiDistInverterJoint, aiTrueJoint, idAuxFamily, ProbComp.eval_pure, PMF.pure_map]
    rfl
  rw [heq]
  exact fun _ => le_add_right le_rfl

/-- A trivial length-stretching auxiliary-input family `G_z(v) = false :: v`. -/
private def zeroStretchAuxFamily : AuxInputFamily where
  inputLen := id
  outputLen n := n + 1
  eval _ v := false :: v
  polyTime_inputLen := ComputableInPolyTime.id'
  polyTime_outputLen := by fun_prop
  polyTime_eval := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
    (ComputableInPolyTime.snd encBits encBits)
  length_eq _ _ hx := by simp [hx]

/-- Prepending `false` fails `IsAIPRG`. -/
theorem not_isAIPRG_zeroStretchAuxFamily : ¬ IsAIPRG zeroStretchAuxFamily := by
  intro hG
  have hD : IsPPTOn (encProd encBits encBits) encBool
      (fun p : List Bool × List Bool => (pure (p.2.headD false) : ProbComp Bool)) := by ppt
  obtain ⟨z, hNz, hle⟩ := hG.2 1 (fun _ y => pure (y.headD false)) hD 2
  have hreal : ProbComp.eval
      (aiPrgRealGame zeroStretchAuxFamily (fun _ y => pure (y.headD false)) z) =
      PMF.pure false := by
    simp only [aiPrgRealGame, zeroStretchAuxFamily, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, List.headD_cons, PMF.bind_const]
  have hideal : ProbComp.eval
      (aiPrgIdealGame zeroStretchAuxFamily (fun _ y => pure (y.headD false)) z) =
      PMF.uniformOfFintype Bool := by
    simp only [aiPrgIdealGame, zeroStretchAuxFamily, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    exact bind_uniformList_succ_headD z.length
  rw [hreal, hideal] at hle
  have hadv : (Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    norm_num [Game.coe_advantage, Game.coe_succProbability, PMF.uniformOfFintype_apply]
  have hz3 : (3 : ℝ) ≤ (z.length + 1 : ℝ) := by
    exact_mod_cast (show 3 ≤ z.length + 1 by omega)
  have hsmall : ((z.length + 1 : ℝ) ^ 1)⁻¹ ≤ 1 / 3 := by
    rw [pow_one, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hz3
  linarith

/-- The constant-`false` auxiliary-input PRF family. -/
private def zeroAuxPRFFamily : AuxInputPRFFamily where
  inputLen := id
  eval _ _ _ := false
  polyTime_inputLen := ComputableInPolyTime.id'
  polyTime_eval := ComputableInPolyTime.const false

/-- Oracle distinguisher querying the all-`false` word of length `|z|` and returning the first
reply bit. -/
private noncomputable def aiFirstBitQuery (z : List Bool) : FunctionOracleComp Unit Bool := do
  let reply ← List.take 1 <$> ProbOracleComp.query ((), List.replicate z.length false)
  return reply.headD false

private theorem isOraclePPTOn_aiFirstBitQuery :
    IsOraclePPTOn encBits encBool aiFirstBitQuery := by
  have hq : ComputableInPolyTime (fun z : List Bool => List.replicate z.length false)
      encBits encBits := by polytime
  have hlim : ComputableInPolyTime (fun _ : List Bool => (1 : ℕ)) encBits encUnary := by
    fun_prop
  have hout : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.headD false)
      (encProd encBits encBits) encBool := by polytime
  unfold aiFirstBitQuery
  exact (IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn

private theorem eval_oneBitRandomOracle (n : ℕ) :
    (ProbComp.eval (do
      let table ← ProbComp.uniform (BitString n → BitString 1)
      (do
        let reply ← List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)
        return reply.headD false : FunctionOracleComp Unit Bool).run fun req =>
        pure (randomFunctionOracle n table req.2))) =
      PMF.uniformOfFintype Bool := by
  have hhead (word : BitString 1) :
      (List.take 1 (List.ofFn word)).headD false = word ⟨0, Nat.zero_lt_one⟩ := by
    rw [List.headD_eq_head?_getD, List.head?_take, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp
  simp only [ProbOracleComp.run, randomFunctionOracle, bind_pure_comp, Functor.map_map,
    OracleComp.interpret_map, ProbOracleComp.interpret_query, List.length_replicate, ↓reduceIte,
    map_pure, hhead, ProbComp.eval_map, ProbComp.eval_uniform]
  have h1 : (PMF.uniformOfFintype (BitString n → BitString 1)).map
      (fun table => table (BitString.ofList n (List.replicate n false))) =
        PMF.uniformOfFintype (BitString 1) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have h2 : (PMF.uniformOfFintype (BitString 1)).map
      (fun word => word ⟨0, Nat.zero_lt_one⟩) = PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  rw [← h2, ← h1, PMF.map_comp]
  rfl

/-- The constant-`false` auxiliary-input PRF family fails `IsAIPRF`. -/
theorem not_isAIPRF_zeroAuxPRFFamily : ¬ IsAIPRF zeroAuxPRFFamily := by
  intro hF
  obtain ⟨z, hNz, hlt⟩ := hF 1 aiFirstBitQuery isOraclePPTOn_aiFirstBitQuery 2
  have hreal : ProbComp.eval (aiPrfRealGame zeroAuxPRFFamily aiFirstBitQuery z) =
      PMF.pure false := by
    simp only [aiPrfRealGame, zeroAuxPRFFamily, id_eq, ProbOracleComp.run, aiFirstBitQuery,
      prfOracle, List.length_replicate, ↓reduceIte, bind_pure_comp, Functor.map_map,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, map_pure, List.take_succ_cons,
      List.take_zero, List.headD_cons, ProbComp.eval_map, BitString.eval_sampleList]
    exact PMF.map_const _ _
  have hideal : ProbComp.eval (aiPrfIdealGame zeroAuxPRFFamily aiFirstBitQuery z) =
      PMF.uniformOfFintype Bool :=
    eval_oneBitRandomOracle z.length
  rw [hreal, hideal] at hlt
  have hadv : (Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    norm_num [Game.coe_advantage, Game.coe_succProbability, PMF.uniformOfFintype_apply]
  have hz3 : (3 : ℝ) ≤ (z.length + 1 : ℝ) := by
    exact_mod_cast (show 3 ≤ z.length + 1 by omega)
  have hsmall : ((z.length + 1 : ℝ) ^ 1)⁻¹ ≤ 1 / 3 := by
    rw [pow_one, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hz3
  linarith

/-- The identity function fails `IsIoOWF`. -/
theorem not_isIoOWF_id : ¬ IsIoOWF id := by
  rintro ⟨_, hsec⟩
  have hA : IsPPT encBits (fun _ y => pure y) := by ppt
  obtain ⟨n, _, hlt⟩ := hsec 0 (fun _ y => pure y) hA 0
  have heval : ProbComp.eval
      (inversionGameOn id (fun m x' => decide (x'.length = m)) (fun _ y => pure y) n) =
      PMF.pure true := by
    simp only [inversionGameOn, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    simp [BitString.length_of_mem_support_uniformList hx]
  rw [heval] at hlt
  norm_num [Game.succProbability] at hlt

/-- Prepending `false` fails `IsIoPRG`. -/
theorem not_isIoPRG_consFalse : ¬ IsIoPRG (fun x => false :: x) (fun n => n + 1) := by
  rintro ⟨_, _, _, hsec⟩
  obtain ⟨n, hNn, hle⟩ := hsec 1 firstBitDist isPPT_firstBitDist 2
  have hreal : ProbComp.eval (prgRealGame (fun x => false :: x) firstBitDist n) =
      PMF.pure false := by
    simp only [prgRealGame, firstBitDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, List.headD_cons, PMF.bind_const]
  have hideal : ProbComp.eval (prgIdealGame (fun m => m + 1) firstBitDist n) =
      PMF.uniformOfFintype Bool := by
    simp only [prgIdealGame, firstBitDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    exact bind_uniformList_succ_headD n
  rw [hreal, hideal] at hle
  have hadv : (Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    norm_num [Game.coe_advantage, Game.coe_succProbability, PMF.uniformOfFintype_apply]
  have hn3 : (3 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast (show 3 ≤ n + 1 by omega)
  have hsmall : ((n + 1 : ℝ) ^ 1)⁻¹ ≤ 1 / 3 := by
    rw [pow_one, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hn3
  linarith

/-- Uniform oracle distinguisher querying `List.replicate n false` and returning the first reply
bit. -/
private noncomputable def ioFirstBitQuery : OracleDistinguisher := fun n _ => do
  let reply ← List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)
  return reply.headD false

private theorem isOraclePPT_ioFirstBitQuery : IsOraclePPT encBool ioFirstBitQuery := by
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by polytime
  have hlim : ComputableInPolyTime (fun _ : ℕ × List Bool => (1 : ℕ))
      (encProd encUnary encBits) encUnary := by fun_prop
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.headD false)
      (encProd (encProd encUnary encBits) encBits) encBool := by polytime
  unfold ioFirstBitQuery
  exact ((IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

/-- The constant-`false` keyed Boolean function fails `IsIoPRF`. -/
theorem not_isIoPRF_constFalse : ¬ IsIoPRF (fun _ _ => false) := by
  rintro ⟨_, hsec⟩
  obtain ⟨n, hNn, hlt⟩ := hsec 1 ioFirstBitQuery isOraclePPT_ioFirstBitQuery 2
  have hreal : ProbComp.eval
      (prfRealGame id (fun _ _ => [false]) ioFirstBitQuery n) = PMF.pure false := by
    simp only [prfRealGame, id_eq, ProbOracleComp.run, ioFirstBitQuery, prfOracle,
      List.length_replicate, ↓reduceIte, bind_pure_comp, Functor.map_map, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, map_pure, List.take_succ_cons, List.take_zero,
      List.headD_cons, ProbComp.eval_map, BitString.eval_sampleList]
    exact PMF.map_const _ _
  have hideal : ProbComp.eval
      (prfIdealGame id (fun _ => 1) ioFirstBitQuery n) = PMF.uniformOfFintype Bool :=
    eval_oneBitRandomOracle n
  rw [hreal, hideal] at hlt
  have hadv : (Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    norm_num [Game.coe_advantage, Game.coe_succProbability, PMF.uniformOfFintype_apply]
  have hn3 : (3 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast (show 3 ≤ n + 1 by omega)
  have hsmall : ((n + 1 : ℝ) ^ 1)⁻¹ ≤ 1 / 3 := by
    rw [pow_one, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hn3
  linarith

/-! ### Client checks of the public implication theorems -/

example {f : AuxInputFamily} (hf : IsAIOWF f) : IsDistAIOWF f :=
  hf.isDistAIOWF

example {G : AuxInputFamily} (hG : IsAIPRG G)
    (hsq : ∀ k, (G.inputLen k) ^ 2 < G.outputLen k) : IsAIOWF G :=
  hG.isAIOWF_of_sq_lt hsq

example (h : ExistsAIPRG) : ∃ f : AuxInputFamily, IsAIOWF f :=
  h.exists_aiOWF

example {f : List Bool → List Bool} {len : ℕ → ℕ}
    (hf : OneWay f) (hlen : ∀ x, (f x).length = len x.length) :
    ∃ F : AuxInputFamily, IsAIOWF F :=
  hf.isIoOWF.exists_aiOWF hlen

example {G : List Bool → List Bool} {len : ℕ → ℕ} (hG : PseudorandomGenerator G len) :
    ∃ F : AuxInputFamily, IsAIPRG F :=
  hG.isIoPRG.exists_aiPRG

example {f : List Bool → List Bool → Bool} (hf : IsIoPRF f) :
    ∃ F : AuxInputPRFFamily, IsAIPRF F :=
  hf.exists_aiPRF

end CslibFrontierTests.Crypto.AuxiliaryInputBlumGoldwasser
