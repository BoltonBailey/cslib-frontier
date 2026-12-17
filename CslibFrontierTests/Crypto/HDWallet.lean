/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.HDWallet.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests and External `module` Client for Additive HD Key Derivation

Executable `decide` checks, negative boundary witnesses, exact concrete `ZMod 7` random-oracle
probability evaluations, and temporary external `module` usability client checks (without
`import all`) exercising `CslibFrontier.Crypto.Protocols.HDWallet` and
`CslibFrontier.Crypto.Protocols.HDWallet.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HDWallet

open Cslib Probability Cslib.Crypto.Protocols.HDWallet
open scoped NNReal

private def sampleTweak (pk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨pk + (cc : ZMod 7) + (i : ZMod 7) + 1, cc + i + 1⟩

private def sampleHardTweak (sk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨sk * 2 + (cc : ZMod 7) + (i : ZMod 7) + 3, cc * 3 + i + 7⟩

private def rootXprv : ExtPrivKey 7 ℕ := ⟨4, 10⟩
private def gen7 : ZMod 7 := 3

/-- Executable `decide` check for concrete mixed-path chain-code derivation. -/
example :
    (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
      [.normal 1, .hardened 2, .normal 4]).chainCode = 50 := by
  decide

/-- Negative boundaries: wrong chain code, wrong index, degenerate `g = 0` collision, composite
`ZMod 6` subgroup collapse, and unhardened suffix recovery after a mixed prefix (`midXprv ≠
rootXprv`). -/
example :
    recoverParentXprv sampleTweak ⟨(toExtPubKey gen7 rootXprv).pk, 99⟩ 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 3
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      (toExtPubKey (q := 7) (0 : ZMod 7) ⟨1, 10⟩ = toExtPubKey (q := 7) (0 : ZMod 7) ⟨5, 10⟩ ∧
        (⟨1, 10⟩ : ExtPrivKey 7 ℕ) ≠ ⟨5, 10⟩) ∧
      (toExtPubKey (q := 6) (3 : ZMod 6) ⟨1, 5⟩ = toExtPubKey (q := 6) (3 : ZMod 6) ⟨3, 5⟩ ∧
        (⟨1, 5⟩ : ExtPrivKey 6 ℕ) ≠ ⟨3, 5⟩) ∧
      (let midXprv := deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2]
        let fullPath := [.normal 1, .hardened 2, .normal 4]
        recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 midXprv) [4]
            (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv fullPath).sk = midXprv ∧
          midXprv ≠ rootXprv) := by
  simp only [ne_eq, ExtPrivKey.ext_iff, ExtPubKey.ext_iff]
  decide

/-- Negative boundary for raw concatenation vs self-delimiting padding: raw concatenation collides
(`[true] ++ [false, true] = [true, false] ++ [true]`), while `hdPRFInput` keeps them distinct. -/
example :
    [true] ++ [false, true] = [true, false] ++ [true] ∧
      hdPRFInput 3 [true] [false, true] ≠ hdPRFInput 3 [true, false] [true] ∧
      (hdPRFInput 3 [true, false] [true]).length = 8 := by
  decide

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedPredictGame` and
`hardenedPredictHitGame`: a querying adversary achieves `predict = 1` and `hit = 1`. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv1 : ExtPubKey (ZMod 7) Unit → ZMod 7 →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub idx => do
        let out ← ProbOracleComp.query ⟨4, (), idx⟩
        return xpub.pk + out.delta • gen7
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1)) = 1 ∧
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1)) = 1 := by
  classical
  intro xprv7 adv1
  refine ⟨?_, ?_⟩
  · have hev : ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictGame, adv1, xprv7, toExtPubKey, ckdPrivHardened,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        add_smul, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev
  · have hev : ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictHitGame, adv1, xprv7,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        List.nil_append, List.map_cons, List.mem_cons, true_or, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev

/-- Exact concrete hit-event evaluation over `ZMod 7` for `hardenedSiblingPredictHitGame`: a
non-querying adversary achieves `hit = 0`. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub _ _ _ => pure xpub.pk
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictHitGame gen7 xprv7 0 1 adv2)) = 0 := by
  classical
  intro xprv7 adv2
  refine Crypto.Game.succProbability_eq_zero_iff.mpr ?_
  simp only [hardenedSiblingPredictHitGame, adv2, xprv7,
    ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, List.map_nil, List.not_mem_nil, decide_false, PMF.bind_const]

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedSiblingPredictGame`: a
non-querying adversary achieves `predict = 1 / 7`, matching the `hit + 1 / q` bound with
equality. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub _ _ _ => pure xpub.pk
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2)) = 1 / 7 := by
  classical
  intro xprv7 adv2
  have hiff (v : TweakOut 7 Unit) :
      ((4 : ZMod 7) • gen7 = (4 + v.delta) • gen7) ↔ v = ⟨0, ()⟩ := by
    rcases v with ⟨d, ⟨⟩⟩
    simp only [TweakOut.mk.injEq, and_true]
    revert d
    decide
  rw [Crypto.Game.succProbability_eq_iff_apply_true_eq]
  have hsub : ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2) =
      (PMF.uniformOfFintype (TweakOut 7 Unit)).bind fun v => PMF.pure (decide (v = ⟨0, ()⟩)) := by
    rw [← PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) ⟨4, (), 1⟩, PMF.bind_map]
    simp only [hardenedSiblingPredictGame, adv2, xprv7, toExtPubKey, ckdPrivHardened,
      ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def]
    refine congrArg₂ PMF.bind
      (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      (funext fun H => congrArg PMF.pure (decide_eq_decide.mpr (hiff (H ⟨4, (), 1⟩))))
  have hcard : Fintype.card (TweakOut 7 Unit) = 7 := by decide
  rw [hsub, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, hcard]
  simp [one_div]

/-- External `module` usability client for composite-order hardened ROM bounds (`ZMod 6` with
generator `1`, which does not satisfy `Fact (Nat.Prime 6)`): a non-querying adversary succeeds
with probability at most `1 / 6`. -/
example :
    let xprv6 : ExtPrivKey 6 Unit := ⟨2, ()⟩
    let adv0 : ExtPubKey (ZMod 6) Unit → ZMod 6 →
        ProbOracleComp (fun _ : HardQuery 6 Unit (ZMod 6) => TweakOut 6 Unit) (ZMod 6) :=
      fun xpub _ => pure xpub.pk
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame (1 : ZMod 6) xprv6 1 adv0)) ≤
      1 / 6 := by
  classical
  intro xprv6 adv0
  have hhit : Crypto.Game.succProbability
      (ProbComp.eval (hardenedPredictHitGame (1 : ZMod 6) xprv6 1 adv0)) = 0 := by
    refine Crypto.Game.succProbability_eq_zero_iff.mpr ?_
    simp only [hardenedPredictHitGame, adv0, xprv6, ProbOracleComp.runLog,
      ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, List.map_nil, List.not_mem_nil, decide_false, PMF.bind_const]
  have hbound := succProbability_hardenedPredict_le_hit (1 : ZMod 6)
    (fun a b h => by simpa using h) xprv6 1 adv0
  simpa only [hhit, zero_add, Nat.cast_ofNat] using hbound

/-- External `module` usability client exercising the public `MultiChildPRF` surface without
`import all`: certifies `IsOraclePPT` for the non-exposed reduction `hdToPRFDistinguisher` via
`isOraclePPT_hdToPRFDistinguisher` and applies `advantage_hdMultiChild_le` in `ℝ≥0` to a concrete
zero-length family (`0 ≤ n + n` strictly exercising the weakened `≤` length hypothesis). -/
example (F : Crypto.PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound : ℕ → ℕ)
    (hdesc : Turing.MultiTapeTM.ComputableInPolyTime desc
      Turing.MultiTapeTM.encUnary F.encDesc)
    (hbound_pt : Turing.MultiTapeTM.ComputableInPolyTime bound
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (n : ℕ) (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n) :
    let indices : ∀ _ : ℕ, Fin 1 ↪ BitString 1 :=
      fun _ => ⟨fun _ _ => false, fun i j _ => Subsingleton.elim i j⟩
    let A : Crypto.Distinguisher := fun _ w => pure (w.headD false)
    let family : List Bool → List Bool → List Bool := fun _ _ => []
    IsOraclePPT Turing.MultiTapeTM.encBool
        (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) ∧
      Crypto.Game.advantage
        (Crypto.distinguishingGame
          (hdRealChildren F desc bound id (fun _ => 1) (fun _ => 1) family indices n) (A n))
        (Crypto.distinguishingGame (hdIdealChildren F desc id (fun _ => 1) n) (A n)) ≤
        Crypto.Game.advantage
          (ProbComp.eval (Crypto.prfRealGame (fun m => (2 * bound m + 1) + 1) family
            (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) n))
          (ProbComp.eval (Crypto.prfIdealGame (fun m => (2 * bound m + 1) + 1)
            (fun m => m + m)
            (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) n)) +
        (1 : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ n) := by
  intro indices A family
  have hidx_pt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun m => List.ofFn fun i : Fin 1 => List.ofFn (indices m i))
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    have hconst : (fun m : ℕ => List.ofFn fun i : Fin 1 => List.ofFn (indices m i)) =
        fun _ => [[false]] := rfl
    rw [hconst]
    exact Turing.MultiTapeTM.ComputableInPolyTime.const [[false]]
  have hA : IsPPT Turing.MultiTapeTM.encBool A := by
    unfold A
    realize_ppt
  refine ⟨isOraclePPT_hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A
      hdesc hbound_pt (by realize_ppt) (by realize_ppt) hidx_pt hA, ?_⟩
  simpa only [Nat.cast_one, id_eq] using
    advantage_hdMultiChild_le F desc bound id id (fun _ => 1) (fun _ => 1) family indices A n
      hbound fun _ _ _ _ => Nat.zero_le _

/-! ## Concrete Security, Time Compilation, and Separations -/

private def hdTest3 : ℕ → ℕ := fun _ => 3
private def hdTest4 : ℕ → ℕ := fun _ => 4
private def hdTest1 : ℕ → ℕ := fun _ => 1

private def hdTestIdx1 : ∀ _ : ℕ, Fin 1 ↪ BitString 1 :=
  fun _ => ⟨fun _ _ => false, fun i j _ => Subsingleton.elim i j⟩

private theorem computableInPolyTime_hdTestIdx1 :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun m => List.ofFn fun i : Fin 1 => List.ofFn (hdTestIdx1 m i))
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  rw [show (fun m => List.ofFn fun i : Fin 1 => List.ofFn (hdTestIdx1 m i)) =
    fun _ => [[false]] from rfl]
  exact Turing.MultiTapeTM.ComputableInPolyTime.const [[false]]

-- Concrete `ZMod 7` `0`-query hardened ROM bounds, `constPkHardAdv` witness, and `SuccWithin`
-- refutation (including the non-injective `g = 0` boundary).
example :
    let xprv : ExtPrivKey 7 Bool := ⟨4, false⟩
    let cAdv := constPkHardAdv (q := 7) (G := ZMod 7) (C := Bool) (Idx := Bool)
    let zAdv : ExtPubKey (ZMod 7) Bool → Bool →
        ProbOracleComp (fun _ : HardQuery 7 Bool Bool => TweakOut 7 Bool) (ZMod 7) :=
      fun _ _ => pure 0
    let szAdv : ExtPubKey (ZMod 7) Bool → Bool → Bool → ExtPrivKey 7 Bool →
        ProbOracleComp (fun _ : HardQuery 7 Bool Bool => TweakOut 7 Bool) (ZMod 7) :=
      fun _ _ _ _ => pure 0
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedPredictGame (1 : ZMod 7) xprv false zAdv)) ≤ 1 / 7 ∧
      Crypto.Game.succProbability
          (ProbComp.eval (hardenedSiblingPredictGame (1 : ZMod 7) xprv false true szAdv)) ≤
          1 / 7 ∧
      Crypto.Game.succProbability
          (ProbComp.eval (hardenedPredictGame (1 : ZMod 7) xprv false cAdv)) = 1 / 7 ∧
      ¬ Crypto.Game.SuccWithin
          (fun (A : ℕ → ExtPubKey (ZMod 7) Bool → Bool →
            ProbOracleComp (fun _ : HardQuery 7 Bool Bool => TweakOut 7 Bool) (ZMod 7)) m =>
            ProbComp.eval (hardenedPredictGame (0 : ZMod 7) xprv false (A m)))
          (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound)
          (fun _ _ => (1 / 14 : ℝ≥0)) := by
  have hinj : Function.Injective fun s : ZMod 7 => s • (1 : ZMod 7) := fun _ _ h => by simpa using h
  refine ⟨succProbability_hardenedPredict_zeroQuery_le 1 hinj _ false _
      (OracleComp.IsCostBounded.pure _ 0),
    succProbability_hardenedSiblingPredict_zeroQuery_le 1 hinj _ Bool.false_ne_true _
      (fun _ => OracleComp.IsCostBounded.pure _ 0),
    succProbability_hardenedPredict_constPkHardAdv_eq 1 hinj _ false,
    not_hardenedPredict_queryBounded_succWithin_of_lt 0 _ false (n := 0) (Q := 0) (by norm_num)⟩

-- Concrete `ZMod 7` `1`-query `dlogHardAdv` break and `Game.SuccWithin` refutation (including the
-- non-injective `g = 0` boundary).
example :
    let xprv : ExtPrivKey 7 Bool := ⟨4, false⟩
    let dAdv := dlogHardAdv (q := 7) (C := Bool) (Idx := Bool) (1 : ZMod 7)
    (dAdv (toExtPubKey (1 : ZMod 7) xprv) false).IsQueryBounded 1 ∧
      Crypto.Game.succProbability
          (ProbComp.eval (hardenedPredictGame (1 : ZMod 7) xprv false dAdv)) = 1 ∧
      ¬ Crypto.Game.SuccWithin
          (fun (A : ℕ → ExtPubKey (ZMod 7) Bool → Bool →
            ProbOracleComp (fun _ : HardQuery 7 Bool Bool => TweakOut 7 Bool) (ZMod 7)) m =>
            ProbComp.eval (hardenedPredictGame (0 : ZMod 7) xprv false (A m)))
          (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound)
          (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hinj : Function.Injective fun s : ZMod 7 => s • (1 : ZMod 7) := fun _ _ h => by simpa using h
  exact ⟨isQueryBounded_dlogHardAdv 1 _ _,
    succProbability_hardenedPredict_dlogHardAdv_eq_one 1 hinj _ false,
    not_hardenedPredict_queryBounded_succWithin_of_lt_one 0 _ false (n := 0) (Q := 1) le_rfl
      (by norm_num)⟩

-- Concrete `PrimeFieldGroups.primeFields` halting runtime compilation for a concrete distinguisher
-- and non-trivial (`7 / 16 < 1`) multi-child bound at `n = 8` via `List.zipWith xor`.
example (A : Crypto.Distinguisher) :
    let d7 : PrimeFieldGroups.PrimeDesc := ⟨7, by decide⟩
    let desc : ℕ → PrimeFieldGroups.primeFields.Desc := fun _ => d7
    let A₀ : Crypto.Distinguisher := fun _ w => pure (w.headD false)
    (∃ TA : ℕ → ℕ → ℕ, ∃ overhead outBound : ℕ → ℕ,
      PolynomiallyBounded overhead ∧ PolynomiallyBounded outBound ∧
        ComputesOracleInTime Turing.MultiTapeTM.encBool
          (fun n m => overhead (n + m) + ControlTime.stepEnvelope (TA n) (outBound n))
          (hdToPRFDistinguisher PrimeFieldGroups.primeFields desc hdTest3 hdTest4 hdTest4
            hdTest1 hdTest1 hdTestIdx1 A₀)) ∧
      Crypto.Game.advantage
        (Crypto.distinguishingGame (hdRealChildren PrimeFieldGroups.primeFields desc hdTest3
          hdTest4 hdTest1 hdTest1 (List.zipWith xor) hdTestIdx1 8) (A 8))
        (Crypto.distinguishingGame (hdIdealChildren PrimeFieldGroups.primeFields desc hdTest4
          hdTest1 8) (A 8)) ≤ 7 / 16 := by
  intro d7 desc A₀
  have hdesc : Turing.MultiTapeTM.ComputableInPolyTime desc Turing.MultiTapeTM.encUnary
      PrimeFieldGroups.primeFields.encDesc :=
    Turing.MultiTapeTM.ComputableInPolyTime.const d7
  have hA₀ : IsPPT Turing.MultiTapeTM.encBool A₀ := by
    unfold A₀
    realize_ppt
  obtain ⟨TA, _, hTA⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hA₀
  obtain ⟨ov, ob, hov, hob, hcomp⟩ := exists_computesOracleInTime_hdToPRFDistinguisher
    PrimeFieldGroups.primeFields desc hdTest3 hdTest4 hdTest4 hdTest1 hdTest1 hdTestIdx1 hdesc
    (Turing.MultiTapeTM.ComputableInPolyTime.const 3)
    (Turing.MultiTapeTM.ComputableInPolyTime.const 4)
    (Turing.MultiTapeTM.ComputableInPolyTime.const 4) computableInPolyTime_hdTestIdx1
  refine ⟨⟨TA, ov, ob, hov, hob, hcomp A₀ TA hTA⟩, ?_⟩
  have hb : ∀ x : PrimeFieldGroups.primeFields.Carrier d7,
      (PrimeFieldGroups.primeFields.encode d7 x).length ≤ 3 := fun x => by
    let x' : ZMod d7.val := x
    have hsz : x'.val.size ≤ 3 :=
      Nat.size_le.mpr (lt_of_lt_of_le (ZMod.val_lt x') (by norm_num [d7]))
    simpa [PrimeFieldGroups.primeFields, x', Nat.size_eq_bits_len] using hsz
  have hl : ∀ key query : List Bool, key.length = 8 → query.length = (2 * 3 + 1) + 1 →
      (List.zipWith xor key query).length ≤ 4 + 4 := by
    intro key query hkey hq
    simp [hkey, hq]
  have hAdv := advantage_hdMultiChild_le PrimeFieldGroups.primeFields desc hdTest3 hdTest4
    hdTest4 hdTest1 hdTest1 (List.zipWith xor) hdTestIdx1 A 8 hb hl
  have hXor := Crypto.PRF.advantage_prf_zipWithXor_oneQuery_eq_zero
    (fun m => (2 * hdTest3 m + 1) + hdTest1 m) (n := 8) (by simp [hdTest3, hdTest1])
    (isQueryBounded_hdToPRFDistinguisher PrimeFieldGroups.primeFields desc hdTest3 hdTest4
      hdTest4 hdTest1 hdTest1 hdTestIdx1 A 8 [])
  have hIdeal : Crypto.prfIdealGame (fun m => (2 * hdTest3 m + 1) + hdTest1 m)
      (fun m => hdTest4 m + hdTest4 m)
      (hdToPRFDistinguisher PrimeFieldGroups.primeFields desc hdTest3 hdTest4 hdTest4 hdTest1
        hdTest1 hdTestIdx1 A) 8 =
      Crypto.prfIdealGame (fun m => (2 * hdTest3 m + 1) + hdTest1 m) id
        (hdToPRFDistinguisher PrimeFieldGroups.primeFields desc hdTest3 hdTest4 hdTest4 hdTest1
          hdTest1 hdTestIdx1 A) 8 := by
    simp only [Crypto.prfIdealGame, hdTest4, id_eq, Nat.reduceAdd]
    rfl
  rw [hIdeal, hXor, zero_add] at hAdv
  have hord : PrimeFieldGroups.primeFields.order (desc 8) = 7 := rfl
  have h1 : hdTest1 8 = 1 := rfl
  have h4 : hdTest4 8 = 4 := rfl
  rw [hord, h1, h4] at hAdv
  exact hAdv.trans_eq (by norm_num)

-- Concrete `PrimeFieldGroups.primeFields` zero-chain-code (`15 / 16` vs `1 / 2`) break.
example :
    let d7 : PrimeFieldGroups.PrimeDesc := ⟨7, by decide⟩
    let desc : ℕ → PrimeFieldGroups.primeFields.Desc := fun _ => d7
    let zeroFam : List Bool → List Bool → List Bool := fun _ _ => List.replicate 8 false
    Crypto.Game.advantage
        (Crypto.distinguishingGame (hdRealChildren PrimeFieldGroups.primeFields desc hdTest3
          hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 0) (hdZeroChainCodeDist 0))
        (Crypto.distinguishingGame (hdIdealChildren PrimeFieldGroups.primeFields desc hdTest4
          (fun _ => 1) 0) (hdZeroChainCodeDist 0)) = 15 / 16 ∧
      (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Crypto.Game.IndistinguishableWithin
            (fun A m => Crypto.distinguishingGame (hdRealChildren PrimeFieldGroups.primeFields desc
              hdTest3 hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 m) (A m))
            (fun A m => Crypto.distinguishingGame (hdIdealChildren PrimeFieldGroups.primeFields desc
              hdTest4 (fun _ => 1) m) (A m))
            Crypto.WithinDistinguisherControl (fun _ _ => 1 / 2)) ∧
      ¬ Crypto.ComputationallyIndistinguishable
          (hdRealChildren PrimeFieldGroups.primeFields desc hdTest3 hdTest4 (fun _ => 1)
            (fun _ => 1) zeroFam hdTestIdx1)
          (hdIdealChildren PrimeFieldGroups.primeFields desc hdTest4 (fun _ => 1)) := by
  intro d7 desc zeroFam
  have hzero : ∀ (n : ℕ) (key query : List Bool), key.length = n →
      List.drop 4 (zeroFam key query) = List.replicate 4 false := by
    intro _ _ _ _
    simp [zeroFam]
  obtain ⟨B, hB, hnot⟩ := not_hdRealChildren_controlWithin_zeroChainCode
  exact ⟨(advantage_hdZeroChainCodeDist_eq PrimeFieldGroups.primeFields desc hdTest3
      hdTest4 hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 0 le_rfl
      (hzero 0)).trans
      (by
        rw [show hdTest4 0 = 4 from rfl]
        refine NNReal.coe_injective ?_
        rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
        push_cast
        norm_num),
    ⟨B, hB, hnot PrimeFieldGroups.primeFields desc hdTest3 hdTest4 hdTest4
      (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 le_rfl (hzero 0) (by
        rw [show hdTest4 0 = 4 from rfl, lt_tsub_iff_right]
        norm_num)⟩,
    not_hdRealChildren_indistinguishable_zeroChainCode PrimeFieldGroups.primeFields desc
      hdTest3 hdTest4 hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1
      (Filter.Eventually.frequently (.of_forall fun n => ⟨le_rfl, by simp [hdTest4], hzero n⟩))⟩

-- Concrete `PrimeFieldGroups.primeFields` `tweakLen = 0` (`6 / 7` vs `0`) break.
example :
    let d7 : PrimeFieldGroups.PrimeDesc := ⟨7, by decide⟩
    let desc : ℕ → PrimeFieldGroups.primeFields.Desc := fun _ => d7
    let zeroFam : List Bool → List Bool → List Bool := fun _ _ => List.replicate 8 false
    Crypto.Game.advantage
        (Crypto.distinguishingGame (hdRealChildren PrimeFieldGroups.primeFields desc hdTest3
          (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 0) (hdTweakLenZeroDist 0))
        (Crypto.distinguishingGame (hdIdealChildren PrimeFieldGroups.primeFields desc hdTest4
          (fun _ => 1) 0) (hdTweakLenZeroDist 0)) = 6 / 7 ∧
      (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
        ¬ Crypto.Game.IndistinguishableWithin
            (fun A m => Crypto.distinguishingGame (hdRealChildren PrimeFieldGroups.primeFields desc
              hdTest3 (fun _ => 0) (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 m) (A m))
            (fun A m => Crypto.distinguishingGame (hdIdealChildren PrimeFieldGroups.primeFields desc
              hdTest4 (fun _ => 1) m) (A m))
            Crypto.WithinDistinguisherControl (fun _ _ => 0)) ∧
      ¬ Crypto.ComputationallyIndistinguishable
          (hdRealChildren PrimeFieldGroups.primeFields desc hdTest3 (fun _ => 0) (fun _ => 1)
            (fun _ => 1) zeroFam hdTestIdx1)
          (hdIdealChildren PrimeFieldGroups.primeFields desc hdTest4 (fun _ => 1)) := by
  intro d7 desc zeroFam
  obtain ⟨B, hB, hnot⟩ := not_hdRealChildren_controlWithin_tweakLenZero
  exact ⟨(advantage_hdTweakLenZeroDist_eq PrimeFieldGroups.primeFields desc hdTest3
      (fun _ => 0) hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 0 rfl le_rfl).trans
      (by
        dsimp only [desc]
        rw [show (d7 : ℕ) = 7 from rfl]
        refine NNReal.coe_injective ?_
        rw [NNReal.coe_sub (by
          rw [← NNReal.coe_le_coe]
          push_cast
          norm_num)]
        push_cast
        norm_num),
    ⟨B, hB, hnot PrimeFieldGroups.primeFields desc hdTest3 (fun _ => 0) hdTest4
      (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1 (n := 0) rfl le_rfl (by
        dsimp only [desc]
        rw [show (d7 : ℕ) = 7 from rfl, lt_tsub_iff_right]
        norm_num)⟩,
    not_hdRealChildren_indistinguishable_tweakLenZero PrimeFieldGroups.primeFields desc
      hdTest3 (fun _ => 0) hdTest4 (fun _ => 1) (fun _ => 1) zeroFam hdTestIdx1
      (Filter.Eventually.frequently (.of_forall fun _ => ⟨rfl, le_rfl⟩))⟩

end CslibFrontierTests.Crypto.HDWallet
