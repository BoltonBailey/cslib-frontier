/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.KeyDerivation.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.KDF.KeySchedule
import CslibFrontier.Probability.BitString.LinearHash

/-!
# Checked tests for concrete KDF and key-schedule interfaces

Standalone private regression suite (`0` `public import`s, `0` exported user declarations)
exercising `KeyDerivation.indistinguishableWithin_extractorKDF` and
`KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le` on a concrete growing
two-universal linear-hash family (`4 * (n + 1) → n + 1` bits via
`BitString.LinearHash.isTwoUniversal_flat` with `Side := fun _ => ℕ`) in the `< 1` regime and
its asymptotic bridge, together with an external-`module` usability check for
`Cslib.Crypto.KDF` (`KeySchedule.lean`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteKdfRo

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

private noncomputable def lhlSeed (n : ℕ) : PMF (BitString ((n + 1) * (4 * (n + 1)))) :=
  PMF.uniformOfFintype _

private def lhlHash (n : ℕ) (seed : BitString ((n + 1) * (4 * (n + 1))))
    (x : BitString (4 * (n + 1))) : BitString (n + 1) :=
  BitString.LinearHash.hash (BitString.blocksEquiv (m := n + 1) (k := 4 * (n + 1)) seed) x

private noncomputable def lhlSample (n : ℕ) :
    PMF (KeyDerivation.ExtractorSample ℕ (BitString (4 * (n + 1)))
      (BitString ((n + 1) * (4 * (n + 1))))) :=
  KeyDerivation.extractorSample (PMF.pure n)
    (fun _ => PMF.uniformOfFintype (BitString (4 * (n + 1)))) (lhlSeed n)

private theorem isSource_lhlInput (n : ℕ) :
    PMF.IsSource (PMF.uniformOfFintype (BitString (4 * (n + 1)))) (4 * (n + 1) : ℕ) 0 := by
  rw [PMF.isSource_zero_iff, PMF.minEntropy_uniformOfFintype]
  have hcard : (Fintype.card (BitString (4 * (n + 1))) : ℝ) = (2 : ℝ) ^ (4 * (n + 1)) := by
    simp [BitString]
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

example :
    Game.IndistinguishableWithin
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.realOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.idealOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => (1 : ℝ≥0) / 2 ^ (n + 2)) ∧
    Game.Indistinguishable
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.realOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.idealOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
      (fun _ => True) := by
  have hk : ∀ n : ℕ, Real.logb 2 (Fintype.card (BitString (n + 1))) +
      2 * Real.logb 2 (((1 : ℝ≥0) / 2 ^ (n + 1) : ℝ≥0) : ℝ)⁻¹ ≤ (4 * (n + 1) : ℕ) := by
    intro n
    have hcard : (Fintype.card (BitString (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [BitString]
    have hinv : (((1 : ℝ≥0) / 2 ^ (n + 1) : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ) ^ (n + 1) := by
      rw [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_inv]
    rw [hcard, hinv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    linarith
  have hconc :
      Game.IndistinguishableWithin
        (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool)
            n =>
          KeyDerivation.realOutput (lhlSample n)
            (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
        (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool)
            n =>
          KeyDerivation.idealOutput (lhlSample n)
            (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
        (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun n _ => (1 : ℝ≥0) / 2 ^ (n + 2)) :=
    (KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le
      (Side := fun _ => ℕ) (fun n => PMF.pure n)
      (fun n _ => PMF.uniformOfFintype (BitString (4 * (n + 1))))
      lhlSeed lhlHash (fun n => BitString.LinearHash.isTwoUniversal_flat (4 * (n + 1)) (n + 1))
      (fun n => (4 * (n + 1) : ℕ)) (fun _ => 0) (fun n => (1 : ℝ≥0) / 2 ^ (n + 1))
      (fun _ => by positivity) (fun n _ _ => isSource_lhlInput n) hk).mono
      fun n _ => by
        rw [zero_add, div_div, ← pow_succ]
  refine ⟨hconc, hconc.indistinguishable (fun _ => True)
    (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩) ?_⟩
  intro _ _
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  gcongr
  · exact one_le_two
  · omega

example (n : ℕ) :
    Game.advantage
      (KeyDerivation.realOutput (lhlSample n)
        (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input)
        (fun _ z => PMF.pure (z ⟨0, Nat.succ_pos n⟩)))
      (KeyDerivation.idealOutput (lhlSample n)
        (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1)))
        (fun _ z => PMF.pure (z ⟨0, Nat.succ_pos n⟩))) < 1 := by
  have hle := KeyDerivation.indistinguishableWithin_extractorKDF
    (Side := fun _ => ℕ) (fun m => PMF.pure m)
    (fun m _ => PMF.uniformOfFintype (BitString (4 * (m + 1))))
    lhlSeed lhlHash (fun m => BitString.LinearHash.isTwoUniversal_flat (4 * (m + 1)) (m + 1))
    (fun m => (4 * (m + 1) : ℕ)) (fun _ => 0) (fun m _ _ => isSource_lhlInput m)
    n () (fun _ _ z => PMF.pure (z ⟨0, Nat.succ_pos _⟩)) trivial
  refine hle.trans_lt ?_
  dsimp only
  rw [zero_add, ← NNReal.coe_lt_coe]
  have hlt1 : Real.sqrt ((Fintype.card (BitString (n + 1)) : ℝ) * 2 ^ (-(4 * (n + 1) : ℕ) : ℝ)) <
      2 := by
    have hcard : (Fintype.card (BitString (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [BitString]
    have hle1 : (Fintype.card (BitString (n + 1)) : ℝ) * 2 ^ (-(4 * (n + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [hcard, ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_add two_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      push_cast
      linarith
    exact (Real.sqrt_le_one.mpr hle1).trans_lt (by norm_num)
  have hnn : 0 ≤ Real.sqrt ((Fintype.card (BitString (n + 1)) : ℝ) *
      2 ^ (-(4 * (n + 1) : ℕ) : ℝ)) / 2 := by positivity
  rw [Real.coe_toNNReal _ hnn, NNReal.coe_one]
  linarith

example {Out IKM PRK Info : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype PRK] [Nonempty PRK]
    [Fintype Info] [DecidableEq Info]
    (kdf : KDF.ExtractAndExpand Out IKM PRK Info Out)
    (spec : KDF.KeyScheduleSpec Out IKM Info 2 1)
    (hmode0 : spec.mode 0 = .second) (hmode1 : spec.mode 1 = .first)
    (hTags : spec.StageTagsInjective)
    (D : (Fin 2 → Fin 1 → Out) → ProbComp Bool)
    {εExt₁ εExt₂ εExp : ℝ≥0}
    (hExt₁ : ∀ A : PRF.Adversary IKM PRK, A.IsQueryBounded 1 →
      PRF.advantage kdf.extract A ≤ εExt₁)
    (hExt₂ : ∀ A : PRF.Adversary Out PRK, A.IsQueryBounded 1 →
      KDF.dualPRFSecondAdv kdf.extract A ≤ εExt₂)
    (hExp : ∀ A : PRF.Adversary Info Out, A.IsQueryBounded 2 →
      PRF.advantage kdf.expand A ≤ εExp)
    (initSalt : Out) (fixedIkm₀ fixedIkm₁ : IKM) (mode0 : KDF.DualPRFMode)
    (sharedTag stage1Export stage1Chain : Info) :
    KDF.keyScheduleIdealGame D =
      ProbComp.eval (do let outs ← ProbComp.uniform (Fin 2 → Fin 1 → Out); D outs) ∧
    KDF.keyScheduleRealGame kdf spec D =
      ProbComp.eval (do
        let ikm₀ ← ProbComp.uniform IKM
        let prk₀ := kdf.extract spec.initSalt ikm₀
        let outs₁ := Function.update (fun _ _ => spec.initSalt) 0 fun j =>
          kdf.expand prk₀ (spec.exportTag 0 j)
        let prk₁ := kdf.extract (kdf.expand prk₀ (spec.chainTag 0)) (spec.fixedIkm 1)
        D (Function.update outs₁ 1 fun j => kdf.expand prk₁ (spec.exportTag 1 j))) ∧
    Game.advantage (KDF.keyScheduleRealGame kdf spec D) (KDF.keyScheduleIdealGame D) ≤
      εExt₁ + εExt₂ + 2 * εExp ∧
    ¬ (KDF.collidingScheduleSpec initSalt fixedIkm₀ mode0).StageTagsInjective ∧
    ¬ (KDF.collidingChainScheduleSpec initSalt fixedIkm₀ fixedIkm₁ mode0
        sharedTag stage1Export stage1Chain).StageTagsInjective := by
  have hreal :
      KDF.keyScheduleRealGame kdf spec D =
        ProbComp.eval (do
          let ikm₀ ← ProbComp.uniform IKM
          let prk₀ := kdf.extract spec.initSalt ikm₀
          let outs₁ := Function.update (fun _ _ => spec.initSalt) 0 fun j =>
            kdf.expand prk₀ (spec.exportTag 0 j)
          let prk₁ := kdf.extract (kdf.expand prk₀ (spec.chainTag 0)) (spec.fixedIkm 1)
          D (Function.update outs₁ 1 fun j => kdf.expand prk₁ (spec.exportTag 1 j))) := by
    have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨0 + 1, by decide⟩ : Fin 2) = 1 := rfl
    simp only [KDF.keyScheduleRealGame, KDF.keyScheduleRealExperiment, KDF.keyScheduleRealOutputs,
      KDF.KeyScheduleSpec.initSaltComp, KDF.runRealStages, show (0 : ℕ) < 2 by decide,
      show (1 : ℕ) < 2 by decide, ↓reduceDIte, h0, h1, hmode0, hmode1, pure_bind, bind_assoc]
  have hF1 : Finset.univ.filter (fun i : Fin 2 => spec.mode i = .first) = {1} := by
    ext i
    fin_cases i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.zero_eta, Fin.mk_one, hmode0, hmode1, reduceCtorEq, Fin.reduceEq]
  have hF2 : Finset.univ.filter (fun i : Fin 2 => spec.mode i = .second) = {0} := by
    ext i
    fin_cases i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.zero_eta, Fin.mk_one, hmode0, hmode1, reduceCtorEq, Fin.reduceEq]
  have hadv :
      Game.advantage (KDF.keyScheduleRealGame kdf spec D) (KDF.keyScheduleIdealGame D) ≤
        εExt₁ + εExt₂ + 2 * εExp := by
    have hbound := KDF.keySchedule_advantage_le_count_mul kdf spec D hTags
    simp only [hF1, hF2, Finset.card_singleton, Finset.sup_singleton, Nat.cast_one,
      one_mul] at hbound
    refine hbound.trans (add_le_add (add_le_add ?_ ?_)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · simp only [KDF.extractStageAdv, hmode1]
      exact hExt₁ _ (KDF.isQueryBounded_extractFirstReduction kdf spec D 1)
    · simp only [KDF.extractStageAdv, hmode0]
      exact hExt₂ _ (KDF.isQueryBounded_extractSecondReduction kdf spec D 0)
    · exact Finset.sup_le fun i _ => by
        simp only [KDF.expandStageAdv]
        exact hExp _ (KDF.isQueryBounded_expandReduction kdf spec D i)
  exact ⟨rfl, hreal, hadv,
    fun h => (by decide : (some (0 : Fin 2)) ≠ some 1) (h 0 rfl),
    fun h => Option.some_ne_none 0 (h 0 rfl)⟩

end CslibFrontierTests.Crypto.ConcreteKdfRo
