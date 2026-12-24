/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Crypto.Protocols.MPC.Malicious
public import CslibFrontier.Crypto.Protocols.MPC.BGW
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Tests and Separation Witnesses for Malicious MPC Taxonomy

Concrete finite witnesses exercising `Cslib.Crypto.Protocols.MPC.Malicious`:

1. **Non-vacuity of `PerfectMaliciousSecure .delivery`**: the canonical ideal-functionality
   execution model satisfies `PerfectMaliciousSecure .delivery` for any threshold `k`.
2. **Strict separation `fair` vs `delivery`**: a 2-party protocol permitting pre-evaluation abort
   satisfies `PerfectMaliciousSecure .fair 1` yet fails `StatisticallyMaliciousSecure .delivery 1 ε`
   for every `ε < 1`.
3. **Strict separation `withAbort` vs `fair`**: a 2-party coin-flip protocol where a corrupted
   party learns the uniform bit first and aborts iff the bit is `false` satisfies
   `PerfectMaliciousSecure .withAbort 1` yet fails `StatisticallyMaliciousSecure .fair 1 ε` for
   every `ε < 1 / 4` (tight, since aborting with probability `1 / 2` achieves `ε = 1 / 4`).
4. **Strict separation `statistical` vs `perfect`**: a protocol matching a constant functionality
   except with a `1 / 4` bit-flip error satisfies `StatisticallyMaliciousSecure .delivery 1 (1 / 4)`
   yet fails `PerfectMaliciousSecure .delivery 1`.
5. **Non-vacuity of computational vocabulary notions**: a leaky 2-party protocol that hands honest
   party `1`'s secret input bit to adversary `{0}` fails `ComputationallyMaliciousSecure .withAbort
   1` (`not_computationallyMaliciousSecure_leaky`) and `ComputationallyDetectableFairSecure 1`
   (`not_computationallyDetectableFairSecure_leaky`), witnessing nonvacuity for
   `manual/programs-crypto-and-probability/assumptions.md`.
6. **Detectable abort and passive BGW bridge**: checked `PerfectDetectableFairSecure 1` protocol
   and passive `PerfectMaliciousSecure .delivery 1` instantiation on `BGW.bgwSumProtocol` over
   `ZMod 5`.
7. **Honest-execution (`C = ∅`) delivery boundary**: a trivial `alwaysAbortModel` that never
   evaluates `xorFunc` and unconditionally aborts (including when `C = ∅`) fails
   `StatisticallyMaliciousSecure g k ε` (for every `g`, `k`, `ε < 1`), `PerfectMaliciousSecure g k`,
   and `ComputationallyMaliciousSecure g k`.
8. **Honest-party unanimity (`ExecutionOutcome.IsUnanimous`) vs. fairness**: `unfairCoinModel`
   satisfies `o.IsUnanimous` on every supported outcome despite failing `.fair` for every
   `ε < 1 / 4`, while on `Fin 3` a unanimous abort passes `IsUnanimous` and a selective abort
   fails `IsUnanimous`.
-/

public section

namespace CslibFrontierTests.Crypto.MaliciousMPC

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Non-vacuity: canonical ideal delivery model -/

/-- A 2-party XOR functionality mapping `none` (`⊥`) to `false`. -/
noncomputable abbrev xorFunc : OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun x _ =>
    Bool.xor ((x 0).getD false) ((x 1).getD false)

/-- Real model executing `xorFunc` directly with honest-party delivery. -/
noncomputable abbrev idealXorRealModel : RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv C := ((i : C) → Bool) → (i : C) → Option Bool
  baseline _ := default
  AdvOut {C} _ := (i : C) → Bool
  exec {C} A t :=
    (xorFunc (patchOptInput C t (A fun i => t i.val))).map fun y =>
      ⟨fun i _ => some (y i), fun i => y i.val⟩

theorem perfectMaliciousSecure_idealXorRealModel :
    PerfectMaliciousSecure .delivery 2 idealXorRealModel xorFunc := by
  intro C _ A
  refine ⟨⟨PUnit, fun tC => PMF.pure (A tC, PUnit.unit), fun _ yC => PMF.pure yC⟩, fun t => ?_⟩
  simp only [idealXorRealModel, idealExec, idealDelivery, PMF.pure_bind, PMF.pure_map]
  rfl

/-! ### 2. Strict separation: `fair` does not imply `delivery` -/

/-- A 2-party protocol where a nonempty corrupted coalition `C` may choose to abort before
evaluation (no party learns anything); when `C = ∅`, honest parties always receive `xorFunc`'s
outputs. -/
noncomputable abbrev fairAbortModel : RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  baseline _ := default
  AdvOut _ := PUnit
  exec {C} A t :=
    if C.Nonempty ∧ A then
      PMF.pure ⟨fun _ _ => none, PUnit.unit⟩
    else
      (xorFunc fun i => some (t i)).map fun y => ⟨fun i _ => some (y i), PUnit.unit⟩

theorem perfectMaliciousSecure_fair_fairAbortModel :
    PerfectMaliciousSecure .fair 1 fairAbortModel xorFunc := by
  intro C _ A
  let S : FairSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) C PUnit :=
    { AbortState := PUnit
      DeliverState := PUnit
      chooseAction := fun tC =>
        PMF.pure (if C.Nonempty ∧ A then .inl PUnit.unit
          else .inr (fun i => some (tC i), PUnit.unit))
      abort_nonempty := fun _ _ h => by
        simp only [PMF.mem_support_pure_iff] at h
        split_ifs at h with hCA
        exact hCA.1
      finishAbort := fun _ => PMF.pure PUnit.unit
      finishDeliver := fun _ _ => PMF.pure PUnit.unit }
  refine ⟨S, fun t => ?_⟩
  by_cases hCA : C.Nonempty ∧ A
  · simp only [fairAbortModel, hCA.1, hCA.2, and_self, ↓reduceIte, idealExec, idealFair, S,
      PMF.pure_bind, PMF.pure_map]
  · simp only [fairAbortModel, hCA, ↓reduceIte, idealExec, idealFair, S, PMF.pure_bind,
      patchOptInput_some_self, PMF.pure_map]
    rfl

theorem not_statisticallyMaliciousSecure_delivery_fairAbortModel {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ StatisticallyMaliciousSecure .delivery 1 ε fairAbortModel xorFunc := by
  intro hsec
  have hprob := hsec.prob_not_delivered_le (C := {0}) (by simp) true (fun _ => false)
  have h1 : (fairAbortModel.exec (C := {0}) true (fun _ => false)).toOuterMeasure
      {o | ¬ o.Delivered} = 1 := by
    have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    simp only [fairAbortModel, hne, and_self, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
    have hnot : ¬ (ExecutionOutcome.mk (Out := fun _ => Bool) (C := ({0} : Finset (Fin 2)))
        (fun _ _ => none) PUnit.unit).Delivered := by
      intro hd
      have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simpa using hd 1 h10
    simp [hnot]
  rw [h1] at hprob
  exact hε.not_ge hprob

/-! ### 3. Strict separation: `withAbort` does not imply `fair` -/

/-- Unbiased 2-party coin-flipping functionality ignoring inputs. -/
noncomputable abbrev coinFlipFunc : OptFunctionality (Fin 2) (fun _ => PUnit) (fun _ => Bool) :=
  fun _ => (PMF.uniformOfFintype Bool).map fun b _ => b

/-- Unfair 2-party coin-flip protocol: whenever a nonempty coalition `C` is corrupted, the
adversary learns the unbiased coin `b` first, outputs `b`, and delivers `some true` to honest
parties when `b = true` while aborting (`none`) when `b = false`. When `C = ∅`, honest parties
receive `some b`. -/
noncomputable abbrev unfairCoinModel :
    RealModel.{0, 0} (Fin 2) (fun _ => PUnit) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := default
  AdvOut _ := Bool
  exec {C} _ _ :=
    if C.Nonempty then
      (PMF.uniformOfFintype Bool).map fun b =>
        ⟨fun _ _ => if b then some true else none, b⟩
    else
      (PMF.uniformOfFintype Bool).map fun b =>
        ⟨fun _ _ => some b, false⟩

theorem perfectMaliciousSecure_withAbort_unfairCoinModel :
    PerfectMaliciousSecure .withAbort 1 unfairCoinModel coinFlipFunc := by
  intro C _ _
  by_cases hC : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hC
    have hne : C.Nonempty := ⟨c₀, hc₀⟩
    refine ⟨⟨PUnit, fun _ => PMF.pure (fun _ => some PUnit.unit, PUnit.unit),
      fun _ yC => PMF.pure (fun _ _ => yC ⟨c₀, hc₀⟩, yC ⟨c₀, hc₀⟩)⟩, fun t => ?_⟩
    simp only [unfairCoinModel, hne, ↓reduceIte, idealExec, idealWithAbort, coinFlipFunc,
      PMF.pure_bind, PMF.bind_map, PMF.pure_map]
    change (PMF.uniformOfFintype Bool).map _ = (PMF.uniformOfFintype Bool).map _
    congr 1
    funext b
    ext i hi <;> cases b <;> rfl
  · refine ⟨⟨PUnit, fun _ => PMF.pure (fun _ => some PUnit.unit, PUnit.unit),
      fun _ _ => PMF.pure (fun _ _ => true, false)⟩, fun t => ?_⟩
    simp only [unfairCoinModel, hC, ↓reduceIte, idealExec, idealWithAbort, coinFlipFunc,
      PMF.pure_bind, PMF.bind_map, PMF.pure_map]
    rfl

/-- Tight separation: `unfairCoinModel` fails `StatisticallyMaliciousSecure .fair 1 ε` for every
`ε < 1 / 4` (hence fails `PerfectMaliciousSecure .fair 1`). -/
theorem not_statisticallyMaliciousSecure_fair_unfairCoinModel {ε : ℝ≥0∞} (hε : ε < 1 / 4) :
    ¬ StatisticallyMaliciousSecure .fair 1 ε unfairCoinModel coinFlipFunc := by
  intro hsec
  obtain ⟨S, hS⟩ := hsec {0} (by simp) PUnit.unit
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let E : Set (ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) :=
    {o | o.honestOut 1 h10 = some true}
  let E' : Set (ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool) :=
    {o | o.honestOut 1 h10 = some false}
  have hrealE : (unfairCoinModel.exec (C := {0}) PUnit.unit (fun _ => PUnit.unit)).toOuterMeasure
      E = 1 / 2 := by
    have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    simp only [unfairCoinModel, hne, ↓reduceIte, PMF.toOuterMeasure_map_apply]
    have hpre : ((fun b : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
        (C := ({0} : Finset (Fin 2)))
        (fun _ _ => if b then some true else none) b) ⁻¹' E) = {true} := by
      ext b; cases b <;> simp [E]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    simp
  have hrealE' : (unfairCoinModel.exec (C := {0}) PUnit.unit (fun _ => PUnit.unit)).toOuterMeasure
      E' = 0 := by
    have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
    simp only [unfairCoinModel, hne, ↓reduceIte, PMF.toOuterMeasure_map_apply]
    have hpre : ((fun b : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
        (C := ({0} : Finset (Fin 2)))
        (fun _ _ => if b then some true else none) b) ⁻¹' E') = ∅ := by
      ext b; cases b <;> simp [E']
    rw [hpre]
    simp
  have hideal_eq : (idealFair coinFlipFunc {0} S (fun _ => PUnit.unit)).toOuterMeasure E =
      (idealFair coinFlipFunc {0} S (fun _ => PUnit.unit)).toOuterMeasure E' := by
    rw [idealFair, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun act => congrArg (_ * ·) ?_
    cases act with
    | inl sa =>
      have h1 : (fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
          (C := ({0} : Finset (Fin 2))) (fun _ _ => none) a) ⁻¹' E = ∅ := by ext a; simp [E]
      have h2 : (fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
          (C := ({0} : Finset (Fin 2))) (fun _ _ => none) a) ⁻¹' E' = ∅ := by ext a; simp [E']
      simp [PMF.toOuterMeasure_map_apply, h1, h2]
    | inr p =>
      simp only [coinFlipFunc, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
      rw [tsum_bool, tsum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        Function.comp_apply]
      have h1 : ∀ (q : PMF Bool) (b : Bool),
          (q.map fun a => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some b) a).toOuterMeasure E =
            if b then 1 else 0 := fun q b => by
        rw [PMF.toOuterMeasure_map_apply]
        cases b
        · have : ((fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some false) a) ⁻¹' E) = ∅ := by
            ext a; simp [E]
          simp [this]
        · have : ((fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some true) a) ⁻¹' E) = Set.univ := by
            ext a; simp [E]
          rw [this, PMF.toOuterMeasure_apply]
          simpa using q.tsum_coe
      have h2 : ∀ (q : PMF Bool) (b : Bool),
          (q.map fun a => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some b) a).toOuterMeasure E' =
            if b then 0 else 1 := fun q b => by
        rw [PMF.toOuterMeasure_map_apply]
        cases b
        · have : ((fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some false) a) ⁻¹' E') = Set.univ := by
            ext a; simp [E']
          rw [this, PMF.toOuterMeasure_apply]
          simpa using q.tsum_coe
        · have : ((fun a : Bool => ExecutionOutcome.mk (Out := fun _ => Bool)
            (C := ({0} : Finset (Fin 2))) (fun _ _ => some true) a) ⁻¹' E') = ∅ := by
            ext a; simp [E']
          simp [this]
      rw [h1 _ false, h1 _ true, h2 _ false, h2 _ true]
      simp
  have hclose := hS (fun _ => PUnit.unit)
  have h1 := hclose E
  have h2 := hclose.symm E'
  simp only [idealExec, hrealE, hrealE', zero_add] at h1 h2
  rw [hideal_eq] at h1
  have hle : (1 / 2 : ℝ≥0∞) ≤ ε + ε := h1.trans (add_le_add_left h2 ε)
  have hlt : ε + ε < 1 / 2 := by
    have hsum : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [← two_mul, h4, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero)
        (Or.inl (by simp)), ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp),
        one_mul, ENNReal.div_eq_inv_mul, mul_one]
    exact (ENNReal.add_lt_add hε hε).trans_eq hsum
  exact hlt.not_ge hle

/-! ### 4. Strict separation: statistical vs perfect security -/

/-- Constant-`false` functionality. -/
noncomputable abbrev constFalseFunc : OptFunctionality (Fin 2) (fun _ => PUnit) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun _ _ => false

/-- Protocol that delivers `some false` with probability `3 / 4` and `some true` with probability
`1 / 4` (built from a uniform draw on `Fin 4`). -/
noncomputable abbrev noisyConstModel :
    RealModel.{0, 0} (Fin 2) (fun _ => PUnit) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := default
  AdvOut _ := PUnit
  exec _ _ :=
    (PMF.uniformOfFintype (Fin 4)).map fun r =>
      ⟨fun _ _ => some (decide (r = 0)), PUnit.unit⟩

theorem statisticallyMaliciousSecure_noisyConstModel :
    StatisticallyMaliciousSecure .delivery 1 (1 / 4) noisyConstModel constFalseFunc := by
  intro C _ _
  refine ⟨⟨PUnit, fun _ => PMF.pure (fun _ => some PUnit.unit, PUnit.unit),
    fun _ _ => PMF.pure PUnit.unit⟩, fun t => ?_⟩
  simp only [idealExec, idealDelivery, constFalseFunc, OptFunctionality.ofDeterministic,
    PMF.pure_bind, PMF.pure_map]
  rw [closeTo_pure_iff]
  simp only [PMF.toOuterMeasure_map_apply]
  let target : ExecutionOutcome (Fin 2) (fun _ => Bool) C PUnit :=
    ⟨fun _ _ => some false, PUnit.unit⟩
  have hsub : ((fun r : Fin 4 => ExecutionOutcome.mk (Out := fun _ => Bool) (C := C)
      (fun _ _ => some (decide (r = 0))) PUnit.unit) ⁻¹' ({target}ᶜ)) ⊆ {0} := by
    intro r hr
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hr
    by_contra hr0
    have hrne : r ≠ 0 := by simpa using hr0
    exact hr (ExecutionOutcome.ext (funext₂ fun _ _ => by simp [target, hrne]) rfl)
  refine ((PMF.uniformOfFintype (Fin 4)).toOuterMeasure.mono hsub).trans ?_
  change (PMF.uniformOfFintype (Fin 4)).toOuterMeasure {0} ≤ 1 / 4
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp

theorem not_perfectMaliciousSecure_noisyConstModel :
    ¬ PerfectMaliciousSecure .delivery 1 noisyConstModel constFalseFunc := by
  intro hperf
  have hsupp : ExecutionOutcome.mk (Out := fun _ => Bool) (C := ({0} : Finset (Fin 2)))
      (fun _ _ => some true) PUnit.unit ∈
      (noisyConstModel.exec (C := {0}) PUnit.unit (fun _ => PUnit.unit)).support := by
    simp only [PMF.mem_support_map_iff]
    refine ⟨0, (PMF.mem_support_iff _ _).mpr (by simp), ?_⟩
    exact ExecutionOutcome.ext (funext₂ fun _ _ => by simp) rfl
  have h0 := hperf.fair_of_delivery.withAbort_of_fair.honestOut_eq_of_deterministic
    (C := {0}) (by simp) PUnit.unit (fun _ => PUnit.unit) hsupp
  obtain ⟨_, hEq⟩ := h0
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have htf := hEq 1 h10 true rfl
  exact Bool.false_ne_true htf.symm

/-! ### 5. Non-vacuity of computational security vocabulary notions -/

/-- Constant-`false` functionality on `Bool` inputs (ignoring party `1`'s secret bit). -/
noncomputable abbrev ignoreInputFunc : OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofDeterministic fun _ _ => false

/-- Leaky protocol that hands honest party `1`'s private input `t 1` directly to adversary `{0}`. -/
noncomputable abbrev leakyRealModel : RealModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := default
  AdvOut _ := Bool
  exec _ t := PMF.pure ⟨fun _ _ => some false, t 1⟩

/-- **Nonvacuity witness for `ComputationallyMaliciousSecure`**: `leakyRealModel` fails even
`ComputationallyMaliciousSecure .withAbort 1` against the single deterministic distinguisher
checking `o.advOut`. -/
theorem not_computationallyMaliciousSecure_leaky :
    ¬ ComputationallyMaliciousSecure .withAbort 1 (fun _ => leakyRealModel) ignoreInputFunc
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) := by
  intro hsec
  obtain ⟨S, _, hInd⟩ := hsec {0} (by simp) (fun _ => PUnit.unit) trivial
  let D : (lam : ℕ) → ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game :=
    fun _ o => PMF.pure o.advOut
  have hF := hInd (fun _ _ => false) D trivial
  have hT := hInd (fun _ i => decide (i = 1)) D trivial
  have hideal_eq : ∀ lam,
      (idealExec .withAbort ignoreInputFunc {0} (S lam) (fun _ => false)).bind (D lam) =
        (idealExec .withAbort ignoreInputFunc {0} (S lam) (fun i => decide (i = 1))).bind
          (D lam) := by
    intro lam
    have hinput : (fun i : ({0} : Finset (Fin 2)) => (fun _ : Fin 2 => false) i.val) =
        fun i : ({0} : Finset (Fin 2)) => (fun j : Fin 2 => decide (j = 1)) i.val := by
      funext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    simp only [idealExec, idealWithAbort, ignoreInputFunc, OptFunctionality.ofDeterministic,
      PMF.pure_bind, hinput]
  have hrealF : ∀ lam,
      (leakyRealModel.exec (C := {0}) PUnit.unit (fun _ => false)).bind (D lam) =
        PMF.pure false := by
    intro lam; simp [leakyRealModel, D]
  have hrealT : ∀ lam,
      (leakyRealModel.exec (C := {0}) PUnit.unit (fun i => decide (i = 1))).bind (D lam) =
        PMF.pure true := by
    intro lam; simp [leakyRealModel, D]
  have hone : ∀ lam, (1 : ℝ≥0) ≤
      Game.advantage ((leakyRealModel.exec (C := {0}) PUnit.unit (fun _ => false)).bind (D lam))
        ((idealExec .withAbort ignoreInputFunc {0} (S lam) (fun _ => false)).bind (D lam)) +
      Game.advantage ((leakyRealModel.exec (C := {0}) PUnit.unit
          (fun i => decide (i = 1))).bind (D lam))
        ((idealExec .withAbort ignoreInputFunc {0} (S lam) (fun i => decide (i = 1))).bind
          (D lam)) := by
    intro lam
    rw [hrealF lam, hrealT lam, ← hideal_eq lam]
    have htri := Game.advantage_triangle (PMF.pure false)
      ((idealExec .withAbort ignoreInputFunc {0} (S lam) (fun _ => false)).bind (D lam))
      (PMF.pure true)
    rw [Game.advantage_comm (PMF.pure true)]
    have h1 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
      simp [Game.advantage, Game.succProbability]
    exact h1 ▸ htri
  have hsum_neg := hF.add hT
  have hconst_neg : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := negligible_of_le hsum_neg hone
  have h0 := hconst_neg 0
  simp only [pow_zero, one_mul] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Leaky detectable-abort model handing honest party `1`'s private input `t 1` to `{0}`. -/
noncomputable abbrev leakyDetectableModel :
    DetectableFairModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := default
  AdvOut _ := Bool
  exec _ t := PMF.pure ⟨⟨fun _ _ => some false, t 1⟩, none⟩

/-- **Nonvacuity witness for `ComputationallyDetectableFairSecure`**: `leakyDetectableModel` fails
`ComputationallyDetectableFairSecure 1`. -/
theorem not_computationallyDetectableFairSecure_leaky :
    ¬ ComputationallyDetectableFairSecure 1 (fun _ => leakyDetectableModel) ignoreInputFunc
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) := by
  intro hsec
  apply not_computationallyMaliciousSecure_leaky
  intro C hC A _
  obtain ⟨S, _, hInd⟩ := hsec C hC A trivial
  refine ⟨fun lam => (S lam).toFairSimulator.toAbortSimulator, trivial, fun t D _ => ?_⟩
  have hD := hInd t (fun lam d => D lam d.outcome) trivial
  refine negligible_of_le hD fun lam => le_of_eq ?_
  dsimp only
  congr 1
  · simp
  · rw [idealExec, idealWithAbort_toAbortSimulator, ← map_outcome_idealFairDetectable, PMF.bind_map]
    rfl

/-! ### 6. Detectable abort and passive BGW bridge -/

/-- Detectable-abort fair protocol where a nonempty corrupted coalition `C` may abort and trigger
blame on a designated member `p : C`. -/
noncomputable abbrev detectableFairXorModel :
    DetectableFairModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv C := Option C
  baseline _ := default
  AdvOut _ := PUnit
  exec A t :=
    match A with
    | some p => PMF.pure ⟨⟨fun _ _ => none, PUnit.unit⟩, some p.val⟩
    | none => (xorFunc fun i => some (t i)).map fun y =>
        ⟨⟨fun i _ => some (y i), PUnit.unit⟩, none⟩

theorem perfectDetectableFairSecure_detectableFairXorModel :
    PerfectDetectableFairSecure 1 detectableFairXorModel xorFunc := by
  intro C _ A
  refine ⟨⟨PUnit, PUnit,
    fun tC => PMF.pure (match A with
      | some p => .inl (p, PUnit.unit)
      | none => .inr (fun i => some (tC i), PUnit.unit)),
    fun _ => PMF.pure PUnit.unit, fun _ _ => PMF.pure PUnit.unit⟩, fun t => ?_⟩
  cases A with
  | none =>
    simp only [detectableFairXorModel, idealFairDetectable, PMF.pure_bind, patchOptInput_some_self,
      PMF.pure_map]
    rfl
  | some p =>
    simp only [detectableFairXorModel, idealFairDetectable, PMF.pure_bind, PMF.pure_map]

/-! #### Passive-bridge instantiation on 3-party BGW sum over `ZMod 5` (threshold `t = 1`) -/

section BGWBridge

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- 3-party degree-1 Shamir parameters over `ZMod 5`. -/
def bgw3Params : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  point := fun i => (i.val + 1 : ZMod 5)
  point_nonzero := by intro i; fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  threshold_lt_card := by decide

theorem perfectMaliciousSecure_bgwSum_passive :
    PerfectMaliciousSecure .delivery 1
      (Protocol.toPassiveRealModel (BGW.bgwSumProtocol bgw3Params) noOracleWorld)
      (OptFunctionality.ofTotalFunctionality (fun _ => (0 : ZMod 5))
        (BGW.bgwSumFunctionality (F := ZMod 5) 3)) :=
  PerfectSemiHonestPrivateLe.toPerfectMaliciousSecure
    (BGW.perfectSemiHonestPrivateLe_bgwSum bgw3Params) (fun _ => 0)

end BGWBridge

/-! ### 7. Boundary regression: honest-execution (`C = ∅`) abort is rejected -/

/-- Trivial do-nothing protocol that never evaluates any functionality and unconditionally aborts
for every coalition `C`, including the empty coalition `C = ∅`. -/
noncomputable abbrev alwaysAbortModel :
    RealModel.{0, 0} (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := PUnit
  baseline _ := default
  AdvOut _ := PUnit
  exec _ _ := PMF.pure ⟨fun _ _ => none, PUnit.unit⟩

/-- Boundary witness: `alwaysAbortModel` fails `StatisticallyMaliciousSecure g k ε` for every
output guarantee `g` (including `.fair` and `.withAbort`), every threshold `k`, and every `ε < 1`,
because an all-honest execution (`C = ∅`) must deliver `f`'s outputs. -/
theorem not_statisticallyMaliciousSecure_alwaysAbort (g : OutputGuarantee) (k : ℕ)
    {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ StatisticallyMaliciousSecure g k ε alwaysAbortModel xorFunc := by
  intro hsec
  have hprob := hsec.prob_not_delivered_empty_le PUnit.unit (fun _ => false)
  have h1 : (alwaysAbortModel.exec (C := ∅) PUnit.unit (fun _ => false)).toOuterMeasure
      {o | ¬ o.Delivered} = 1 := by
    simp only [alwaysAbortModel, PMF.toOuterMeasure_pure_apply]
    have hnot : ¬ (ExecutionOutcome.mk (Out := fun _ => Bool) (C := (∅ : Finset (Fin 2)))
        (fun _ _ => none) PUnit.unit).Delivered := fun hd => by
      simpa using hd 0 (Finset.notMem_empty 0)
    simp [hnot]
  rw [h1] at hprob
  exact hε.not_ge hprob

/-- `alwaysAbortModel` fails `PerfectMaliciousSecure g k` for every output guarantee `g` (including
`.fair` and `.withAbort`) and every threshold `k`. -/
theorem not_perfectMaliciousSecure_alwaysAbort (g : OutputGuarantee) (k : ℕ) :
    ¬ PerfectMaliciousSecure g k alwaysAbortModel xorFunc :=
  fun h => not_statisticallyMaliciousSecure_alwaysAbort g k zero_lt_one h.statisticallySecure

/-- `alwaysAbortModel` fails `ComputationallyMaliciousSecure g k` for every output guarantee `g`
and threshold `k` against a single distinguisher checking whether honest party `0` received an
output under `C = ∅`. -/
theorem not_computationallyMaliciousSecure_alwaysAbort (g : OutputGuarantee) (k : ℕ) :
    ¬ ComputationallyMaliciousSecure g k (fun _ => alwaysAbortModel) xorFunc
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) := by
  intro hsec
  obtain ⟨S, _, hInd⟩ := hsec ∅ (Nat.zero_le k) (fun _ => PUnit.unit) trivial
  let D : (lam : ℕ) → ExecutionOutcome (Fin 2) (fun _ => Bool) ∅ PUnit → Game :=
    fun _ o => PMF.pure (o.honestOut 0 (Finset.notMem_empty 0)).isSome
  have hneg := hInd (fun _ _ => false) D trivial
  have hone : ∀ lam, (1 : ℝ≥0) ≤
      Game.advantage
        ((alwaysAbortModel.exec (C := ∅) PUnit.unit (fun _ => false)).bind (D lam))
        ((idealExec g xorFunc ∅ (S lam) (fun _ => false)).bind (D lam)) := by
    intro lam
    have hreal : (alwaysAbortModel.exec (C := ∅) PUnit.unit (fun _ => false)).bind (D lam) =
        PMF.pure false := by
      simp [alwaysAbortModel, D]
    have hideal : (idealExec g xorFunc ∅ (S lam) (fun _ => false)).bind (D lam) =
        PMF.pure true := by
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun o ho => ?_).trans
        (PMF.bind_const _ _)
      have hd := delivered_of_mem_support_idealExec_empty ho 0 (Finset.notMem_empty 0)
      simp [D, hd]
    rw [hreal, hideal]
    simp [Game.advantage, Game.succProbability]
  have hconst_neg : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := negligible_of_le hneg hone
  have h0 := hconst_neg 0
  simp only [pow_zero, one_mul] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-! ### 8. Honest-party unanimity (`IsUnanimous`) vs. fairness -/

/-- Every supported outcome of `unfairCoinModel` satisfies `ExecutionOutcome.IsUnanimous` even
though `not_statisticallyMaliciousSecure_fair_unfairCoinModel` proves it fails `.fair` security
for every `ε < 1 / 4`: `IsUnanimous` tests honest-party unanimity, not adversary fairness. -/
theorem isUnanimous_of_mem_support_unfairCoinModel (C : Finset (Fin 2)) (t : Fin 2 → PUnit)
    {o : ExecutionOutcome (Fin 2) (fun _ => Bool) C Bool}
    (ho : o ∈ (unfairCoinModel.exec (C := C) PUnit.unit t).support) :
    o.IsUnanimous := by
  by_cases hC : C.Nonempty
  · simp only [unfairCoinModel, hC, ↓reduceIte, PMF.mem_support_map_iff] at ho
    rcases ho with ⟨b, -, rfl⟩
    cases b
    · exact Or.inr fun _ _ => rfl
    · exact Or.inl fun _ _ => rfl
  · simp only [unfairCoinModel, hC, ↓reduceIte, PMF.mem_support_map_iff] at ho
    rcases ho with ⟨_, -, rfl⟩
    exact Or.inl fun _ _ => rfl

/-- Positive witness on `Fin 3` (`C = {0}`): a unanimous abort where honest parties `1` and `2`
both receive `none` (even when `advOut = true`) satisfies `ExecutionOutcome.IsUnanimous`. -/
theorem isUnanimous_unanimousAbort_fin3 :
    (ExecutionOutcome.mk (ι := Fin 3) (Out := fun _ => Bool) (C := ({0} : Finset (Fin 3)))
      (fun _ _ => none) true).IsUnanimous :=
  ExecutionOutcome.Aborted.isUnanimous fun _ _ => rfl

/-- Negative witness on `Fin 3` (`C = {0}`): a selective abort where honest party `1` receives
`some true` and honest party `2` receives `none` fails `ExecutionOutcome.IsUnanimous`. -/
theorem not_isUnanimous_selectiveAbort_fin3 :
    ¬ (ExecutionOutcome.mk (ι := Fin 3) (Out := fun _ => Bool) (C := ({0} : Finset (Fin 3)))
        (fun i _ => if i = 1 then some true else none) PUnit.unit).IsUnanimous := by
  rintro (hd | ha)
  · have h2 := hd 2 (by decide)
    simp at h2
  · have h1 := ha 1 (by decide)
    simp at h1

end CslibFrontierTests.Crypto.MaliciousMPC
