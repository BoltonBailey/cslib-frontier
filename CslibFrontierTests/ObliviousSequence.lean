/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.HashFamily.WordRAM.DoubleTabulation

/-!
# Oblivious-Sequence Specification and Word-RAM Implementation Tests

Verifies the state-free oblivious-sequence specification
`Cslib.DataStructure.ObliviousSequenceSpec`, the hash-family specifications in
`Cslib.DataStructure.HashFamily`, and the randomized Word-RAM implementation interfaces
`Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl` and
`Cslib.DataStructure.HashFamily.WordRAM.Impl`:
* deterministic and relational `Cslib.DataStructure.StateTransitionSpec` and
  `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl`
  instances embed canonically into `ObliviousSequenceSpec` and `ObliviousSequenceImpl` via
  `StateTransitionSpec.toObliviousSequenceSpec` and
  `StateTransitionImpl.toObliviousSequenceImpl`;
* the self-contained Word-RAM `k`-wise independent hash family
  `Cslib.DataStructure.HashFamily.WordRAM.DoubleTabulation.kWiseImpl` instantiates
  `HashFamily.WordRAM.Impl` and induces an
  `ObliviousSequenceImpl` realizing `Cslib.DataStructure.HashFamily.kWiseSpec k U (2 ^ M)` (over
  both `Basis.exact` and `Basis.standard`), with a concrete numerical multi-epoch non-vacuity check;
* a pure two-level hash family (`twoLevelTrinomialEval`) and a concrete single-epoch repeated-key
  model (`toyTwoLevelEval`) exercise `HashFamily.whpKWiseSpec_contract_evalOps_prod` with non-zero
  failure probability (`0 < E * δ = 1 / 2 < 1`), within-epoch repeated-key coherence, and a concrete
  transcript distribution that satisfies `HashFamily.whpKWiseSpec` while refuting
  `HashFamily.kWiseSpec`;
* an unbounded-epoch (`n = 4 > k = 2`) positive witness (`unbounded_epoch_four_keys_kwise_positive`)
  and a 2-slot lazy sampler negative witness (`twoSlotLazyDist_not_kWiseSpec`) exercising the
  strengthened `kWiseSpec` and `whpKWiseSpec` contracts beyond `BoundedEpochKeys`;
* oversized-key checks (`U = 3, w = 1, u = 2`) and ordinary-import client checks for
  `StateTransitionSpec.Transcript.labels_map_fst`,
  `Cslib.Probability.uniformOfFintype_map_restrict_eq`,
  `Cslib.Probability.coupledWithin_uniformOfFintype_prod_restrict`,
  `HashFamily.evalOps_eq_of_afterCurrentEpoch_eq_some`, and
  `HashFamily.evalOpsFromSeed_map_equiv`.
-/

@[expose] public section

namespace CslibFrontierTests.ObliviousSequence

open Cslib Cslib.DataStructure Cslib.DataStructure.WordRAM.Randomized
open Cslib.Probability Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState SeqOutcome)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

/-! ## 1. Embedding `StateTransitionSpec` and `StateTransitionImpl` into `ObliviousSequenceImpl` -/

/-- Deterministic toggle specification on `State := Fin 2` with operation `PUnit`: each step flips
`s ↦ 1 - s` and returns the new state. -/
abbrev toggleSpec : DataStructure.StateTransitionSpec.{0, 0, 0} :=
  DataStructure.StateTransitionSpec.ofFn (State := Fin 2) (Op := PUnit) (Result := fun _ => Fin 2)
    fun s _ => (⟨1 - s.val, by omega⟩, ⟨1 - s.val, by omega⟩)

/-- Canonical `ObliviousSequenceSpec` induced by `toggleSpec` from initial state `0 : Fin 2`. -/
abbrev toggleObliviousSequenceSpec : ObliviousSequenceSpec.{0, 0} :=
  toggleSpec.toObliviousSequenceSpec 0

/-- On `toggleObliviousSequenceSpec`, a transcript distribution satisfies `Contract ops μ` if and
only if every supported transcript equals `(toggleSpec.run 0 ops).2`. -/
theorem toggleObliviousSequenceSpec_contract_iff (ops : List PUnit)
    (μ : PMF (List (Sigma toggleSpec.Result))) :
    toggleObliviousSequenceSpec.Contract ops μ ↔
      ∀ out ∈ μ.support, out = (toggleSpec.run 0 ops).2 := by
  have hv : toggleSpec.ValidHistory 0 ops :=
    toggleSpec.validHistory_of_forall_valid (fun _ _ => trivial) 0 ops
  exact toggleSpec.toObliviousSequenceSpec_contract_iff_of_hasStepFn 0 hv μ

/-- Nondeterministic relational coin specification on `State := Fin 2` with operation `PUnit`: each
step may transition to either `0` or `1` and returns the new state `s'`. -/
abbrev relCoinSpec : DataStructure.StateTransitionSpec.{0, 0, 0} where
  State := Fin 2
  Op := PUnit
  Result _ := Fin 2
  step _ _ s' a := s' = a

/-- Subroutine code with 5 registers (`0` = `baseReg`, `1` = `frontierReg`, `2` = `zeroReg`,
`3` = `curReg` / output, `4` = `oneReg`) whose operation body samples `r3 ← rand r4` in `Fin 2`. -/
def relCoinCode : SubroutineCode .exact 5 0 where
  allocSpan := .op (.copy 0 1)
  initSetup := .op (.const 4 1)
  code := .rand 3 4
  baseReg := 0
  frontierReg := 1
  zeroReg := 2
  oneReg := 4
  curReg := 3
  incCur := WordRAM.Op.exactBin .add 3 3 4
  initParams := Fin.elim0
  input i := i == 3
  output := 3

/-- Representation invariant for `relCoinCode`: machine words are `w`-bounded, `baseReg = base`,
and `oneReg = 1`. -/
def relCoinRep (w base : ℕ) (_θ : Fin 2) (_s : Fin 2) (x : Data 5) : Prop :=
  x.Bounded w ∧ x.regs 0 = base ∧ x.regs 4 = 1

private theorem fits_one_of_pos {w : ℕ} (hw : 1 ≤ w) : Fits w 1 :=
  fits_one (by omega)

private theorem pmf_map_snd_const {α β γ : Type*} (q : PMF α) (f : α → β) (c : γ) :
    (q.map fun a => (f a, c)).map Prod.snd = PMF.pure c := by
  ext y
  classical
  rw [PMF.map_comp]
  by_cases h : y = c <;> simp [PMF.map_apply, h, q.tsum_coe]

/-- Relational `StateTransitionImpl` certificate for `relCoinCode` over `relCoinSpec`. -/
noncomputable abbrev relCoinStateTransitionImpl (w base : ℕ) (hw : 1 ≤ w) :
    WordRAM.Randomized.StateTransitionImpl relCoinCode relCoinSpec w base Fin.elim0 0 where
  Seed := Fin 2
  seedLaw := uniformOfFintype (Fin 2)
  seedSlack := 1
  seedSlack_ne_top := ENNReal.one_ne_top
  space := 0
  spanTime := 1
  setupTime := 1
  initPotential := 0
  charge _ _ := 1
  rep := relCoinRep w base
  potential _ _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some ⟨regs 3 % 2, Nat.mod_lt _ (by decide)⟩
  bounded h := h.1
  arguments_fit _ _ _ _ := fits_zero w
  encode_matches _ _ := trivial
  rep_supported hreg _ hb' hrep :=
    ⟨hb', by rw [hreg 0 rfl, hrep.2.1], by rw [hreg 4 rfl, hrep.2.2]⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by decide
  params_not_clear j := Fin.elim0 j
  incCur_eval {x} h1 hfit := by
    change Data.put w x 3 (x.regs 3 + x.regs 4) =
      some (x.set relCoinCode.curReg (x.regs relCoinCode.curReg + 1))
    change x.regs 4 = 1 at h1
    rw [h1]
    exact Data.put_of_fits hfit
  span_exec _ hfr _ := by
    refine ⟨_, ExecWithin.copy, rfl, ?_, ?_, fun j => Fin.elim0 j⟩
    · simpa [relCoinCode, Data.set] using hfr
    · simpa [relCoinCode, Data.set] using hfr
  setup_exec {x₁} hx₁ hb₁ hfr₁ _ _ := by
    let x₂ : Data 5 := x₁.set 4 1
    let ν₀ : PMF (Fin 2 × Data 5) := (uniformOfFintype (Fin 2)).map fun θ => (θ, x₂)
    refine ⟨ν₀, ?_, ?_, ?_⟩
    · have hex : ExecCodeDist (B := .exact) w (.op (.const 4 1)) x₁ (PMF.pure x₂) (1 : ℕ) :=
        ExecCodeDist.of_exec (Exec.const (fits_one_of_pos hw))
      exact hex.congr_dist (pmf_map_snd_const (uniformOfFintype (Fin 2)) id x₂).symm (by simp)
    · intro θ
      rw [PMF.map_comp]
      simp
    · intro p hp
      rw [PMF.mem_support_map_iff] at hp
      obtain ⟨θ, _, rfl⟩ := hp
      refine ⟨?_, ?_, Nat.le_refl 0, Modifies.refl _ _⟩
      · simpa [relCoinCode, x₂, Data.set] using hfr₁
      · refine ⟨hx₁.set (fits_one_of_pos hw), ?_, ?_⟩
        · simp [x₂, Data.set, ← hb₁, relCoinCode]
        · simp [x₂, Data.set]
  step_exec _ ν _ hseed hsupp := by
    let μ_step : CoupledState (Fin 2) (Fin 2) (Data 5) →
        PMF (CoupledState (Fin 2) (Fin 2) (Data 5)) := fun t =>
      (uniformOfFintype (Fin (t.data.regs 4 + 1))).map fun k =>
        ⟨t.seed, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, t.data.set 3 k.val⟩
    refine ⟨μ_step, fun _ => 1, ?_, ?_, nofun, ?_⟩
    · intro t ht
      obtain ⟨_, ⟨hbp, hb0, ho4⟩, _⟩ := hsupp t ht
      refine ⟨?_, ?_⟩
      · have hr := ExecCodeDist.rand (B := .exact) (w := w) (x := t.data) (dst := 3) (src := 4)
          (hbp.1 4)
        refine hr.congr_dist ?_ le_rfl
        rw [ProbComp.eval_unifFin, PMF.map_comp]
        rfl
      · intro q hq
        rw [PMF.mem_support_map_iff] at hq
        obtain ⟨k, _, rfl⟩ := hq
        have hk1 : k.val ≤ 1 := by omega
        refine ⟨⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, rfl, ?_, ⟨?_, ?_, ?_⟩, Modifies.refl _ _⟩
        · simp [Data.set]
        · exact hbp.set ((fits_one_of_pos hw).of_le hk1)
        · simp [Data.set, hb0]
        · simp [Data.set, ho4]
    · intro θ'
      have hmap : (ν.bind μ_step).map CoupledState.seed = ν.map CoupledState.seed := by
        rw [PMF.map_bind, PMF.map]
        refine congrArg (ν.bind ·) (funext fun t => ?_)
        ext θ
        rw [PMF.map_comp]
        change ((uniformOfFintype (Fin (t.data.regs 4 + 1))).map (Function.const _ t.seed)) θ =
          PMF.pure t.seed θ
        simp
      rw [hmap]
      exact hseed θ'
    · simp [ν.tsum_coe]

/-- Canonical `ObliviousSequenceImpl` embedding of `relCoinStateTransitionImpl` via
`StateTransitionImpl.toObliviousSequenceImpl`. -/
noncomputable abbrev relCoinObliviousImpl (w base : ℕ) (hw : 1 ≤ w) :
    ObliviousSequenceImpl relCoinCode (relCoinSpec.toObliviousSequenceSpec 0) w base Fin.elim0 :=
  (relCoinStateTransitionImpl w base hw).toObliviousSequenceImpl (fun _ => 1) (fun _ _ _ => le_rfl)

/-- End-to-end expected-time and distributional contract theorem for `relCoinObliviousImpl`. -/
theorem relCoinObliviousImpl_seq_expected (w base : ℕ) (hw : 1 ≤ w)
    (ops : List PUnit) {x₀ : Data 5}
    (hx₀ : x₀.Bounded w) (hfr : x₀.regs 1 = base) :
    let O := relCoinObliviousImpl w base hw
    ∃ (ν₀ : PMF (LatentState O.Latent (Data 5)))
      (ν_final : PMF (SeqOutcome O.Latent relCoinSpec.Result (Data 5))) (T_ops : ℝ≥0∞),
      ExecCodeDist w relCoinCode.initFresh x₀ (ν₀.map LatentState.data) O.initTime ∧
      O.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w) ∧
      (relCoinSpec.toObliviousSequenceSpec 0).Contract ops
        (ν_final.map SeqOutcome.transcript) ∧
      O.initTime + T_ops ≤
        O.initTime + (O.initPotential : ℝ≥0∞) + (O.totalCharge ops : ℝ≥0∞) := by
  intro O
  have hv : (relCoinSpec.toObliviousSequenceSpec 0).ValidOpSeq ops :=
    relCoinSpec.validOpSeq_of_forall_valid (fun _ _ => trivial) 0 ops
  have hz : ∀ a ∈ (Block.mk base O.space).footprint, x₀.mem a = 0 := by
    change ∀ a ∈ (Block.mk base 0).footprint, x₀.mem a = 0
    simp [Block.footprint]
  exact O.seq_expected ops hx₀ hfr (fun j => Fin.elim0 j) hz hv

/-! ## 2. Word-RAM `KWise` instantiation of `HashFamily.WordRAM.Impl` and `ObliviousSequenceImpl` -/

/-- Canonical `ObliviousSequenceImpl` certificate for `DoubleTabulation.kWiseImpl` realizing
`Cslib.DataStructure.HashFamily.kWiseSpec k U (2 ^ M)`. -/
noncomputable abbrev kWiseObliviousSequenceImpl {w base n_max U M k : ℕ}
    (hw : 2 * trinomialDeg U M ≤ w)
    (hfit_space : Fits w (base + KWise.space n_max k))
    (hfit_n : Fits w (max n_max 2))
    (hfit_U : Fits w (max U 2 + 1)) :
    ObliviousSequenceImpl
      (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).subroutineCode
      (HashFamily.kWiseSpec k U (2 ^ M))
      w base ![n_max, U, M] :=
  letI : DecidableEq (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).Seed :=
    inferInstanceAs (DecidableEq (Fin k → Fin (2 ^ trinomialDeg U M)))
  (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).toKWiseObliviousSequenceImpl
    (isKWiseIndependentHash_trinomialPolyHash
      (le_two_pow_trinomialDeg U M) (le_trinomialDeg U M))

/-- Standard-basis lifting of `DoubleTabulation.kWiseImpl`. -/
noncomputable def kWiseImpl_standard {w base n_max U M k : ℕ}
    (hw : 2 * trinomialDeg U M ≤ w)
    (hfit_space : Fits w (base + KWise.space n_max k))
    (hfit_n : Fits w (max n_max 2))
    (hfit_U : Fits w (max U 2 + 1)) :
    HashFamily.WordRAM.Impl .standard 18 3 w base U (2 ^ M) ![n_max, U, M] :=
  (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).toStandard

/-- Standard-basis lifting of `kWiseObliviousSequenceImpl`. -/
noncomputable def kWiseObliviousSequenceImpl_standard {w base n_max U M k : ℕ}
    (hw : 2 * trinomialDeg U M ≤ w)
    (hfit_space : Fits w (base + KWise.space n_max k))
    (hfit_n : Fits w (max n_max 2))
    (hfit_U : Fits w (max U 2 + 1)) :
    ObliviousSequenceImpl
      (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).subroutineCode.toStandard
      (HashFamily.kWiseSpec k U (2 ^ M))
      w base ![n_max, U, M] :=
  (kWiseObliviousSequenceImpl hw hfit_space hfit_n hfit_U).toStandard

/-- End-to-end expected-time and `HashFamily.kWiseSpec` correctness guarantee for `KWise` across any
oblivious multi-epoch hash operation sequence `ops` (including epochs querying more than `k`
distinct keys). -/
theorem kWiseObliviousSequenceImpl_seq_expected {w base n_max U M k : ℕ}
    (hw : 2 * trinomialDeg U M ≤ w)
    (hfit_space : Fits w (base + KWise.space n_max k))
    (hfit_n : Fits w (max n_max 2))
    (hfit_U : Fits w (max U 2 + 1))
    (ops : List (HashFamily.Op U))
    {x₀ : Data 23}
    (hx₀ : x₀.Bounded w)
    (hfr : x₀.regs (HashFamily.WordRAM.frontierReg 18) = base)
    (hpar : ∀ j : Fin 3,
      x₀.regs (HashFamily.WordRAM.coreReg (![1, 2, 3] j)) = (![n_max, U, M] : Fin 3 → ℕ) j)
    (hz : ∀ a ∈ (Block.mk base (KWise.space n_max k)).footprint, x₀.mem a = 0) :
    let O := kWiseObliviousSequenceImpl hw hfit_space hfit_n hfit_U
    ∃ (ν₀ : PMF (LatentState O.Latent (Data 23)))
      (ν_final : PMF (SeqOutcome O.Latent (@HashFamily.Result U (2 ^ M)) (Data 23))) (T_ops : ℝ≥0∞),
      ExecCodeDist w
        (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).subroutineCode.initFresh
        x₀ (ν₀.map LatentState.data) O.initTime ∧
      O.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w) ∧
      (HashFamily.kWiseSpec k U (2 ^ M)).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      O.initTime + T_ops ≤ O.initTime + (O.totalCharge ops : ℝ≥0∞) := by
  intro O
  obtain ⟨ν₀, ν_final, T_ops, hinit, hsteps, hbd, hcontract, hcost⟩ :=
    O.seq_expected ops hx₀ hfr hpar hz trivial
  have hpot : O.initPotential = 0 := rfl
  rw [hpot] at hcost
  refine ⟨ν₀, ν_final, T_ops, hinit, hsteps, hbd, hcontract, ?_⟩
  simpa using hcost

private theorem kWiseSample_bounds :
    2 * trinomialDeg 16 4 ≤ 64 ∧
      Fits 64 (0 + KWise.space 8 3) ∧
      Fits 64 (max 8 2) ∧
      Fits 64 (max 16 2 + 1) := by
  have hdeg := trinomialDeg_le_three_mul 16 4
  have htb : 3 * max (Nat.clog 2 (max 16 2)) (max 4 1) = 12 := by decide
  rw [htb] at hdeg
  exact ⟨by omega, by decide, by decide, by decide⟩

/-- Concrete numerical non-vacuity check for `kWiseObliviousSequenceImpl`: at `w = 64`, `base = 0`,
`n_max = 8`, `U = 16`, `M = 4`, `k = 3`, a two-epoch oblivious sequence
`[.eval 1, .eval 2, .resample, .eval 3]` satisfies all word-size and `BoundedEpochKeys`
preconditions simultaneously, preserves `Data.Bounded 64` across all final machine states, and
executes with exact `HashFamily.idealTranscriptPMF 16` output distribution. -/
theorem kWiseObliviousSequenceImpl_nonvacuous :
    let ops : List (HashFamily.Op 16) := [.eval 1, .eval 2, .resample, .eval 3]
    let x₀ : Data 23 :=
      (((Data.init [] : Data 23).set (HashFamily.WordRAM.coreReg 1) 8).set
        (HashFamily.WordRAM.coreReg 2) 16).set (HashFamily.WordRAM.coreReg 3) 4
    ∃ (hw : 2 * trinomialDeg 16 4 ≤ 64)
      (hfit_space : Fits 64 (0 + KWise.space 8 3))
      (hfit_n : Fits 64 (max 8 2))
      (hfit_U : Fits 64 (max 16 2 + 1)),
      let O := kWiseObliviousSequenceImpl hw hfit_space hfit_n hfit_U
      ∃ (ν₀ : PMF (LatentState O.Latent (Data 23)))
        (ν_final : PMF (SeqOutcome O.Latent (@HashFamily.Result 16 (2 ^ 4)) (Data 23)))
        (T_ops : ℝ≥0∞),
        ExecCodeDist 64
          (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).subroutineCode.initFresh
          x₀ (ν₀.map LatentState.data) O.initTime ∧
        O.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        (∀ t ∈ ν_final.support, t.data.Bounded 64) ∧
        ν_final.map SeqOutcome.transcript = HashFamily.idealTranscriptPMF (2 ^ 4) ops ∧
        O.initTime + T_ops ≤ O.initTime + (O.totalCharge ops : ℝ≥0∞) := by
  intro ops x₀
  obtain ⟨hw, hfit_space, hfit_n, hfit_U⟩ := kWiseSample_bounds
  refine ⟨hw, hfit_space, hfit_n, hfit_U, ?_⟩
  have hx₀ : x₀.Bounded 64 :=
    (((Data.Bounded.init (by simp [InputFits])).set (by decide)).set (by decide)).set (by decide)
  have hfr : x₀.regs (HashFamily.WordRAM.frontierReg 18) = 0 := by decide
  have hpar : ∀ j : Fin 3,
      x₀.regs (HashFamily.WordRAM.coreReg (![1, 2, 3] j)) = (![8, 16, 4] : Fin 3 → ℕ) j := by
    intro j
    fin_cases j <;> decide
  have hz : ∀ a ∈ (Block.mk 0 (KWise.space 8 3)).footprint, x₀.mem a = 0 := by
    intro a _
    simp [x₀, Data.set, Data.init]
  have hv : HashFamily.BoundedEpochKeys 3 ops := by
    dsimp only [ops]
    rw [HashFamily.BoundedEpochKeys]
    refine ⟨by decide, ?_⟩
    change HashFamily.BoundedEpochKeys 3 [HashFamily.Op.eval 3]
    rw [HashFamily.BoundedEpochKeys]
    exact ⟨by decide, trivial⟩
  obtain ⟨ν₀, ν_final, T_ops, hinit, hsteps, hbd, hcontract, hcost⟩ :=
    kWiseObliviousSequenceImpl_seq_expected hw hfit_space hfit_n hfit_U ops hx₀ hfr hpar hz
  exact ⟨ν₀, ν_final, T_ops, hinit, hsteps, hbd,
    (HashFamily.kWiseSpec_contract_iff_eq_idealTranscriptPMF hv).mp hcontract, hcost⟩

/-! ## 3. Word-admissibility checks: oversized-key rejection and `ExecSteps` preservation -/

/-- At universe size `U = 3` and word width `w = 1`, key `u = ⟨2, by decide⟩` has value
`2 = 2 ^ 1`, so no `HashFamily.WordRAM.Impl` instance can exist because `fits_key` requires
`Fits 1 2`. -/
theorem isEmpty_hashFamilyImpl_oversized_key {B : Basis} {r_core k_init base m : ℕ}
    {params : Fin k_init → ℕ} :
    IsEmpty (HashFamily.WordRAM.Impl B r_core k_init 1 base 3 m params) := by
  refine ⟨fun H => ?_⟩
  have hfit : Fits 1 2 := H.fits_key ⟨2, by decide⟩
  revert hfit
  decide

/-- Concrete positive non-vacuity and footprint-frame witness for `DoubleTabulation.kWiseImpl` at
`w = 64`, `base = 0`, `n_max = 8`, `U = 16`, `M = 4`, `k = 3`:
instantiates the library constructor, uses `Impl.exists_initTable_state` and `Impl.initTable_exec`
to execute `initTableCode` from a bounded zero-footprint state, resamples a concrete seed via
`Impl.resample_exec`, and verifies via `Impl.tableRep_update_of_notMem` and
`Impl.seedRep_update_of_notMem` that writing an arbitrary value `v` to the out-of-footprint address
`KWise.space 8 3` preserves both `tableRep` and `seedRep`. -/
theorem hashFamilyImpl_initTable_and_frame (v : ℕ) :
    ∃ (hw : 2 * trinomialDeg 16 4 ≤ 64)
      (hfit_space : Fits 64 (0 + KWise.space 8 3))
      (hfit_n : Fits 64 (max 8 2))
      (hfit_U : Fits 64 (max 16 2 + 1)),
      let H := DoubleTabulation.kWiseImpl (w := 64) (base := 0) (n_max := 8) (U := 16) (M := 4)
        (k := 3) hw hfit_space hfit_n hfit_U
      ∃ (x x₁ : Data 18) (ν : PMF (LatentState H.Seed (Data 18)))
        (p : LatentState H.Seed (Data 18)),
        x.Bounded 64 ∧
        ExecWithin 64 H.initTableCode x x₁ H.initTableSteps ∧
        x₁.regs H.baseReg = 0 ∧
        H.tableRep x₁.mem ∧
        ExecCodeDist 64 H.resampleCode x₁ (ν.map LatentState.data) H.resampleSteps ∧
        p ∈ ν.support ∧
        H.space ∉ (Block.mk 0 H.space).footprint ∧
        H.tableRep (Function.update p.data.mem H.space v) ∧
        H.seedRep p.latent (Function.update p.data.mem H.space v) := by
  obtain ⟨hw, hfit_space, hfit_n, hfit_U⟩ := kWiseSample_bounds
  let H := DoubleTabulation.kWiseImpl (w := 64) (base := 0) (n_max := 8) (U := 16) (M := 4)
    (k := 3) hw hfit_space hfit_n hfit_U
  obtain ⟨x, hx, hbase, hpar, hz⟩ := H.exists_initTable_state
  obtain ⟨x₁, hex, hb₁, htab₁, _⟩ := H.initTable_exec hx hbase hpar hz
  obtain ⟨ν, hres, _, hsupp⟩ := H.resample_exec (hex.bounded hx) hb₁ htab₁
  obtain ⟨p, hp⟩ := ν.support_nonempty
  obtain ⟨_, htab₂, hseed₂, _⟩ := hsupp p hp
  have ha : H.space ∉ (Block.mk 0 H.space).footprint := by
    simp [Block.mem_footprint, Block.Owns]
  exact ⟨hw, hfit_space, hfit_n, hfit_U, x, x₁, ν, p, hx, hex, hb₁, htab₁, hres, hp, ha,
    H.tableRep_update_of_notMem ha htab₂, H.seedRep_update_of_notMem ha hseed₂⟩

/-- Negative register-aliasing witness: `![1, 1] : Fin 2 → Fin 2` is not injective, and on `2`
core registers no `HashFamily.WordRAM.Impl` can accept `2` initialization parameters distinct from
`baseReg`. -/
theorem not_injective_aliased_initParams_and_isEmpty {B : Basis} {w base U m : ℕ}
    {params : Fin 2 → ℕ} :
    ¬ Function.Injective (![1, 1] : Fin 2 → Fin 2) ∧
    IsEmpty (HashFamily.WordRAM.Impl B 2 2 w base U m params) := by
  refine ⟨by decide, ⟨fun H => ?_⟩⟩
  have h0 := H.params_ne_base 0
  have h1 := H.params_ne_base 1
  have h01 : H.initParams 0 ≠ H.initParams 1 := fun h => by
    have := H.initParams_injective h
    contradiction
  omega

/-- Negative oversized-parameter witness: at word width `w = 4`, `params = ![16]` fails
`fits_params`, so no `HashFamily.WordRAM.Impl` instance can exist. -/
theorem isEmpty_hashFamilyImpl_oversized_param {B : Basis} {r_core base U m : ℕ} :
    IsEmpty (HashFamily.WordRAM.Impl B r_core 1 4 base U m ![16]) := by
  refine ⟨fun H => ?_⟩
  have hfit : Fits 4 16 := H.fits_params 0
  revert hfit
  decide

/-- Negative frame-locality witness: a seed invariant `mem 0 ^^^ mem 1 = θ.val` that reads unowned
cell `1` outside `[0, 1)` violates `seedRep_supported` on `(Block.mk 0 1).footprint`. -/
theorem not_seedRep_supported_unowned_xor :
    ¬ (∀ {θ : Fin 16} {mem mem' : ℕ → ℕ},
      (∀ a ∈ (Block.mk 0 1).footprint, mem' a = mem a) →
      mem 0 ^^^ mem 1 = θ.val → mem' 0 ^^^ mem' 1 = θ.val) := by
  intro hsup
  have h := hsup (θ := 0) (mem := fun _ => 0) (mem' := Function.update (fun _ => 0) 1 1)
    (fun a ha => by
      rw [Block.mem_footprint, Block.Owns] at ha
      dsimp only at ha
      exact Function.update_of_ne (by omega) 1 (fun _ => 0))
    (by decide)
  revert h
  decide

/-- At universe size `U = 3` and word width `w = 1`, `ExecSteps` rejects any sequence containing
`HashFamily.Op.eval ⟨2, by decide⟩` whenever `encode` places the key value `2` into an input
register `keyReg`. -/
theorem not_execSteps_oversized_eval_key {B : Basis} {r k_init base space k m : ℕ} [NeZero m]
    (P : SubroutineCode B (r + 1) k_init) (Latent : Type*)
    (encode : HashFamily.Op 3 → Fin (r + 1) → ℕ)
    (decode : (o : HashFamily.Op 3) → (Fin (r + 1) → ℕ) → Option (HashFamily.Result m o))
    (keyReg : Fin (r + 1)) (hin : P.input keyReg = true)
    (henc : encode (.eval (⟨2, by decide⟩ : Fin 3)) keyReg = 2)
    (ν ν_final : PMF (SeqOutcome Latent (@HashFamily.Result 3 m) (Data (r + 1)))) (T_ops : ℝ≥0∞) :
    ¬ ExecSteps P (HashFamily.kWiseSpec k 3 m) Latent 1 base space encode decode
        [HashFamily.Op.eval (⟨2, by decide⟩ : Fin 3)] ν ν_final T_ops := by
  intro hsteps
  have hfit : Fits 1 (encode (.eval (⟨2, by decide⟩ : Fin 3)) keyReg) :=
    hsteps.arguments_fit (.eval (⟨2, by decide⟩ : Fin 3)) (List.Mem.head _) keyReg hin
  rw [henc] at hfit
  revert hfit
  decide

/-! ## 4. Two-level high-probability hash family (`HashFamily.whpKWiseSpec`) non-vacuity -/

/-- Two-level hash evaluation `twoLevelTrinomialEval`:
* when the top seed is `true`, evaluates `trinomialPolyHash (trinomialStep U M) k U M` (which is
  `k`-wise independent);
* when the top seed is `false`, returns the constant `0` (failing `k`-wise independence). -/
noncomputable def twoLevelTrinomialEval (k U M : ℕ) (α : Bool)
    (c : Fin k → Fin (2 ^ trinomialDeg U M)) (u : Fin U) : Fin (2 ^ M) :=
  if α then trinomialPolyHash (trinomialStep U M) k U M c u
  else ⟨0, Nat.two_pow_pos M⟩

/-- On the good top-seed set `{true}`, `twoLevelTrinomialEval k U M true` is `k`-wise
independent. -/
theorem isKWiseIndependentHash_twoLevelTrinomialEval_true (k U M : ℕ) :
    IsKWiseIndependentHash k (twoLevelTrinomialEval k U M true) :=
  isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg U M) (le_trinomialDeg U M)

/-- Under uniform resampling on `Bool × (Fin k → Fin (2 ^ trinomialDeg U M))`,
`twoLevelTrinomialEval k U M` satisfies
`(HashFamily.whpKWiseSpec k U (2 ^ M) (1 / 2)).Contract ops` on every oblivious operation sequence
`ops` (including epochs with more than `k` distinct keys). -/
theorem twoLevelTrinomialEval_satisfies_whpKWiseSpec {k U M : ℕ} (ops : List (HashFamily.Op U)) :
    (HashFamily.whpKWiseSpec k U (2 ^ M)
      (((Finset.univ \ ({true} : Finset Bool)).card : ℝ≥0∞) / Fintype.card Bool)).Contract ops
      (HashFamily.evalOps (uniformOfFintype (Bool × (Fin k → Fin (2 ^ trinomialDeg U M))))
        (fun p => twoLevelTrinomialEval k U M p.1 p.2) ops) := by
  refine HashFamily.whpKWiseSpec_contract_evalOps_prod (twoLevelTrinomialEval k U M) {true} ?_ ops
  intro α hα
  rw [Finset.mem_singleton.mp hα]
  exact isKWiseIndependentHash_twoLevelTrinomialEval_true k U M

/-- Instantiate `HashFamily.WordRAM.Impl.toWhpKWiseObliviousSequenceImpl` on
`DoubleTabulation.kWiseImpl` via the product equivalence `(Equiv.punitProd _).symm` and
`GoodTop := {PUnit.unit}`. -/
noncomputable def kWiseWhpObliviousSequenceImpl {w base n_max U M k : ℕ}
    (hw : 2 * trinomialDeg U M ≤ w)
    (hfit_space : Fits w (base + KWise.space n_max k))
    (hfit_n : Fits w (max n_max 2))
    (hfit_U : Fits w (max U 2 + 1)) :
    ObliviousSequenceImpl
      (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).subroutineCode
      (HashFamily.whpKWiseSpec k U (2 ^ M)
        (((Finset.univ \ ({PUnit.unit} : Finset PUnit)).card : ℝ≥0∞) /
          (Fintype.card PUnit : ℝ≥0∞)))
      w base ![n_max, U, M] :=
  letI : DecidableEq (Fin k → Fin (2 ^ trinomialDeg U M)) := inferInstance
  (DoubleTabulation.kWiseImpl hw hfit_space hfit_n hfit_U).toWhpKWiseObliviousSequenceImpl
    (Equiv.punitProd (Fin k → Fin (2 ^ trinomialDeg U M))).symm
    {PUnit.unit}
    (fun _ _ =>
      isKWiseIndependentHash_trinomialPolyHash
        (le_two_pow_trinomialDeg U M) (le_trinomialDeg U M))

/-! ## 5. Single-epoch repeated-key approximate-contract separation -/

/-- Concrete two-level hash family on `U = 1, m = 2` with `TopSeed = Bool` and `BotSeed = Fin 2`:
* when `α = true`, returns the uniform bottom seed `b : Fin 2`;
* when `α = false`, returns the constant `0 : Fin 2`. -/
def toyTwoLevelEval : Bool → Fin 2 → Fin 1 → Fin 2
  | true, b, _ => b
  | false, _, _ => 0

/-- On the good top seed `true`, `toyTwoLevelEval true` is `1`-wise independent. -/
theorem isKWiseIndependentHash_toyTwoLevelEval_true :
    IsKWiseIndependentHash 1 (toyTwoLevelEval true) where
  dens_filter_restrict_eq {T} hT y := by
    interval_cases hc : T.card
    · obtain rfl := Finset.card_eq_zero.1 hc
      have hfilter :
          ({i | (∅ : Finset (Fin 1)).restrict (toyTwoLevelEval true i) = y} : Finset (Fin 2)) =
            Finset.univ :=
        Finset.filter_true_of_mem fun i _ => funext fun x => (Finset.notMem_empty _ x.property).elim
      rw [hfilter, Finset.dens_univ]
      simp
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc
      have hfilter :
          ({i | ({x} : Finset (Fin 1)).restrict (toyTwoLevelEval true i) = y} : Finset (Fin 2)) =
            {y ⟨x, Finset.mem_singleton_self x⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall,
          Finset.mem_singleton, Finset.restrict, toyTwoLevelEval]
        exact ⟨fun hi => hi x rfl, by rintro rfl a rfl; rfl⟩
      rw [hfilter, Finset.dens_eq_card_div_card]
      simp

/-- Single-epoch operation sequence querying key `0 : Fin 1` twice without resampling. -/
def toyRepeatedEvalOps : List (HashFamily.Op 1) :=
  [.eval 0, .eval 0]

/-- Transcript distribution of `toyTwoLevelEval` on `toyRepeatedEvalOps` under uniform seed
`Bool × Fin 2`. -/
noncomputable def toyRepeatedEvalDist : PMF (List (HashFamily.Label 1 2)) :=
  HashFamily.evalOps (uniformOfFintype (Bool × Fin 2))
    (fun p => toyTwoLevelEval p.1 p.2) toyRepeatedEvalOps

/-- Within-epoch coherence: every transcript in `toyRepeatedEvalDist.support` returns the *same*
hash value `v : Fin 2` on both evaluations of key `0`. -/
theorem toyRepeatedEvalDist_coherent {out : List (HashFamily.Label 1 2)}
    (hout : out ∈ toyRepeatedEvalDist.support) :
    ∃ v : Fin 2, out = [⟨.eval 0, v⟩, ⟨.eval 0, v⟩] := by
  dsimp only [toyRepeatedEvalDist, toyRepeatedEvalOps, HashFamily.evalOps,
    HashFamily.evalOpsFromSeed] at hout
  simp only [PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
  obtain ⟨p, _, rfl⟩ := hout
  exact ⟨toyTwoLevelEval p.1 p.2 0, rfl⟩

private theorem evalOps_toyRepeatedEvalOps {Seed : Type*} (seedLaw : PMF Seed)
    (eval : Seed → Fin 1 → Fin 2) :
    HashFamily.evalOps seedLaw eval toyRepeatedEvalOps =
      seedLaw.map (fun s =>
        [⟨HashFamily.Op.eval 0, eval s 0⟩, ⟨HashFamily.Op.eval 0, eval s 0⟩]) := by
  dsimp only [toyRepeatedEvalOps, HashFamily.evalOps, HashFamily.evalOpsFromSeed]
  simp only [PMF.pure_map]
  rfl

/-- The all-zero repeated-evaluation transcript `[⟨.eval 0, 0⟩, ⟨.eval 0, 0⟩]` has probability
`3 / 4` under `toyRepeatedEvalDist`, whereas `HashFamily.idealTranscriptPMF 2 toyRepeatedEvalOps`
assigns probability `1 / 2`. -/
theorem toyRepeatedEvalDist_apply_zero_ne_ideal :
    let out₀ : List (HashFamily.Label 1 2) := [⟨.eval 0, 0⟩, ⟨.eval 0, 0⟩]
    toyRepeatedEvalDist out₀ = 3 / 4 ∧
      HashFamily.idealTranscriptPMF 2 toyRepeatedEvalOps out₀ = 1 / 2 := by
  intro out₀
  have hv : HashFamily.BoundedEpochKeys 1 toyRepeatedEvalOps := by
    dsimp only [toyRepeatedEvalOps]
    rw [HashFamily.BoundedEpochKeys]
    exact ⟨by decide, trivial⟩
  have hideal_eq :
      HashFamily.idealTranscriptPMF 2 toyRepeatedEvalOps =
        HashFamily.evalOps (uniformOfFintype (Fin 2)) (toyTwoLevelEval true) toyRepeatedEvalOps :=
    ((HashFamily.kWiseSpec_contract_iff_eq_idealTranscriptPMF hv).mp
      (HashFamily.kWiseSpec_contract_evalOps isKWiseIndependentHash_toyTwoLevelEval_true
        toyRepeatedEvalOps)).symm
  have hne01 : ([⟨HashFamily.Op.eval (0 : Fin 1), (0 : Fin 2)⟩, ⟨HashFamily.Op.eval 0, 0⟩] :
      List (HashFamily.Label 1 2)) ≠ [⟨HashFamily.Op.eval 0, 1⟩, ⟨HashFamily.Op.eval 0, 1⟩] := by
    intro h
    injection h with hhead _
    injection hhead with _ hval
    exact Fin.zero_ne_one hval
  constructor
  · dsimp only [toyRepeatedEvalDist]
    rw [evalOps_toyRepeatedEvalOps, PMF.map_apply, tsum_fintype,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      out₀, toyTwoLevelEval, hne01, ↓reduceIte, add_zero, div_eq_mul_inv]
    norm_num
    ring
  · rw [hideal_eq, evalOps_toyRepeatedEvalOps, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [uniformOfFintype_apply, Fintype.card_fin, out₀, toyTwoLevelEval, hne01, ↓reduceIte,
      add_zero, one_div]
    norm_num

/-- `toyRepeatedEvalDist` satisfies
`(HashFamily.whpKWiseSpec 1 1 2 (1 / 2)).Contract toyRepeatedEvalOps` with non-trivial error budget
`0 < (HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2) = 1 / 2 < 1`, while refuting the
exact contract `(HashFamily.kWiseSpec 1 1 2).Contract toyRepeatedEvalOps`. -/
theorem toyRepeatedEvalDist_whp_and_not_exact :
    (HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2) = 1 / 2 ∧
    (0 : ℝ≥0∞) < (HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2) ∧
    (HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2) < 1 ∧
    (HashFamily.whpKWiseSpec 1 1 2 (1 / 2)).Contract toyRepeatedEvalOps toyRepeatedEvalDist ∧
    ¬ (HashFamily.kWiseSpec 1 1 2).Contract toyRepeatedEvalOps toyRepeatedEvalDist := by
  have hepoch : (HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2) = 1 / 2 := by
    change ((1 : ℕ) : ℝ≥0∞) * (1 / 2) = 1 / 2
    simp
  refine ⟨hepoch, ?_, ?_, ?_, ?_⟩
  · rw [hepoch]
    exact ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
  · rw [hepoch]
    exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  · have hwhp :=
      HashFamily.whpKWiseSpec_contract_evalOps_prod toyTwoLevelEval {true}
        (fun α hα => by
          rw [Finset.mem_singleton.mp hα]
          exact isKWiseIndependentHash_toyTwoLevelEval_true) toyRepeatedEvalOps
    have hδ :
        (((Finset.univ \ ({true} : Finset Bool)).card : ℝ≥0∞) / Fintype.card Bool) = 1 / 2 := by
      have hc : (Finset.univ \ ({true} : Finset Bool)).card = 1 := by decide
      rw [hc, Fintype.card_bool]
      simp
    rwa [hδ] at hwhp
  · intro hexact
    have hv : HashFamily.BoundedEpochKeys 1 toyRepeatedEvalOps := by
      dsimp only [toyRepeatedEvalOps]
      rw [HashFamily.BoundedEpochKeys]
      exact ⟨by decide, trivial⟩
    have heq := (HashFamily.kWiseSpec_contract_iff_eq_idealTranscriptPMF hv).mp hexact
    obtain ⟨h1, h2⟩ := toyRepeatedEvalDist_apply_zero_ne_ideal
    rw [heq, h2] at h1
    have h1_real := congrArg ENNReal.toReal h1
    norm_num at h1_real

/-! ## 6. Unbounded-epoch (`n > k`) positive witness and 2-slot lazy sampler refutation -/

/-- Single-epoch operation sequence querying `4 > 2` distinct keys in one epoch. -/
def fourKeyEpochOps : List (HashFamily.Op 4) :=
  [.eval 0, .eval 1, .eval 2, .eval 3]

/-- Positive `n > k` witness: on `fourKeyEpochOps` (`4` distinct keys in a single epoch with
`k = 2`), `BoundedEpochKeys 2` is false, yet `kWiseSpec 2 4 (2 ^ 2)` admits the sequence,
`kWiseObliviousSequenceImpl` satisfies its strengthened contract via `seq_expected`, and
`twoLevelTrinomialEval` satisfies `whpKWiseSpec 2 4 (2 ^ 2)`. -/
theorem unbounded_epoch_four_keys_kwise_positive :
    ¬ HashFamily.BoundedEpochKeys 2 fourKeyEpochOps ∧
    (HashFamily.kWiseSpec 2 4 (2 ^ 2)).ValidOpSeq fourKeyEpochOps ∧
    (HashFamily.kWiseSpec 2 4 (2 ^ 2)).Contract fourKeyEpochOps
      (HashFamily.evalOps
        (uniformOfFintype (Fin 2 → Fin (2 ^ trinomialDeg 4 2)))
        (trinomialPolyHash (trinomialStep 4 2) 2 4 2)
        fourKeyEpochOps) ∧
    (HashFamily.whpKWiseSpec 2 4 (2 ^ 2)
      (((Finset.univ \ ({true} : Finset Bool)).card : ℝ≥0∞) / Fintype.card Bool)).Contract
      fourKeyEpochOps
      (HashFamily.evalOps
        (uniformOfFintype (Bool × (Fin 2 → Fin (2 ^ trinomialDeg 4 2))))
        (fun p => twoLevelTrinomialEval 2 4 2 p.1 p.2)
        fourKeyEpochOps) := by
  refine ⟨fun h => ?_, trivial, ?_, twoLevelTrinomialEval_satisfies_whpKWiseSpec fourKeyEpochOps⟩
  · have hcard := h.card_currentEpochKeys_le
    revert hcard
    decide
  · exact HashFamily.kWiseSpec_contract_evalOps
      (isKWiseIndependentHash_trinomialPolyHash
        (le_two_pow_trinomialDeg 4 2) (le_trinomialDeg 4 2))
      fourKeyEpochOps

/-- Transcript distribution of a broken 2-slot lazy sampler on `fourKeyEpochOps`: it samples
uniform outputs for the first two distinct keys `0, 1` and returns the constant `0` once its two
slots are full (on keys `2, 3`). -/
noncomputable def twoSlotLazyDist : PMF (List (HashFamily.Label 4 2)) :=
  (uniformOfFintype (Fin 2 × Fin 2)).map fun p =>
    [⟨.eval 0, p.1⟩, ⟨.eval 1, p.2⟩, ⟨.eval 2, 0⟩, ⟨.eval 3, 0⟩]

private def thirdEvalOutput : List (HashFamily.Label 4 2) → Fin 2
  | [_, _, ⟨.eval _, v⟩, _] => v
  | _ => 0

/-- Negative witness: the 2-slot lazy sampler `twoSlotLazyDist` violates the strengthened
`(HashFamily.kWiseSpec 2 4 2).Contract` on `fourKeyEpochOps` because its marginal at key `2`
concentrates on `0` (`Pr = 0` for value `1`) instead of being uniform (`1 / 2`). -/
theorem twoSlotLazyDist_not_kWiseSpec :
    ¬ (HashFamily.kWiseSpec 2 4 2).Contract fourKeyEpochOps twoSlotLazyDist := by
  rintro ⟨ν, hν, heq⟩
  have hzero : (twoSlotLazyDist.map thirdEvalOutput) 1 = 0 := by
    rw [twoSlotLazyDist, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp [thirdEvalOutput]
  have hkey2 : (HashFamily.evalOps ν id fourKeyEpochOps).map thirdEvalOutput =
      ν.map (fun f => f 2) := by
    have hev : HashFamily.evalOps ν id fourKeyEpochOps =
        ν.map (fun f => [⟨.eval 0, f 0⟩, ⟨.eval 1, f 1⟩, ⟨.eval 2, f 2⟩, ⟨.eval 3, f 3⟩]) := by
      dsimp only [fourKeyEpochOps, HashFamily.evalOps, HashFamily.evalOpsFromSeed]
      simp only [PMF.pure_map]
      rfl
    rw [hev, PMF.map_comp]
    rfl
  have hunif2 : ν.map (fun f => f 2) = uniformOfFintype (Fin 2) := by
    let T : Finset (Fin 4) := {2}
    have hT : ν.map (fun f => T.restrict f) = uniformOfFintype (T → Fin 2) :=
      hν T (by decide)
    let e : (T → Fin 2) ≃ Fin 2 :=
      { toFun := fun g => g ⟨2, Finset.mem_singleton_self 2⟩
        invFun := fun v _ => v
        left_inv := fun g => funext fun ⟨x, hx⟩ => by
          have hx2 : x = 2 := Finset.mem_singleton.mp hx
          subst hx2; rfl
        right_inv := fun _ => rfl }
    calc ν.map (fun f => f 2)
        = (ν.map (fun f => T.restrict f)).map e := by rw [PMF.map_comp]; rfl
      _ = (uniformOfFintype (T → Fin 2)).map e := by rw [hT]
      _ = uniformOfFintype (Fin 2) := Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  have hhalf : (twoSlotLazyDist.map thirdEvalOutput) 1 = (1 / 2 : ℝ≥0∞) := by
    rw [heq, hkey2, hunif2, uniformOfFintype_apply, Fintype.card_fin]
    simp [one_div]
  rw [hzero] at hhalf
  have hreal := congrArg ENNReal.toReal hhalf
  norm_num at hreal

/-! ## 7. Exported decomposition, seed-transport, and coupling helper API checks -/

/-- Ordinary-import client check for `StateTransitionSpec.Transcript.labels_map_fst`. -/
theorem transcript_labels_map_fst_client (D : StateTransitionSpec) (tr : D.Transcript) :
    tr.labels.map Sigma.fst = tr.ops :=
  tr.labels_map_fst

/-- Ordinary-import client check for `Cslib.Probability.uniformOfFintype_map_restrict_eq` and
`Cslib.Probability.coupledWithin_uniformOfFintype_prod_restrict`. -/
theorem probability_restrict_and_coupling_client
    {T : Finset (Fin 1)} (hT : T.card ≤ 1) :
    (uniformOfFintype (Fin 2)).map (fun θ => T.restrict (toyTwoLevelEval true θ)) =
      uniformOfFintype (T → Fin 2) ∧
    PMF.CoupledWithin
      ((uniformOfFintype (Bool × Fin 2)).map (fun p => T.restrict (toyTwoLevelEval p.1 p.2)))
      (uniformOfFintype (T → Fin 2))
      (((Finset.univ \ ({true} : Finset Bool)).card : ℝ≥0∞) / Fintype.card Bool) :=
  ⟨Cslib.Probability.uniformOfFintype_map_restrict_eq
      isKWiseIndependentHash_toyTwoLevelEval_true hT,
    Cslib.Probability.coupledWithin_uniformOfFintype_prod_restrict toyTwoLevelEval {true}
      (fun α hα => by
        rw [Finset.mem_singleton.mp hα]
        exact isKWiseIndependentHash_toyTwoLevelEval_true) hT⟩

/-- Ordinary-import client check for `HashFamily.evalOps_eq_of_afterCurrentEpoch_eq_some`,
`HashFamily.evalOpsFromSeed_map_equiv`, `HashFamily.kWiseSpec_contract_transcriptMatches`, and
`HashFamily.whpKWiseSpec_contract_coupledWithin_idealTranscriptPMF`. -/
theorem evalOps_decomposition_and_map_equiv_client
    (seedLaw : PMF (Fin 2)) (eval : Fin 2 → Fin 1 → Fin 2) (e : Fin 2 ≃ Bool) (θ : Fin 2) :
    let ops : List (HashFamily.Op 1) := [.eval 0, .resample, .eval 0]
    HashFamily.evalOps seedLaw eval ops =
      ((seedLaw.map (fun s => (HashFamily.currentEpochKeys ops).restrict (eval s))).map
        (HashFamily.currentEpochPrefixTranscript 2 ops)).bind (fun pref =>
          (HashFamily.evalOps seedLaw eval [.eval 0]).map (fun tailOut =>
            pref ++ (⟨.resample, PUnit.unit⟩ :: tailOut))) ∧
    HashFamily.evalOpsFromSeed seedLaw eval θ ops =
      HashFamily.evalOpsFromSeed (seedLaw.map e) (fun b => eval (e.symm b)) (e θ) ops ∧
    (∀ out ∈ (HashFamily.evalOps (uniformOfFintype (Fin 2)) (toyTwoLevelEval true)
        toyRepeatedEvalOps).support, TranscriptMatches toyRepeatedEvalOps out) ∧
    PMF.CoupledWithin toyRepeatedEvalDist (HashFamily.idealTranscriptPMF 2 toyRepeatedEvalOps)
      ((HashFamily.epochCount toyRepeatedEvalOps : ℝ≥0∞) * (1 / 2)) :=
  ⟨HashFamily.evalOps_eq_of_afterCurrentEpoch_eq_some seedLaw eval rfl,
    HashFamily.evalOpsFromSeed_map_equiv seedLaw eval e θ [.eval 0, .resample, .eval 0],
    HashFamily.kWiseSpec_contract_transcriptMatches
      (HashFamily.kWiseSpec_contract_evalOps isKWiseIndependentHash_toyTwoLevelEval_true
        toyRepeatedEvalOps),
    HashFamily.whpKWiseSpec_contract_coupledWithin_idealTranscriptPMF
      (by rw [HashFamily.BoundedEpochKeys]; exact ⟨by decide, trivial⟩)
      toyRepeatedEvalDist_whp_and_not_exact.2.2.2.1⟩

end CslibFrontierTests.ObliviousSequence
